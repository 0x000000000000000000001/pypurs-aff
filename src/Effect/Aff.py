# pypurs: raw
import asyncio
import sys
from collections import deque

_PENDING_TASKS = sys.modules.setdefault("_pypurs_pending_tasks", set())
_UNHANDLED_ERRORS = sys.modules.setdefault("_pypurs_unhandled_errors", [])

_EMPTY = object()

_PURE = "Pure"
_THROW = "Throw"
_CATCH = "Catch"
_SYNC = "Sync"
_ASYNC = "Async"
_BIND = "Bind"
_BRACKET = "Bracket"
_FORK = "Fork"
_SEQ = "Sequential"

_MAP = "Map"
_APPLY = "Apply"
_ALT = "Alt"

_CONS = "Cons"
_RESUME = "Resume"
_RELEASE = "Release"
_FINALIZER = "Finalizer"
_FINALIZED = "Finalized"
_FORKED = "Forked"

_SUSPENDED = 0
_CONTINUE = 1
_STEP_BIND = 2
_STEP_RESULT = 3
_PENDING = 4
_RETURN = 5
_COMPLETED = 6


class _Aff:
    __slots__ = ("tag", "_1", "_2", "_3")

    def __init__(self, tag, a1=None, a2=None, a3=None):
        self.tag = tag
        self._1 = a1
        self._2 = a2
        self._3 = a3


def _non_canceler(_error=None):
    return _Aff(_PURE, None)


def _schedule_throw(exc):
    _UNHANDLED_ERRORS.append(exc)


def _run_eff(eff):
    try:
        eff()
    except Exception as exc:
        _schedule_throw(exc)


def _run_sync(left, right, eff):
    try:
        return right(eff())
    except Exception as exc:
        return left(exc)


def _run_async(left, eff, k):
    try:
        return eff(k)()
    except Exception as exc:
        k(left(exc))()
        return _non_canceler


class _Scheduler:
    def __init__(self):
        self.queue = deque()
        self.draining = False

    def is_draining(self):
        return self.draining

    def drain(self):
        self.draining = True
        try:
            while self.queue:
                thunk = self.queue.popleft()
                thunk()
        finally:
            self.draining = False

    def enqueue(self, cb):
        self.queue.append(cb)
        if not self.draining:
            self.drain()


_SCHEDULER = _Scheduler()


def _make_supervisor(util):
    fibers = {}
    fiber_id = [0]
    count = [0]

    def register(fiber):
        fid = fiber_id[0]
        fiber_id[0] += 1

        def _handler(_result):
            def _eff():
                count[0] -= 1
                fibers.pop(fid, None)

            return _eff

        fiber["onComplete"]({"rethrow": True, "handler": _handler})()
        fibers[fid] = fiber
        count[0] += 1

    def is_empty():
        return count[0] == 0

    def kill_all(kill_error, cb):
        def _eff():
            if count[0] == 0:
                return cb()
            kill_count = [0]
            kills = {}

            def _kill_one(fid, fib):
                def _on_killed(result):
                    def _e():
                        kills.pop(fid, None)
                        kill_count[0] -= 1
                        if util["isLeft"](result) and util["fromLeft"](result):
                            _schedule_throw(util["fromLeft"](result))
                        if kill_count[0] == 0:
                            cb()

                    return _e

                kills[fid] = fib["kill"](kill_error, _on_killed)()

            snapshot = list(fibers.items())
            fibers.clear()
            fiber_id[0] = 0
            count[0] = 0
            kill_count[0] = len(snapshot)
            for fid, fib in snapshot:
                _kill_one(fid, fib)

            def _canceler(_err=None):
                def _cancel_sync():
                    for k_fn in list(kills.values()):
                        k_fn()

                return _Aff(_SYNC, _cancel_sync)

            return _canceler

        return _eff

    return {"register": register, "isEmpty": is_empty, "killAll": kill_all}


def _make_fiber(util, supervisor, aff):
    run_tick = 0
    status = _SUSPENDED
    step = aff
    fail = None
    interrupt = None
    bhead = None
    btail = None
    attempts = None
    bracket_count = 0
    join_id = 0
    joins = None
    rethrow = True

    def run(local_run_tick):
        nonlocal run_tick, status, step, fail, interrupt
        nonlocal bhead, btail, attempts, bracket_count, joins, rethrow
        while True:
            if status == _STEP_BIND:
                status = _CONTINUE
                try:
                    step = bhead(step)
                    if btail is None:
                        bhead = None
                    else:
                        bhead = btail._1
                        btail = btail._2
                except Exception as exc:
                    status = _RETURN
                    fail = util["left"](exc)
                    step = None
            elif status == _STEP_RESULT:
                if util["isLeft"](step):
                    status = _RETURN
                    fail = step
                    step = None
                elif bhead is None:
                    status = _RETURN
                else:
                    status = _STEP_BIND
                    step = util["fromRight"](step)
            elif status == _CONTINUE:
                tag = step.tag
                if tag == _BIND:
                    if bhead is not None:
                        btail = _Aff(_CONS, bhead, btail)
                    bhead = step._2
                    status = _CONTINUE
                    step = step._1
                elif tag == _PURE:
                    if bhead is None:
                        status = _RETURN
                        step = util["right"](step._1)
                    else:
                        status = _STEP_BIND
                        step = step._1
                elif tag == _SYNC:
                    status = _STEP_RESULT
                    step = _run_sync(util["left"], util["right"], step._1)
                elif tag == _ASYNC:
                    status = _PENDING
                    expected_tick = local_run_tick

                    def _async_cb(res, _expected=expected_tick):
                        def _eff():
                            nonlocal run_tick
                            if run_tick != _expected:
                                return
                            run_tick += 1
                            next_tick = _expected + 1

                            def _resume():
                                nonlocal status, step
                                if run_tick != next_tick:
                                    return
                                status = _STEP_RESULT
                                step = res
                                run(run_tick)

                            _SCHEDULER.enqueue(_resume)

                        return _eff

                    step = _run_async(util["left"], step._1, _async_cb)
                    return
                elif tag == _THROW:
                    status = _RETURN
                    fail = util["left"](step._1)
                    step = None
                elif tag == _CATCH:
                    if bhead is None:
                        attempts = _Aff(_CONS, step, attempts, interrupt)
                    else:
                        attempts = _Aff(
                            _CONS,
                            step,
                            _Aff(_CONS, _Aff(_RESUME, bhead, btail), attempts, interrupt),
                            interrupt,
                        )
                    bhead = None
                    btail = None
                    status = _CONTINUE
                    step = step._1
                elif tag == _BRACKET:
                    bracket_count += 1
                    if bhead is None:
                        attempts = _Aff(_CONS, step, attempts, interrupt)
                    else:
                        attempts = _Aff(
                            _CONS,
                            step,
                            _Aff(_CONS, _Aff(_RESUME, bhead, btail), attempts, interrupt),
                            interrupt,
                        )
                    bhead = None
                    btail = None
                    status = _CONTINUE
                    step = step._1
                elif tag == _FORK:
                    status = _STEP_RESULT
                    tmp = _make_fiber(util, supervisor, step._2)
                    if supervisor is not None:
                        supervisor["register"](tmp)
                    if step._1:
                        tmp["run"]()
                    step = util["right"](tmp)
                elif tag == _SEQ:
                    status = _CONTINUE
                    step = _sequential_aff(util, supervisor, step._1)
            elif status == _RETURN:
                bhead = None
                btail = None
                if attempts is None:
                    status = _COMPLETED
                    step = interrupt or fail or step
                else:
                    tmp_int = attempts._3
                    attempt = attempts._1
                    attempts = attempts._2
                    atag = attempt.tag
                    if atag == _CATCH:
                        if (
                            interrupt is not None
                            and interrupt is not tmp_int
                            and bracket_count == 0
                        ):
                            status = _RETURN
                        elif fail is not None:
                            status = _CONTINUE
                            step = attempt._2(util["fromLeft"](fail))
                            fail = None
                    elif atag == _RESUME:
                        if (
                            interrupt is not None
                            and interrupt is not tmp_int
                            and bracket_count == 0
                        ) or fail is not None:
                            status = _RETURN
                        else:
                            bhead = attempt._1
                            btail = attempt._2
                            status = _STEP_BIND
                            step = util["fromRight"](step)
                    elif atag == _BRACKET:
                        bracket_count -= 1
                        if fail is None:
                            res_val = util["fromRight"](step)
                            attempts = _Aff(
                                _CONS, _Aff(_RELEASE, attempt._2, res_val), attempts, tmp_int
                            )
                            if interrupt is tmp_int or bracket_count > 0:
                                status = _CONTINUE
                                step = attempt._3(res_val)
                    elif atag == _RELEASE:
                        attempts = _Aff(_CONS, _Aff(_FINALIZED, step, fail), attempts, interrupt)
                        status = _CONTINUE
                        if (
                            interrupt is not None
                            and interrupt is not tmp_int
                            and bracket_count == 0
                        ):
                            step = attempt._1["killed"](util["fromLeft"](interrupt))(attempt._2)
                        elif fail is not None:
                            step = attempt._1["failed"](util["fromLeft"](fail))(attempt._2)
                        else:
                            step = attempt._1["completed"](util["fromRight"](step))(attempt._2)
                        fail = None
                        bracket_count += 1
                    elif atag == _FINALIZER:
                        bracket_count += 1
                        attempts = _Aff(_CONS, _Aff(_FINALIZED, step, fail), attempts, interrupt)
                        status = _CONTINUE
                        step = attempt._1
                    elif atag == _FINALIZED:
                        bracket_count -= 1
                        status = _RETURN
                        step = attempt._1
                        fail = attempt._2
            elif status == _COMPLETED:
                if joins is not None:
                    for j in list(joins.values()):
                        rethrow = rethrow and j["rethrow"]
                        _run_eff(j["handler"](step))
                    joins = None
                if interrupt is not None and fail is not None:
                    _schedule_throw(util["fromLeft"](fail))
                elif util["isLeft"](step) and rethrow:
                    err_val = util["fromLeft"](step)
                    try:
                        loop = asyncio.get_running_loop()

                        def _check_rethrow(_err=err_val, _rethrow=rethrow):
                            if _rethrow:
                                _schedule_throw(_err)

                        loop.call_soon(_check_rethrow)
                    except RuntimeError:
                        _schedule_throw(err_val)
                return
            elif status == _SUSPENDED:
                status = _CONTINUE
            elif status == _PENDING:
                return

    def on_complete(join_obj):
        def _eff():
            nonlocal rethrow, join_id, joins
            if status == _COMPLETED:
                rethrow = rethrow and join_obj["rethrow"]
                join_obj["handler"](step)()
                return lambda: None
            jid = join_id
            join_id += 1
            if joins is None:
                joins = {}
            joins[jid] = join_obj

            def _revoke():
                if joins is not None:
                    joins.pop(jid, None)

            return _revoke

        return _eff

    def kill(error_val, cb):
        def _eff():
            nonlocal interrupt, status, step, fail, attempts, run_tick
            if status == _COMPLETED:
                cb(util["right"](None))()
                return lambda: None
            canceler = on_complete(
                {"rethrow": False, "handler": lambda _res: cb(util["right"](None))}
            )()
            if status == _SUSPENDED:
                interrupt = util["left"](error_val)
                status = _COMPLETED
                step = interrupt
                run(run_tick)
            elif status == _PENDING:
                if interrupt is None:
                    interrupt = util["left"](error_val)
                if bracket_count == 0:
                    attempts = _Aff(_CONS, _Aff(_FINALIZER, step(error_val)), attempts, interrupt)
                    status = _RETURN
                    step = None
                    fail = None
                    run_tick += 1
                    run(run_tick)
            else:
                if interrupt is None:
                    interrupt = util["left"](error_val)
                if bracket_count == 0:
                    status = _RETURN
                    step = None
                    fail = None
            return canceler

        return _eff

    def join_fiber(cb):
        def _eff():
            canceler = on_complete({"rethrow": False, "handler": cb})()
            if status == _SUSPENDED:
                run(run_tick)
            return canceler

        return _eff

    def is_suspended():
        return status == _SUSPENDED

    def start_run():
        if status == _SUSPENDED:
            if not _SCHEDULER.is_draining():
                _SCHEDULER.enqueue(lambda: run(run_tick))
            else:
                run(run_tick)

    return {
        "kill": kill,
        "join": join_fiber,
        "onComplete": on_complete,
        "isSuspended": is_suspended,
        "run": start_run,
    }


def _run_par(util, supervisor, par, cb):
    fiber_id = 0
    fibers = {}
    kill_id = 0
    kills = {}
    early = RuntimeError("[ParAff] Early exit")
    interrupt = None
    root = _EMPTY

    def kill_tree(err, node, done_cb):
        st = node
        head = None
        tail = None
        count = [0]
        local_kills = {}
        while True:
            if st.tag == _FORKED:
                if st._3 is _EMPTY:
                    fib = fibers[st._1]
                    idx = count[0]
                    count[0] += 1

                    def _on_k(res):
                        def _e():
                            count[0] -= 1
                            if count[0] == 0:
                                done_cb(res)()

                        return _e

                    local_kills[idx] = fib["kill"](err, _on_k)
                if head is None:
                    break
                st = head._2
                if tail is None:
                    head = None
                else:
                    head = tail._1
                    tail = tail._2
            elif st.tag == _MAP:
                st = st._2
            elif st.tag in (_APPLY, _ALT):
                if head is not None:
                    tail = _Aff(_CONS, head, tail)
                head = st
                st = st._1
        if count[0] == 0:
            done_cb(util["right"](None))()
        else:
            total = count[0]
            for i in range(total):
                local_kills[i] = local_kills[i]()
        return local_kills

    def join_tree(result, head, tail):
        nonlocal kill_id
        if util["isLeft"](result):
            fail_r = result
            step_r = None
        else:
            step_r = result
            fail_r = None
        while True:
            if interrupt is not None:
                return
            if head is None:
                cb(fail_r or step_r)()
                return
            if head._3 is not _EMPTY:
                return
            if head.tag == _MAP:
                if fail_r is None:
                    head._3 = util["right"](head._1(util["fromRight"](step_r)))
                    step_r = head._3
                else:
                    head._3 = fail_r
            elif head.tag == _APPLY:
                lhs = head._1._3
                rhs = head._2._3
                if fail_r is not None:
                    head._3 = fail_r
                    sync_flag = [True]
                    kid = kill_id
                    kill_id += 1
                    cur_fail = fail_r
                    cur_tail = tail

                    def _after_apply_kill(_r, _kid=kid, _sf=sync_flag, _cf=cur_fail, _ct=cur_tail):
                        def _e():
                            if kills is not None:
                                kills.pop(_kid, None)
                            if _sf[0]:
                                _sf[0] = False
                            elif _ct is None:
                                join_tree(_cf, None, None)
                            else:
                                join_tree(_cf, _ct._1, _ct._2)

                        return _e

                    kills[kid] = kill_tree(
                        early, head._2 if fail_r is lhs else head._1, _after_apply_kill
                    )
                    if sync_flag[0]:
                        sync_flag[0] = False
                        return
                elif lhs is _EMPTY or rhs is _EMPTY:
                    return
                else:
                    step_r = util["right"](util["fromRight"](lhs)(util["fromRight"](rhs)))
                    head._3 = step_r
            elif head.tag == _ALT:
                lhs = head._1._3
                rhs = head._2._3
                if (lhs is _EMPTY and util["isLeft"](rhs)) or (
                    rhs is _EMPTY and util["isLeft"](lhs)
                ):
                    return
                if (
                    lhs is not _EMPTY
                    and util["isLeft"](lhs)
                    and rhs is not _EMPTY
                    and util["isLeft"](rhs)
                ):
                    fail_r = rhs if step_r is lhs else lhs
                    step_r = None
                    head._3 = fail_r
                else:
                    head._3 = step_r
                    sync_flag = [True]
                    kid = kill_id
                    kill_id += 1
                    cur_step = step_r
                    cur_tail = tail

                    def _after_alt_kill(_r, _kid=kid, _sf=sync_flag, _cs=cur_step, _ct=cur_tail):
                        def _e():
                            if kills is not None:
                                kills.pop(_kid, None)
                            if _sf[0]:
                                _sf[0] = False
                            elif _ct is None:
                                join_tree(_cs, None, None)
                            else:
                                join_tree(_cs, _ct._1, _ct._2)

                        return _e

                    kills[kid] = kill_tree(
                        early, head._2 if step_r is lhs else head._1, _after_alt_kill
                    )
                    if sync_flag[0]:
                        sync_flag[0] = False
                        return
            if tail is None:
                head = None
            else:
                head = tail._1
                tail = tail._2

    def resolve_fiber(forked_node):
        def _handler(res):
            def _eff():
                fibers.pop(forked_node._1, None)
                forked_node._3 = res
                join_tree(res, forked_node._2._1, forked_node._2._2)

            return _eff

        return _handler

    def start():
        nonlocal fiber_id, root
        st_mode = _CONTINUE
        step_n = par
        head = None
        tail = None
        while True:
            if st_mode == _CONTINUE:
                if step_n.tag == _MAP:
                    if head is not None:
                        tail = _Aff(_CONS, head, tail)
                    head = _Aff(_MAP, step_n._1, _EMPTY, _EMPTY)
                    step_n = step_n._2
                elif step_n.tag == _APPLY:
                    if head is not None:
                        tail = _Aff(_CONS, head, tail)
                    head = _Aff(_APPLY, _EMPTY, step_n._2, _EMPTY)
                    step_n = step_n._1
                elif step_n.tag == _ALT:
                    if head is not None:
                        tail = _Aff(_CONS, head, tail)
                    head = _Aff(_ALT, _EMPTY, step_n._2, _EMPTY)
                    step_n = step_n._1
                else:
                    fid = fiber_id
                    fiber_id += 1
                    st_mode = _RETURN
                    leaf_aff = step_n
                    step_n = _Aff(_FORKED, fid, _Aff(_CONS, head, tail), _EMPTY)
                    fib = _make_fiber(util, supervisor, leaf_aff)
                    fib["onComplete"]({"rethrow": False, "handler": resolve_fiber(step_n)})()
                    fibers[fid] = fib
                    if supervisor is not None:
                        supervisor["register"](fib)
            else:
                if head is None:
                    break
                if head._1 is _EMPTY:
                    head._1 = step_n
                    st_mode = _CONTINUE
                    step_n = head._2
                    head._2 = _EMPTY
                else:
                    head._2 = step_n
                    step_n = head
                    if tail is None:
                        head = None
                    else:
                        head = tail._1
                        tail = tail._2
        root = step_n
        for fid in range(fiber_id):
            if fid in fibers:
                fibers[fid]["run"]()

    def cancel_par(err, cancel_cb):
        nonlocal interrupt, kills
        interrupt = util["left"](err)
        if kills is not None:
            for inner in list(kills.values()):
                for fn in list(inner.values()):
                    fn()
        kills = None
        new_kills = kill_tree(err, root, cancel_cb)

        def _inner_canceler(_kill_err=None):
            def _do_cancel(_kcb):
                def _eff():
                    for fn in list(new_kills.values()):
                        fn()
                    return _non_canceler

                return _eff

            return _Aff(_ASYNC, _do_cancel)

        return _inner_canceler

    start()

    def _par_canceler(kill_err):
        def _do(kill_cb):
            def _eff():
                return cancel_par(kill_err, kill_cb)

            return _eff

        return _Aff(_ASYNC, _do)

    return _par_canceler


def _sequential_aff(util, supervisor, par):
    return _Aff(_ASYNC, lambda cb: lambda: _run_par(util, supervisor, par, cb))


def _pure(a):
    return _Aff(_PURE, a)


def _throwError(e):
    return _Aff(_THROW, e)


def _catchError(aff):
    return lambda k: _Aff(_CATCH, aff, k)


def _map(f):
    def _g(aff):
        if aff.tag == _PURE:
            return _Aff(_PURE, f(aff._1))
        return _Aff(_BIND, aff, lambda v: _Aff(_PURE, f(v)))

    return _g


def _bind(aff):
    return lambda k: _Aff(_BIND, aff, k)


def _fork(immediate):
    return lambda aff: _Aff(_FORK, immediate, aff)


def _liftEffect(eff):
    return _Aff(_SYNC, eff)


def _parAffMap(f):
    return lambda aff: _Aff(_MAP, f, aff)


def _parAffApply(aff1):
    return lambda aff2: _Aff(_APPLY, aff1, aff2)


def _parAffAlt(aff1):
    return lambda aff2: _Aff(_ALT, aff1, aff2)


def makeAff(fn):
    return _Aff(_ASYNC, fn)


def generalBracket(acquire):
    return lambda options: lambda k: _Aff(_BRACKET, acquire, options, k)


def _makeFiber(util, aff):
    return lambda: _make_fiber(util, None, aff)


def _makeSupervisedFiber(util, aff):
    def _eff():
        sup = _make_supervisor(util)
        return {"fiber": _make_fiber(util, sup, aff), "supervisor": sup}

    return _eff


def _killAll(error_val, supervisor, cb):
    return supervisor["killAll"](error_val, cb)


def _delay(right, ms):
    def _async_delay(cb):
        def _eff():
            loop = asyncio.get_running_loop()
            done_fut = loop.create_future()
            _PENDING_TASKS.add(done_fut)

            def _fire():
                _PENDING_TASKS.discard(done_fut)
                if not done_fut.done():
                    done_fut.set_result(None)
                cb(right(None))()

            handle = loop.call_later(max(0.0, ms / 1000.0), _fire)

            def _cancel(_err=None):
                def _do_clear():
                    handle.cancel()
                    _PENDING_TASKS.discard(done_fut)
                    if not done_fut.done():
                        done_fut.set_result(None)
                    return right(None)

                return _Aff(_SYNC, _do_clear)

            return _cancel

        return _eff

    return _Aff(_ASYNC, _async_delay)


def _sequential(par):
    return _Aff(_SEQ, par)
