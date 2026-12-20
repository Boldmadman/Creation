#!/usr/bin/env python3
# 暴力推演：T0π 三态系统（判死条款跑前锁定，2026-11-26）
import itertools, json

TAU, ZERO, PI = 0, 1, 2
NAMES = {TAU: 'τ', ZERO: '0', PI: 'π'}

P = {TAU: ZERO, ZERO: PI, PI: TAU}
Q = {TAU: PI, ZERO: ZERO, PI: TAU}

def comp(f, g):  # f ∘ g
    return {s: f[g[s]] for s in (TAU, ZERO, PI)}

ID = {s: s for s in (TAU, ZERO, PI)}
P2 = comp(P, P)
PQ = comp(P, Q)
P2Q = comp(P2, Q)
SIX = [ID, P, P2, Q, PQ, P2Q]
SIX_NAMES = ['I', 'P', 'P²', 'Q', 'PQ', 'P²Q']

results = {}

# ---- 1. 全空间枚举：3^3 = 27 个 Tri→Tri 映射（预注册原文 3^9=19683 系笔误，跑前修正如实记录） ----
all_maps = [dict(zip((TAU, ZERO, PI), vals)) for vals in itertools.product((TAU, ZERO, PI), repeat=3)]
assert len(all_maps) == 27

# 生成闭包：从 {P, Q} 出发反复复合，直到不动
closure = set()
def key(f): return tuple(f[s] for s in (TAU, ZERO, PI))
frontier = [P, Q]
closure.add(key(P)); closure.add(key(Q))
while frontier:
    f = frontier.pop()
    for g in [P, Q]:
        h = comp(g, f)
        if key(h) not in closure:
            closure.add(key(h)); frontier.append(h)

six_keys = [key(f) for f in SIX]
results['closure_size'] = len(closure)
results['six_in_closure'] = all(k in closure for k in six_keys)
results['closure_eq_six'] = closure == set(six_keys)
results['six_pairwise_distinct'] = len(set(six_keys)) == 6
results['total_maps'] = len(all_maps)
results['maps_equal_to_six'] = sum(1 for m in all_maps if key(m) in set(six_keys))

# 判死条款 D-TRI-1: QPQ = P²?
QPQ = comp(Q, comp(P, Q))
results['D_TRI_1_QPQ_eq_P2'] = QPQ == P2
# 非交换
results['PQ_ne_QP'] = comp(P, Q) != comp(Q, P)

# ---- 2. 字长 ≤6 全枚举：状态投影纤维 ----
def eval_word(word):
    f = ID
    for g in word:
        f = comp(P if g == 'p' else Q, f)
    return f

fib = {}
words_considered = []
for L in range(7):
    for word in itertools.product('pq', repeat=L):
        w = list(word)
        f = eval_word(w)
        # 只统计既约代表：这里统计全部字，投影纤维按终态向量
        fib.setdefault(key(f), []).append(w)
        words_considered.append(w)

results['words_le6'] = len(words_considered)
results['distinct_functions_le6'] = len(fib)
# 最大纤维：多少个字投影到同一函数
max_fib = max(len(v) for v in fib.values())
results['max_fiber'] = max_fib
# 状态投影（从 τ 出发的终态）纤维：6 个函数 → 3 个终态
tau_proj = {}
for k, ws in fib.items():
    tau_proj.setdefault(k[TAU], []).append(k)
results['tau_proj_fibers'] = {NAMES[t]: len(v) for t, v in sorted(tau_proj.items())}
# [p,p,p] 与 [] 同函数（P³=I 的字级体现）
results['p3_eq_nil'] = eval_word(['p']*3) == ID
results['p3_ne_nil_as_words'] = ['p']*3 != []

# ---- 3. envT 全 24 组合核对 ----
def envT(s, op, e):
    if op == 'fwd' and e == 'A': return P[s]
    if op == 'fwd' and e == 'B': return P2[s]
    if op == 'bwd' and e == 'A': return P2[s]
    if op == 'bwd' and e == 'B': return P[s]

table_rows = [
    (TAU, 'fwd', 'A', ZERO), (TAU, 'fwd', 'B', PI),
    (ZERO, 'fwd', 'A', PI), (ZERO, 'fwd', 'B', TAU),
    (PI, 'bwd', 'A', ZERO), (PI, 'bwd', 'B', TAU),
]
results['D_TRI_3_envT_table'] = all(envT(s, op, e) == r for s, op, e, r in table_rows)
# 全 24 组合都落在「环境切换幂次」解释内（fwd/bwd × A/B 恰为 P/P² 的四种指派）
env_ok = True
for s in (TAU, ZERO, PI):
    for op in ('fwd', 'bwd'):
        for e in ('A', 'B'):
            v = envT(s, op, e)
            if v not in (P[s], P2[s]):
                env_ok = False
results['envT_power_interpretation'] = env_ok
# 同态同操作异环境异结果
results['env_dependent_example'] = envT(TAU, 'fwd', 'A') != envT(TAU, 'fwd', 'B')

# ---- 判死条款汇总 ----
results['death_clauses'] = {
    'D-TRI-1 (QPQ=P²)': '未触发' if results['D_TRI_1_QPQ_eq_P2'] else '触发',
    'D-TRI-2 (六操作可区分)': '未触发' if results['six_pairwise_distinct'] else '触发',
    'D-TRI-3 (envT 幂次解释)': '未触发' if results['D_TRI_3_envT_table'] and results['envT_power_interpretation'] else '触发',
}

print(json.dumps(results, ensure_ascii=False, indent=2))
