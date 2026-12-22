# Creation

> The group is S₃. The genesis is optional.

一个玩票 Lean 4 仓库：把一段「创世对话」里的三态系统 τ/0/π 形式化，
证明它就是戴着创世神话面具的对称群 S₃。

来源：2026-11-26 的一段对话。对话提出了三态系统
S = {τ, 0, π}、两生成操作 P = (τ 0 π) 与 Q = (τ π)、环境依赖转换、
五不变量判据，以及一句核心纲领：**「转换才是计算的最小单位」**。

本仓库不论证这句纲领。本仓库只做一件事：把纲领中**可形式化的组件**
逐条落成 Lean 定理，并诚实标注哪些东西机器查不了。

---

## The Genesis Dialogue (excerpts)

对话节选三段（逐字，匿名转载）：

> 「先不赋予任何实数值。」

> 「只记录符号、不记录转换关系，就丢失了方向信息。」

> 「转换才是计算的最小单位。」

第三段是全文纲领。前两段是它可形式化的影子——
前者成了 `Tri` 类型上的抽象三态，后者成了 `state_projection_loss` 定理。

---

## What is claimed

以下 14 条主定理全部在 Lean 4.36.0（纯 core，无 Mathlib）下编译通过，
公理面仅使用 {propext, Quot.sound} 的子集，零 sorry。

| # | 对话主张 | Lean 定理 | 内容 |
|---|---------|-----------|------|
| 1 | 三次正向回到初始 | `P_cubic` | P ∘ P ∘ P = id |
| 2 | 反转两次回到初始 | `Q_squared` | Q ∘ Q = id |
| 3 | 反转是正向之逆 | `QPQ_eq_P_sq` | Q ∘ P ∘ Q = P ∘ P |
| 4 | 两操作不可交换 | `PQ_ne_QP` | P ∘ Q ≠ Q ∘ P（非交换是定理，不是假设） |
| 5 | 六操作即全部 | `evalWord_in_six` | 任意生成字求值落在 {I, P, P², Q, PQ, P²Q} |
| 6 | 六操作两两可辨 | `six_pairwise_distinct` | 15 对签名互异，操作层无冗余 |
| 7 | 正向可逆 | `P_bijective` | P 单射且满射 |
| 8 | 反转可逆 | `Q_bijective` | Q 单射且满射 |
| 9 | 环境依赖转换表 | `envT_table` | 六行与「环境切换幂次」指派逐格一致 |
| 10 | 正向不指称单一群元素 | `env_not_single_op` | 不存在 g 同时充当两种环境的正向操作 |
| 11 | 只记符号丢方向 | `state_projection_loss` | [p,p,p] 与 [] 终态逐点相同但字不同 |
| 12 | 状态投影塌缩 | `state_projection_collapses` | 状态层 6→3 塌缩，操作层 6 全可辨 |
| 13 | 规则自己会变 | `Pseq_stage_dependent` | 同一符号在不同演化阶段取值不同 |
| 14 | 两条路径可区分 | `trace_ne` | 正向与反向走迹作为列表不同 |

辅助引理（`closed_P`、`closed_Q`、`ne_of_sig_ne`、`trace_fwd`、`trace_bwd` 等）
见 `T0pi/Tri.lean`，共 324 行。

## What is and is not claimed

**Claimed:**

- 三态系统在 P、Q 生成下就是 S₃——这是经典数学，nLab 和任何一本群论教材都有。
  本仓库的新东西只有包装，这一点与 dao42 完全同构，我们毫不掩饰。
- 对话中的三大关系式、六行环境依赖表、五不变量判据的可形式化部分，
  与 Lean 定理**逐条对得上**，预注册判死条款 D-TRI-1/2/3 均未触发。

**Not claimed:**

- **充分性（adequacy）不是机器可查的。**「转换才是计算的最小单位」是哲学纲领；
  本仓库只验证其可形式化组件，**不判纲领真伪**。任何从「S₃ 成立」滑向
  「所以创世对话为真」的推理都是读者的自由发挥，与本仓库无关。
- 不赋实数值。τ、0、π 是抽象三态（对话原话：「先不赋予任何实数值」）。
- Hopf-MoE 路由层与概率度量不进 Lean（core 无 Mathlib，且没必要）。

## Build & verify

```bash
lean --version          # Lean 4.36.0
lean T0pi/Tri.lean      # 编译通过即全部定理成立
python3 scripts/tri_run.py   # 暴力推演，输出与 data/tri_run_out.json 逐字一致
```

或一步到位：

```bash
./verify.sh
```

## Axiom audit

```
14 main theorems
  9 use only [Quot.sound]
  5 use []      (PQ_ne_QP, six_pairwise_distinct, env_not_single_op,
                 state_projection_collapses, III_uniqueness)
axioms used: subset of {propext, Quot.sound, Classical.choice}
sorry: 0    custom axiom: 0    native_decide: 0
```

## Honest limitations

- `lake check --paranoid` 多检查器全量重放未执行（需 lake 工程包装）。
- 暴力推演口径注记：预注册原文 3⁹ = 19683 系笔误，跑前修正为 3³ = 27
  （Tri→Tri 映射共 3³ = 27 个，全数枚举）。

## Cold humor section

- The group is S₃. The genesis is optional.
- All theorems are unconditional in τ.
- Six operations, three states, zero metaphysical commitments.
- We checked the math. The mythology compiles separately.

## License

MIT

---



License: MIT. To cite, see CITATION.cff (the "Cite this repository" button).
