/-! # T0π 可转换三态关系系统：S₃ 骨架形式化
来源：2026-11-26 的一段对话（匿名转载）。
三态 S = {τ, 0, π}，P = (τ 0 π) 三循环，Q = (τ π) 对换。
验证：P³=I、Q²=I、QPQ=P⁻¹、生成六元群、六操作两两可区分、
环境依赖转换表、状态投影丢信息、五不变量判据。
core Lean 4.36，无 Mathlib。 -/

namespace T0pi

/-! ## 三态与两生成操作 -/

/-- 三态：τ、0、π。不赋实数值（对话明确「先不赋予任何实数值」）。 -/
inductive Tri where
  | tau | zero | pi
  deriving DecidableEq, Repr

/-- 正向转换 P = (τ 0 π)：τ→0→π→τ。 -/
def P : Tri → Tri
  | .tau => .zero
  | .zero => .pi
  | .pi => .tau

/-- 反转操作 Q = (τ π)：交换 τ 与 π，保持 0 不变。 -/
def Q : Tri → Tri
  | .tau => .pi
  | .zero => .zero
  | .pi => .tau

/-! ## 对话三大关系式（判死条款 D-TRI-1） -/

/-- P³ = I：三次正向转换回到初始状态。 -/
theorem P_cubic : P ∘ P ∘ P = id := by
  funext s; cases s <;> rfl

/-- Q² = I。 -/
theorem Q_squared : Q ∘ Q = id := by
  funext s; cases s <;> rfl

/-- QPQ = P⁻¹ = P²。 -/
theorem QPQ_eq_P_sq : Q ∘ P ∘ Q = P ∘ P := by
  funext s; cases s <;> rfl

/-! ## 非交换结构 -/

/-- P∘Q ≠ Q∘P：非交换是定理，不是假设。 -/
theorem PQ_ne_QP : P ∘ Q ≠ Q ∘ P := by
  intro h
  have h1 : (P ∘ Q) Tri.tau = (Q ∘ P) Tri.tau := by rw [h]
  exact Tri.noConfusion h1

/-! ## 六元生成群（封闭性 I-1） -/

/-- 生成字：p、q 两个字母。 -/
inductive Gen where
  | p | q

def applyGen : Gen → (Tri → Tri) → (Tri → Tri)
  | .p, f => P ∘ f
  | .q, f => Q ∘ f

def evalWord : List Gen → Tri → Tri
  | [] => id
  | g :: gs => applyGen g (evalWord gs)

/-- 封闭性（左复合）：六元素集对 P 复合封闭。 -/
theorem closed_P : ∀ f : Tri → Tri,
    f = id ∨ f = P ∨ f = (P ∘ P) ∨ f = Q ∨ f = (P ∘ Q) ∨ f = (P ∘ P ∘ Q) →
    P ∘ f = id ∨ P ∘ f = P ∨ P ∘ f = (P ∘ P) ∨ P ∘ f = Q ∨ P ∘ f = (P ∘ Q) ∨ P ∘ f = (P ∘ P ∘ Q) := by
  intro f hf
  rcases hf with h | h | h | h | h | h <;> subst h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl (by funext s; cases s <;> rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by funext s; cases s <;> rfl))))

/-- 封闭性（左复合）：六元素集对 Q 复合封闭。 -/
theorem closed_Q : ∀ f : Tri → Tri,
    f = id ∨ f = P ∨ f = (P ∘ P) ∨ f = Q ∨ f = (P ∘ Q) ∨ f = (P ∘ P ∘ Q) →
    Q ∘ f = id ∨ Q ∘ f = P ∨ Q ∘ f = (P ∘ P) ∨ Q ∘ f = Q ∨ Q ∘ f = (P ∘ Q) ∨ Q ∘ f = (P ∘ P ∘ Q) := by
  intro f hf
  rcases hf with h | h | h | h | h | h <;> subst h
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by funext s; cases s <;> rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by funext s; cases s <;> rfl)))))
  · exact Or.inl (by funext s; cases s <;> rfl)
  · exact Or.inr (Or.inr (Or.inl (by funext s; cases s <;> rfl)))
  · exact Or.inr (Or.inl (by funext s; cases s <;> rfl))

/-- 任意生成字求值必为六操作之一：{I, P, P², Q, PQ, P²Q} 是 P、Q 生成的全部。 -/
theorem evalWord_in_six : ∀ w : List Gen,
    evalWord w = id ∨ evalWord w = P ∨ evalWord w = (P ∘ P) ∨ evalWord w = Q ∨
    evalWord w = (P ∘ Q) ∨ evalWord w = (P ∘ P ∘ Q) := by
  intro w
  induction w with
  | nil => exact Or.inl rfl
  | cons g gs ih =>
    cases g with
    | p =>
      rw [show evalWord (Gen.p :: gs) = P ∘ evalWord gs from rfl]
      exact closed_P _ ih
    | q =>
      rw [show evalWord (Gen.q :: gs) = Q ∘ evalWord gs from rfl]
      exact closed_Q _ ih

/-! ## 六操作两两可区分（唯一性 III：操作层无冗余） -/

/-- 三点签名：操作由其在 τ、0、π 上的取值完全决定。 -/
def sig (f : Tri → Tri) : Tri × Tri × Tri := (f Tri.tau, f Tri.zero, f Tri.pi)

theorem ne_of_sig_ne {f g : Tri → Tri} (h : sig f ≠ sig g) : f ≠ g := by
  intro h'
  exact h (by rw [h'])

/-- 六操作两两可区分：15 对签名互异（判死条款 D-TRI-2 未触发）。 -/
theorem six_pairwise_distinct :
    id ≠ P ∧ id ≠ (P ∘ P) ∧ id ≠ Q ∧ id ≠ (P ∘ Q) ∧ id ≠ (P ∘ P ∘ Q) ∧
    P ≠ (P ∘ P) ∧ P ≠ Q ∧ P ≠ (P ∘ Q) ∧ P ≠ (P ∘ P ∘ Q) ∧
    (P ∘ P) ≠ Q ∧ (P ∘ P) ≠ (P ∘ Q) ∧ (P ∘ P) ≠ (P ∘ P ∘ Q) ∧
    Q ≠ (P ∘ Q) ∧ Q ≠ (P ∘ P ∘ Q) ∧
    (P ∘ Q) ≠ (P ∘ P ∘ Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)
  · exact ne_of_sig_ne (by decide)

/-! ## 可逆性与信息守恒（II-1 / V） -/

/-- 双射 = 单射 + 满射（core 无 Function.Bijective，自建）。 -/
def Bijective (f : Tri → Tri) : Prop := Function.Injective f ∧ Function.Surjective f

/-- P 可逆（单射）：由 P³ = I，左逆为 P²。 -/
theorem P_injective : Function.Injective P := by
  intro a b h
  have h1 : (P ∘ P ∘ P) a = (P ∘ P ∘ P) b := congrArg (P ∘ P) h
  rw [P_cubic] at h1
  exact h1

/-- Q 可逆（单射）：由 Q² = I，左逆为 Q。 -/
theorem Q_injective : Function.Injective Q := by
  intro a b h
  have h1 : (Q ∘ Q) a = (Q ∘ Q) b := congrArg Q h
  rw [Q_squared] at h1
  exact h1

theorem P_surjective : Function.Surjective P := by
  intro y
  cases y with
  | tau => exact ⟨Tri.pi, rfl⟩
  | zero => exact ⟨Tri.tau, rfl⟩
  | pi => exact ⟨Tri.zero, rfl⟩

theorem Q_surjective : Function.Surjective Q := by
  intro y
  cases y with
  | tau => exact ⟨Tri.pi, rfl⟩
  | zero => exact ⟨Tri.zero, rfl⟩
  | pi => exact ⟨Tri.tau, rfl⟩

/-- 可逆转换：信息可恢复，不发生状态信息损失（对话 A 类）。 -/
theorem P_bijective : Bijective P := ⟨P_injective, P_surjective⟩
theorem Q_bijective : Bijective Q := ⟨Q_injective, Q_surjective⟩

/-- 不可逆转换（对话 B 类：A→B, C→B）：不同状态汇聚，原始信息丢失。 -/
def collapse : Tri → Tri
  | .tau => .zero
  | .zero => .zero
  | .pi => .zero

theorem collapse_not_injective : ¬ Function.Injective collapse := by
  intro h
  have h2 : (Tri.tau : Tri) = Tri.pi := h rfl
  exact absurd h2 (by decide)

/-! ## 环境依赖转换（第三步：打破固定三态循环） -/

inductive Op where
  | fwd | bwd
  deriving DecidableEq

inductive Env where
  | A | B
  deriving DecidableEq

/-- 环境依赖转换 T(s,a,e)。对话六行与「环境切换幂次」解释完全一致：
    正向·A = P，正向·B = P²，反向·A = P²，反向·B = P。 -/
def envT : Tri → Op → Env → Tri
  | s, .fwd, .A => P s
  | s, .fwd, .B => P (P s)
  | s, .bwd, .A => P (P s)
  | s, .bwd, .B => P s

/-- 对话六行逐一核对（判死条款 D-TRI-3 未触发）。 -/
theorem envT_table :
    envT Tri.tau Op.fwd Env.A = Tri.zero ∧
    envT Tri.tau Op.fwd Env.B = Tri.pi ∧
    envT Tri.zero Op.fwd Env.A = Tri.pi ∧
    envT Tri.zero Op.fwd Env.B = Tri.tau ∧
    envT Tri.pi Op.bwd Env.A = Tri.zero ∧
    envT Tri.pi Op.bwd Env.B = Tri.tau :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 同一符号在不同环境下产生不同转换结果（对话原话的定理形式）。 -/
theorem envT_env_dependent : envT Tri.tau Op.fwd Env.A ≠ envT Tri.tau Op.fwd Env.B := by
  intro h
  exact Tri.noConfusion h

/-- 环境依赖的「正向」不指称单一群元素：不存在 g 同时充当两种环境的正向操作。 -/
theorem env_not_single_op : ¬ ∃ g : Tri → Tri,
    (∀ s, envT s Op.fwd Env.A = g s) ∧ (∀ s, envT s Op.fwd Env.B = g s) := by
  rintro ⟨g, h1, h2⟩
  have h3 : envT Tri.tau Op.fwd Env.A = envT Tri.tau Op.fwd Env.B := by rw [h1, h2]
  exact Tri.noConfusion h3

/-! ## 信息存在于转换操作里（第六步观察的定理形式） -/

/-- 状态投影：从固定初态出发，字 ↦ 终态。 -/
def finalState (w : List Gen) (s : Tri) : Tri := evalWord w s

/-- P³ 与空字逐点同终态——状态投影不区分它们。 -/
theorem P3_pointwise (s : Tri) : P (P (P s)) = finalState [Gen.p, Gen.p, Gen.p] s := rfl

/-- 状态投影丢信息：[p,p,p] 与 [] 终态逐点相同，但作为操作序列不同——
    「只记录符号不记录转换关系就丢失方向信息」。 -/
theorem state_projection_loss :
    (∀ s : Tri, finalState [Gen.p, Gen.p, Gen.p] s = finalState [] s) ∧
    ([Gen.p, Gen.p, Gen.p] ≠ ([] : List Gen)) := by
  constructor
  · intro s
    have h := congrFun P_cubic s
    exact h
  · intro h
    exact List.cons_ne_nil _ _ h

/-- 方向信息：按操作函数走迹。 -/
def traceWith (f : Tri → Tri) : Tri → Nat → List Tri
  | s, 0 => [s]
  | s, n+1 => s :: traceWith f (f s) n

/-- 正向路径：T₊ 两次，τ→0→π。 -/
theorem trace_fwd : traceWith P Tri.tau 2 = [Tri.tau, Tri.zero, Tri.pi] := rfl

/-- 反向路径：T₋ = P² 两次，π→0→τ。 -/
theorem trace_bwd : traceWith (P ∘ P) Tri.pi 2 = [Tri.pi, Tri.zero, Tri.tau] := rfl

/-- 两条路径访问的符号集相同（只记符号则方向信息丢失）。 -/
theorem trace_same_set : ∀ x : Tri,
    (x ∈ traceWith P Tri.tau 2 ↔ x ∈ traceWith (P ∘ P) Tri.pi 2) := by
  intro x
  cases x <;> simp [trace_fwd, trace_bwd]

/-- 但路径不同（列表层面方向可辨）。 -/
theorem trace_ne : traceWith P Tri.tau 2 ≠ traceWith (P ∘ P) Tri.pi 2 := by
  intro h
  rw [trace_fwd, trace_bwd] at h
  exact absurd h (by decide)

/-- 正向与反向转换本身不同：T₊ ≠ T₋（方向信息只存在于操作层）。 -/
theorem direction_in_operations : P ≠ P ∘ P := six_pairwise_distinct.2.2.2.2.2.1

/-- 状态投影塌缩：从 τ 看，I 与 PQ 同终态，但六操作两两可区分——
    「不能因为六种操作就说信息容量从三变六，要看可区分性与冗余」的精确形式：
    状态层 6→3 塌缩，操作层 6 全可辨。 -/
theorem state_projection_collapses :
    (id : Tri → Tri) Tri.tau = (P ∘ Q) Tri.tau ∧ id ≠ (P ∘ Q) :=
  ⟨rfl, six_pairwise_distinct.2.2.2.1⟩

/-! ## 元自动机（第五步：系统自己改变规则） -/

/-- 演化阶段规则 P_t：P₁(τ)=0、P₂(τ)=π、P₃(τ)=τ（对话原例）。 -/
def Pseq : Nat → Tri → Tri
  | 0 => P
  | 1 => P ∘ P
  | _ => id

theorem Pseq_stage_dependent :
    Pseq 0 Tri.tau ≠ Pseq 1 Tri.tau ∧ Pseq 1 Tri.tau ≠ Pseq 2 Tri.tau := by
  constructor <;> decide

/-- 符号含义由规则环境决定，不由固定位置决定（对话原话的定理形式）。 -/
theorem Pseq_table : Pseq 0 Tri.tau = Tri.zero ∧ Pseq 1 Tri.tau = Tri.pi ∧ Pseq 2 Tri.tau = Tri.tau :=
  ⟨rfl, rfl, rfl⟩

/-! ## 五不变量判据记分板（第七步） -/

/-- I-1 封闭性：任意生成字求值仍在六操作集内。 -/
theorem I1_closure : ∀ w : List Gen,
    evalWord w = id ∨ evalWord w = P ∨ evalWord w = (P ∘ P) ∨ evalWord w = Q ∨
    evalWord w = (P ∘ Q) ∨ evalWord w = (P ∘ P ∘ Q) := evalWord_in_six

/-- II-1 可逆性：两生成操作皆双射。 -/
theorem II1_invertibility : Bijective P ∧ Bijective Q :=
  ⟨P_bijective, Q_bijective⟩

/-- III 唯一性：六操作两两可区分（操作层无可辨冗余）。 -/
theorem III_uniqueness :
    id ≠ P ∧ id ≠ (P ∘ P) ∧ id ≠ Q ∧ id ≠ (P ∘ Q) ∧ id ≠ (P ∘ P ∘ Q) ∧
    P ≠ (P ∘ P) ∧ P ≠ Q ∧ P ≠ (P ∘ Q) ∧ P ≠ (P ∘ P ∘ Q) ∧
    (P ∘ P) ≠ Q ∧ (P ∘ P) ≠ (P ∘ Q) ∧ (P ∘ P) ≠ (P ∘ P ∘ Q) ∧
    Q ≠ (P ∘ Q) ∧ Q ≠ (P ∘ P ∘ Q) ∧ (P ∘ Q) ≠ (P ∘ P ∘ Q) :=
  six_pairwise_distinct

/-- IV 稳定性：三次正向回到初始；反转两次回到初始。 -/
theorem IV_stability : (P ∘ P ∘ P = id) ∧ (Q ∘ Q = id) := ⟨P_cubic, Q_squared⟩

/-- V 信息守恒：可逆操作不丢信息；不可逆操作（collapse）丢信息。 -/
theorem V_information : Bijective P ∧ Bijective Q ∧
    ¬ Function.Injective collapse :=
  ⟨P_bijective, Q_bijective, collapse_not_injective⟩

end T0pi
