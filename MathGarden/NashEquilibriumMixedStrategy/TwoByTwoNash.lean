import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 記事 `ナッシュ均衡と混合戦略_…_2026-12-12` §1・§2（L1）

記事の文（記事から写す）：

> 純粋戦略では存在しないことがある（じゃんけん）が、確率で手を選ぶ混合戦略まで広げると
> 有限ゲームには必ずある（Nash 1950, 1951）。

ここで確かめるのは 2 人・2 手（2×2 の双行列ゲーム）の場合だけ。
行の人の利得行列を `A`、列の人の利得行列を `B`（どちらも `Fin 2 → Fin 2 → ℝ`、`A i j` は行の人が手 i、
列の人が手 j を出したときの行の人の利得）とし、行の人が手 0 を確率 p、列の人が手 0 を確率 q で出す。
期待利得 `payoff A p q` は p について 1 次式なので、最善応答は「傾き」の符号で決まる。
証明は傾きの符号による直接の場合分け（不動点定理は使わない）。混合の均衡は、記事 §2 の
「相手を無差別にする確率」＝傾きが 0 になる確率として作る。

Mathlib v4.30.0 には、ナッシュ均衡の宣言は見つからなかった（grep: "Nash" は著者名だけ、"equilibri" は 0 件）。
-/

namespace MathGarden.NashEquilibriumMixedStrategy

open Set

/-- 行の人が手 0 を確率 p、列の人が手 0 を確率 q で出すときの、利得行列 `M` の期待値。 -/
def payoff (M : Fin 2 → Fin 2 → ℝ) (p q : ℝ) : ℝ :=
  p * q * M 0 0 + p * (1 - q) * M 0 1 + (1 - p) * q * M 1 0 + (1 - p) * (1 - q) * M 1 1

/-- (p, q) が混合戦略のナッシュ均衡：どちらも確率で、行の人がどの p' に変えても、
列の人がどの q' に変えても、自分の期待利得は増えない。 -/
def IsNash (A B : Fin 2 → Fin 2 → ℝ) (p q : ℝ) : Prop :=
  p ∈ Icc (0 : ℝ) 1 ∧ q ∈ Icc (0 : ℝ) 1 ∧
    (∀ p' ∈ Icc (0 : ℝ) 1, payoff A p' q ≤ payoff A p q) ∧
    ∀ q' ∈ Icc (0 : ℝ) 1, payoff B p q' ≤ payoff B p q

/-- 1 次式 r ↦ r * y + (1 - r) * x の、x と y の符号が逆のときの根 x / (x - y) は [0, 1] に入る。 -/
theorem root_spec {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    x / (x - y) ∈ Icc (0 : ℝ) 1 ∧ x / (x - y) * y + (1 - x / (x - y)) * x = 0 := by
  rcases eq_or_lt_of_le (sub_nonneg.mpr (hy.trans hx)) with h | h
  · have hxy : x = y := by linarith
    have h0 : x = 0 := by linarith
    subst hxy
    simp [h0]
  · refine ⟨⟨div_nonneg hx h.le, (div_le_one h).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring

/-- `root_spec` の符号を入れ替えた形。 -/
theorem root_spec' {x y : ℝ} (hx : x ≤ 0) (hy : 0 ≤ y) :
    x / (x - y) ∈ Icc (0 : ℝ) 1 ∧ x / (x - y) * y + (1 - x / (x - y)) * x = 0 := by
  have h := root_spec (x := -x) (y := -y) (by linarith) (by linarith)
  have e : -x / (-x - -y) = x / (x - y) := by
    rw [show -x - -y = -(x - y) by ring, neg_div_neg_eq]
  rw [e] at h
  refine ⟨h.1, by linarith [h.2]⟩

/-- 行の人の期待利得は p について 1 次式：傾きは q * (A00 - A10) + (1 - q) * (A01 - A11)。 -/
theorem payoff_row (M : Fin 2 → Fin 2 → ℝ) (p q : ℝ) :
    payoff M p q = p * (q * (M 0 0 - M 1 0) + (1 - q) * (M 0 1 - M 1 1))
      + (q * M 1 0 + (1 - q) * M 1 1) := by
  unfold payoff; ring

/-- 列の人の期待利得は q について 1 次式：傾きは p * (B00 - B01) + (1 - p) * (B10 - B11)。 -/
theorem payoff_col (M : Fin 2 → Fin 2 → ℝ) (p q : ℝ) :
    payoff M p q = q * (p * (M 0 0 - M 0 1) + (1 - p) * (M 1 0 - M 1 1))
      + (p * M 0 1 + (1 - p) * M 1 1) := by
  unfold payoff; ring

/-- 傾き s の 1 次式 r ↦ r * s で、r が最善応答であること。 -/
def IsBR (r s : ℝ) : Prop := ∀ r' ∈ Icc (0 : ℝ) 1, r' * s ≤ r * s

theorem isBR_one {s : ℝ} (hs : 0 ≤ s) : IsBR 1 s := fun _ hr' =>
  mul_le_mul_of_nonneg_right hr'.2 hs

theorem isBR_zero {s : ℝ} (hs : s ≤ 0) : IsBR 0 s := fun r' hr' => by
  rw [zero_mul]; exact mul_nonpos_of_nonneg_of_nonpos hr'.1 hs

theorem isBR_of_eq_zero {s : ℝ} (r : ℝ) (hs : s = 0) : IsBR r s := fun _ _ => by simp [hs]

/-- 均衡の条件を、傾きによる最善応答の条件に言い換える。 -/
theorem isNash_of_isBR {A B : Fin 2 → Fin 2 → ℝ} {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (h1 : IsBR p (q * (A 0 0 - A 1 0) + (1 - q) * (A 0 1 - A 1 1)))
    (h2 : IsBR q (p * (B 0 0 - B 0 1) + (1 - p) * (B 1 0 - B 1 1))) : IsNash A B p q := by
  refine ⟨hp, hq, fun p' hp' => ?_, fun q' hq' => ?_⟩
  · rw [payoff_row A p' q, payoff_row A p q]; linarith [h1 p' hp']
  · rw [payoff_col B p q', payoff_col B p q]; linarith [h2 q' hq']

/-- **2×2 の双行列ゲームには、混合戦略のナッシュ均衡が必ずある。** -/
theorem exists_nash (A B : Fin 2 → Fin 2 → ℝ) : ∃ p q : ℝ, IsNash A B p q := by
  -- 行の人の傾き：q = 0 のとき a0、q = 1 のとき a1。列の人の傾き：p = 0 のとき b0、p = 1 のとき b1。
  set a0 := A 0 1 - A 1 1
  set a1 := A 0 0 - A 1 0
  set b0 := B 1 0 - B 1 1
  set b1 := B 0 0 - B 0 1
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- 傾きの値（端点）
  have ea0 : (0 : ℝ) * a1 + (1 - 0) * a0 = a0 := by ring
  have ea1 : (1 : ℝ) * a1 + (1 - 1) * a0 = a1 := by ring
  have eb0 : (0 : ℝ) * b1 + (1 - 0) * b0 = b0 := by ring
  have eb1 : (1 : ℝ) * b1 + (1 - 1) * b0 = b1 := by ring
  rcases le_total 0 a0 with h0 | h0 <;> rcases le_total 0 a1 with h1 | h1
  · -- 行の人は q によらず手 0（p = 1）が最善
    have hrow : ∀ q ∈ Icc (0 : ℝ) 1, IsBR 1 (q * a1 + (1 - q) * a0) := fun q hq =>
      isBR_one (by nlinarith [hq.1, hq.2])
    rcases le_total 0 b1 with hb | hb
    · exact ⟨1, 1, isNash_of_isBR I1 I1 (hrow 1 I1) (by rw [eb1]; exact isBR_one hb)⟩
    · exact ⟨1, 0, isNash_of_isBR I1 I0 (hrow 0 I0) (by rw [eb1]; exact isBR_zero hb)⟩
  · -- a1 ≤ 0 ≤ a0
    rcases le_total b1 0 with hb1' | hb1'
    · exact ⟨1, 0, isNash_of_isBR I1 I0 (by rw [ea0]; exact isBR_one h0)
        (by rw [eb1]; exact isBR_zero hb1')⟩
    rcases le_total 0 b0 with hb0' | hb0'
    · exact ⟨0, 1, isNash_of_isBR I0 I1 (by rw [ea1]; exact isBR_zero h1)
        (by rw [eb0]; exact isBR_one hb0')⟩
    -- b0 ≤ 0 ≤ b1：混合の均衡
    obtain ⟨hp, hpz⟩ := root_spec' hb0' hb1'
    obtain ⟨hq, hqz⟩ := root_spec h0 h1
    exact ⟨b0 / (b0 - b1), a0 / (a0 - a1), isNash_of_isBR hp hq
      (isBR_of_eq_zero _ hqz) (isBR_of_eq_zero _ hpz)⟩
  · -- a0 ≤ 0 ≤ a1
    rcases le_total 0 b1 with hb1' | hb1'
    · exact ⟨1, 1, isNash_of_isBR I1 I1 (by rw [ea1]; exact isBR_one h1)
        (by rw [eb1]; exact isBR_one hb1')⟩
    rcases le_total b0 0 with hb0' | hb0'
    · exact ⟨0, 0, isNash_of_isBR I0 I0 (by rw [ea0]; exact isBR_zero h0)
        (by rw [eb0]; exact isBR_zero hb0')⟩
    -- b1 ≤ 0 ≤ b0：混合の均衡
    obtain ⟨hp, hpz⟩ := root_spec hb0' hb1'
    obtain ⟨hq, hqz⟩ := root_spec' h0 h1
    exact ⟨b0 / (b0 - b1), a0 / (a0 - a1), isNash_of_isBR hp hq
      (isBR_of_eq_zero _ hqz) (isBR_of_eq_zero _ hpz)⟩
  · -- 行の人は q によらず手 1（p = 0）が最善
    have hrow : ∀ q ∈ Icc (0 : ℝ) 1, IsBR 0 (q * a1 + (1 - q) * a0) := fun q hq =>
      isBR_zero (by nlinarith [hq.1, hq.2])
    rcases le_total 0 b0 with hb | hb
    · exact ⟨0, 1, isNash_of_isBR I0 I1 (hrow 1 I1) (by rw [eb0]; exact isBR_one hb)⟩
    · exact ⟨0, 0, isNash_of_isBR I0 I0 (hrow 0 I0) (by rw [eb0]; exact isBR_zero hb)⟩

end MathGarden.NashEquilibriumMixedStrategy
