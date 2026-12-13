import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# BBP（Bailey–Borwein–Plouffe）の式（L1）

研究ノートの検算 `庭_検算_πの桁_繰り返しと頻度とBailey–Crandallの列_2026-12-13.py` に対応する。

  π = Σ_{k≥0} 16^{−k} (4/(8k+1) − 2/(8k+4) − 1/(8k+5) − 1/(8k+6))

証明（BBP の原論文の筋を、変数 y = √2 x に取り替えて √2 が出ないようにしたもの）：

1. `integral_term`：各項は ∫₀¹ (4 − 2y³ − y⁴ − y⁵)(y⁸/16)^k dy に等しい
   （∫₀¹ y^{8k+j−1} dy = 1/(8k+j)）。
2. `hasSum_integral`：和と積分を入れ替えて、和は ∫₀¹ (4 − 2y³ − y⁴ − y⁵)/(1 − y⁸/16) dy
   （等比級数。0 ≤ y ≤ 1 で |各項| ≤ 8·16^{−k} なので優収束定理が使える）。
3. `integral_eq_pi`：その積分は π。原始関数は
   G(y) = 2 log(2 − y²) − 2 log(y² − 2y + 2) + 4 arctan(y − 1) で、G(1) − G(0) = −4 arctan(−1) = π。
   被積分関数は 16(y − 1)/((y² − 2)(y² − 2y + 2)) = 4y/(y² − 2) − (4y − 8)/(y² − 2y + 2) と部分分数に割れる。

Mathlib v4.30.0 には BBP の式は見つからなかった（grep: "Bailey"・"Plouffe"・"BBP" は著者名の行だけ。
π の級数は `Real.tendsto_sum_pi_div_four`（ライプニッツ）・Wallis・Chudnovsky の側にある）。
-/

namespace MathGarden.PiDigitsBaileyCrandall

open Real intervalIntegral MeasureTheory Set
open scoped Interval

/-- BBP の式の第 k 項。 -/
noncomputable def bbpTerm (k : ℕ) : ℝ :=
  ((16 : ℝ) ^ k)⁻¹ * (4 / (8 * k + 1) - 2 / (8 * k + 4) - 1 / (8 * k + 5) - 1 / (8 * k + 6))

/-- 被積分関数の多項式の部分 4 − 2y³ − y⁴ − y⁵。 -/
def poly (y : ℝ) : ℝ := 4 - 2 * y ^ 3 - y ^ 4 - y ^ 5

/-- 第 k 項の被積分関数 (4 − 2y³ − y⁴ − y⁵)(y⁸/16)^k。 -/
noncomputable def F (k : ℕ) (y : ℝ) : ℝ := poly y * (y ^ 8 / 16) ^ k

/-- 1. 第 k 項は ∫₀¹ (4 − 2y³ − y⁴ − y⁵)(y⁸/16)^k dy。 -/
theorem integral_term (k : ℕ) : ∫ y in (0 : ℝ)..1, F k y = bbpTerm k := by
  have hF : ∀ y : ℝ, F k y = ((16 : ℝ) ^ k)⁻¹ *
      (4 * y ^ (8 * k) - 2 * y ^ (8 * k + 3) - y ^ (8 * k + 4) - y ^ (8 * k + 5)) := by
    intro y
    simp only [F, poly, div_pow, pow_add, pow_mul]
    field_simp
  simp_rw [hF]
  rw [intervalIntegral.integral_const_mul]
  have hi : ∀ n : ℕ, IntervalIntegrable (fun y : ℝ => y ^ n) volume 0 1 :=
    fun n => (continuous_pow n).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (((hi _).const_mul 4).sub ((hi _).const_mul 2) |>.sub (hi _))
      (hi _),
    intervalIntegral.integral_sub (((hi _).const_mul 4).sub ((hi _).const_mul 2)) (hi _),
    intervalIntegral.integral_sub ((hi _).const_mul 4) ((hi _).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [integral_pow, one_pow, ne_eq, add_eq_zero, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, sub_zero, bbpTerm]
  push_cast
  ring

/-- 0 ≤ y ≤ 1 なら |F k y| ≤ 8 · 16^{−k}。 -/
theorem norm_F_le (k : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : ‖F k y‖ ≤ 8 * (1 / 16) ^ k := by
  rw [F, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have h3 : y ^ 3 ≤ 1 := pow_le_one₀ hy0 hy1
  have h4 : y ^ 4 ≤ 1 := pow_le_one₀ hy0 hy1
  have h5 : y ^ 5 ≤ 1 := pow_le_one₀ hy0 hy1
  have h8 : y ^ 8 ≤ 1 := pow_le_one₀ hy0 hy1
  have hp : |poly y| ≤ 8 := by
    rw [abs_le, poly]
    constructor <;> nlinarith [pow_nonneg hy0 3, pow_nonneg hy0 4, pow_nonneg hy0 5]
  have hq : |y ^ 8 / 16| ≤ 1 / 16 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  exact mul_le_mul hp (pow_le_pow_left₀ (abs_nonneg _) hq k) (by positivity) (by norm_num)

/-- 被積分関数 (4 − 2y³ − y⁴ − y⁵)/(1 − y⁸/16)。 -/
noncomputable def f (y : ℝ) : ℝ := poly y * (1 - y ^ 8 / 16)⁻¹

/-- 2. 和と積分を入れ替える：Σ_k ∫₀¹ F k = ∫₀¹ f。 -/
theorem hasSum_integral :
    HasSum (fun k => ∫ y in (0 : ℝ)..1, F k y) (∫ y in (0 : ℝ)..1, f y) := by
  have hI : ∀ {t : ℝ}, t ∈ Ι (0 : ℝ) 1 → 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact ⟨ht.1.le, ht.2⟩
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ => 8 * (1 / 16 : ℝ) ^ k) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
  · exact (by unfold F poly; fun_prop : Continuous (F k)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t ht => norm_F_le k (hI ht).1 (hI ht).2
  · exact Filter.Eventually.of_forall fun t _ =>
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8
  · exact _root_.intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t ht => ?_
    obtain ⟨h0, h1⟩ := hI ht
    have hr0 : 0 ≤ t ^ 8 / 16 := by positivity
    have hr1 : t ^ 8 / 16 < 1 := by
      have : t ^ 8 ≤ 1 := pow_le_one₀ h0 h1
      linarith
    exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left (poly t)

/-- 原始関数 G(y) = 2 log(2 − y²) − 2 log(y² − 2y + 2) + 4 arctan(y − 1)。 -/
noncomputable def G (y : ℝ) : ℝ :=
  2 * Real.log (2 - y ^ 2) - 2 * Real.log (y ^ 2 - 2 * y + 2) + 4 * Real.arctan (y - 1)

/-- 部分分数の恒等式（分母を文字 A = 2 − y²、B = y² − 2y + 2、C = (2 + y²)(y² + 2y + 2) にして書く。
16 − y⁸ = A·B·C）。 -/
theorem deriv_identity (y A B C : ℝ) (hA : A = 2 - y ^ 2) (hB : B = y ^ 2 - 2 * y + 2)
    (hCd : C = (2 + y ^ 2) * (y ^ 2 + 2 * y + 2)) (h1 : A ≠ 0) (h2 : B ≠ 0) (h3 : C ≠ 0) :
    (4 - 2 * y ^ 3 - y ^ 4 - y ^ 5) * (16 / (A * B * C)) =
      2 * (-(2 * y) / A) - 2 * ((2 * y - 2) / B) + 4 * (1 / B * 1) := by
  field_simp
  subst hA hB hCd
  ring

/-- 0 ≤ y ≤ 1 で G′ = f。 -/
theorem hasDerivAt_G {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : HasDerivAt G (f y) y := by
  have h1 : 0 < 2 - y ^ 2 := by nlinarith
  have h2 : 0 < y ^ 2 - 2 * y + 2 := by nlinarith [sq_nonneg (y - 1)]
  have hA : HasDerivAt (fun y : ℝ => 2 - y ^ 2) (-(2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub 2
  have hB : HasDerivAt (fun y : ℝ => y ^ 2 - 2 * y + 2) (2 * y - 2) y := by
    have := ((hasDerivAt_pow 2 y).sub ((hasDerivAt_id y).const_mul 2)).add_const 2
    simpa using this
  have hC : HasDerivAt (fun y : ℝ => y - 1) 1 y := (hasDerivAt_id y).sub_const 1
  have hG := (((hA.log h1.ne').const_mul 2).sub ((hB.log h2.ne').const_mul 2)).add
    (hC.arctan.const_mul 4)
  convert hG using 1
  have h3 : 0 < 1 + (y - 1) ^ 2 := by positivity
  have h4 : 0 < 1 - y ^ 8 / 16 := by
    have : y ^ 8 ≤ 1 := pow_le_one₀ hy0 hy1
    linarith
  have hC : (2 + y ^ 2) * (y ^ 2 + 2 * y + 2) ≠ 0 := by positivity
  have hf : 16 - y ^ 8 = (2 - y ^ 2) * (y ^ 2 - 2 * y + 2) * ((2 + y ^ 2) * (y ^ 2 + 2 * y + 2)) := by
    ring
  have e1 : (1 - y ^ 8 / 16)⁻¹ =
      16 / ((2 - y ^ 2) * (y ^ 2 - 2 * y + 2) * ((2 + y ^ 2) * (y ^ 2 + 2 * y + 2))) := by
    rw [← hf, show 1 - y ^ 8 / 16 = (16 - y ^ 8) / 16 by ring, inv_div]
  simp only [f, poly]
  rw [e1, show (1 : ℝ) + (y - 1) ^ 2 = y ^ 2 - 2 * y + 2 by ring]
  rw [deriv_identity y (2 - y ^ 2) (y ^ 2 - 2 * y + 2) ((2 + y ^ 2) * (y ^ 2 + 2 * y + 2))
    rfl rfl rfl h1.ne' h2.ne' hC]

/-- 3. ∫₀¹ (4 − 2y³ − y⁴ − y⁵)/(1 − y⁸/16) dy = π。 -/
theorem integral_eq_pi : ∫ y in (0 : ℝ)..1, f y = π := by
  have hcont : ContinuousOn f (uIcc 0 1) := by
    have hf : f = fun y => (4 - 2 * y ^ 3 - y ^ 4 - y ^ 5) * (1 - y ^ 8 / 16)⁻¹ := rfl
    rw [hf]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_)
    rw [uIcc_of_le zero_le_one] at hy
    have : y ^ 8 ≤ 1 := pow_le_one₀ hy.1 hy.2
    linarith
  rw [integral_eq_sub_of_hasDerivAt (fun y hy => by
      rw [uIcc_of_le zero_le_one] at hy
      exact hasDerivAt_G hy.1 hy.2) (hcont.intervalIntegrable)]
  simp only [G]
  norm_num
  ring

/-- **BBP の式**：π = Σ_{k≥0} 16^{−k} (4/(8k+1) − 2/(8k+4) − 1/(8k+5) − 1/(8k+6))。 -/
theorem hasSum_bbp : HasSum bbpTerm π := by
  have := hasSum_integral
  simp_rw [integral_term, integral_eq_pi] at this
  exact this

end MathGarden.PiDigitsBaileyCrandall
