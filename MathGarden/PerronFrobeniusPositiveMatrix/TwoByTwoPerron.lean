import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# 記事 `ペロン＝フロベニウスの定理_…_2026-11-08` §1・定理 3.1 の 2×2 の場合（L1）

記事の文（記事から写す。題）：

> 成分がすべて正の行列では、絶対値が最大の固有値 r は正の実数で単純、固有ベクトルは成分がすべて正にとれ、
> ほかの固有値は絶対値が r より小さい。

ここで確かめるのは **2×2** の正の行列 `!![a, b; c, d]`（a, b, c, d > 0）の場合だけ。
r = (a + d + √((a − d)² + 4bc)) / 2 とおき、

* r > 0、
* 成分がすべて正のベクトル v = (b, r − a) で A v = r v、
* 複素数の固有値 μ（0 でない複素ベクトル w で A w = μ w）で μ ≠ r のものは、|μ| < r

を示す。最後の主張は複素固有値まで含めている：固有ベクトルの 2 本の式から特性多項式 μ² − (a+d)μ + (ad − bc) = 0 を
出し、それを (μ − r)(μ − r') と因数分解する（r' = (a + d − √…)/2）。r − r' = √… > 0、r + r' = a + d > 0 から |r'| < r。
証明は記事 §3 の一般の論法（Collatz–Wielandt）ではなく、2 次方程式の根の公式による直接計算。

Mathlib v4.30.0 には、ペロン＝フロベニウスの定理の宣言は見つからなかった
（grep: "Perron" は `LinearAlgebra/RootSystem/GeckConstruction/Semisimple.lean` の TODO コメントと
`LinearAlgebra/Matrix/Irreducible/Defs.lean` のタグ・文献名だけ。既約・原始の定義はそのファイルにある）。
-/

namespace MathGarden.PerronFrobeniusPositiveMatrix

open Matrix

/-- 正の 2×2 行列のペロン根 r = (a + d + √((a − d)² + 4bc)) / 2。 -/
noncomputable def perronRoot (a b c d : ℝ) : ℝ :=
  (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2

/-- **2×2 のペロンの定理**：成分がすべて正の 2×2 行列について、r = `perronRoot a b c d` は正の固有値で、
成分がすべて正の固有ベクトルを持ち、r 以外の（複素）固有値の絶対値は r より小さい。 -/
theorem perron_two_by_two (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < perronRoot a b c d ∧
      (∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ !![a, b; c, d] *ᵥ v = perronRoot a b c d • v) ∧
      ∀ (μ : ℂ) (w : Fin 2 → ℂ), w ≠ 0 →
        !![(a : ℂ), b; c, d] *ᵥ w = μ • w → μ ≠ (perronRoot a b c d : ℂ) →
          ‖μ‖ < perronRoot a b c d := by
  set D := (a - d) ^ 2 + 4 * b * c with hD
  have hDpos : 0 < D := by positivity
  set s := Real.sqrt D with hs_def
  have hs0 : 0 < s := Real.sqrt_pos.mpr hDpos
  have hs2 : s ^ 2 = D := Real.sq_sqrt hDpos.le
  have hsad : a - d < s := by nlinarith
  set r := perronRoot a b c d with hr_def
  have hr : r = (a + d + s) / 2 := rfl
  have hrpos : 0 < r := by rw [hr]; linarith
  refine ⟨hrpos, ⟨![b, r - a], ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · simpa using hb
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hr]; linarith
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hr]
      linear_combination (-1 / 4 : ℝ) * hs2
  · intro μ w hw hμ hne
    have e0 := congrFun hμ 0
    have e1 := congrFun hμ 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    -- 特性多項式
    have hp0 : (μ ^ 2 - (a + d) * μ + (a * d - b * c)) * w 0 = 0 := by
      linear_combination (↑d - μ) * e0 - (↑b : ℂ) * e1
    have hp1 : (μ ^ 2 - (a + d) * μ + (a * d - b * c)) * w 1 = 0 := by
      linear_combination (↑a - μ) * e1 - (↑c : ℂ) * e0
    have hchar : μ ^ 2 - (a + d) * μ + (a * d - b * c) = 0 := by
      by_contra hne'
      apply hw
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp hp0).resolve_left hne'
      · exact (mul_eq_zero.mp hp1).resolve_left hne'
    -- 因数分解：(μ - r)(μ - r') = 0
    set r' : ℝ := (a + d - s) / 2 with hr'
    have hs2C : (s : ℂ) ^ 2 = (a - d) ^ 2 + 4 * b * c := by
      rw [hD] at hs2; exact_mod_cast hs2
    have hfac : (μ - r) * (μ - r') = 0 := by
      rw [hr, hr']; push_cast
      linear_combination hchar - (1 / 4 : ℂ) * hs2C
    have hμr' : μ = r' := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · exact sub_eq_zero.mp h
    rw [hμr', Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> rw [hr', hr] <;> linarith

end MathGarden.PerronFrobeniusPositiveMatrix
