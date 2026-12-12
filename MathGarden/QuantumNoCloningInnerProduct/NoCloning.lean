import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# 記事 `未知の量子状態を複製する装置は作れない_…_2026-11-22` §3・§5（L1）

記事の文（記事から写す）：

> 複製不可能定理が言っているのは、状態が未知のまま、1 つのコピーだけから、1 つの U で、
> 直交もせず同じでもない 2 つ以上の状態をまとめて写すことはできない、ということである。

> x = x² ⟺ x(1 − x) = 0 ⟺ x = 0 または x = 1.

状態は `Fin n → ℂ`（n 次元の複素ベクトル）、2 つの系は成分 `(i, j) ↦ ψ i * φ j` の
`Fin n × Fin n → ℂ` で表す（`kron ψ φ` ＝ ψ ⊗ φ）。内積は記事 §2 の ⟨a|b⟩ = Σ conj(aᵢ) bᵢ。

* `inner_eq_sq_of_clone`（§3）：U が内積を保ち、白紙 e が ⟨e|e⟩ = 1 で、U(φ ⊗ e) = φ ⊗ φ、
  U(ψ ⊗ e) = ψ ⊗ ψ なら、x = ⟨φ|ψ⟩ は x = x² をみたし、x = 0 か x = 1。
* `no_clone_zero_plus`（§1・§3）：|0⟩ と |+⟩ = (|0⟩ + |1⟩)/√2 の両方を複製する、内積を保つ U は無い。
* `no_linear_cloner`（§5 の線形性の見方）：n ≥ 2 なら、長さ 1 のどの ψ についても
  U(ψ ⊗ e) = ψ ⊗ ψ となる**線形**写像 U は無い（内積を保つことも e の長さも仮定しない）。

Mathlib v4.30.0 には複製不可能定理は見つからなかった（grep: "cloning"・"no_clon" は 0 件）。
-/

namespace MathGarden.QuantumNoCloningInnerProduct

open Matrix

/-- 2 つの系の積状態 ψ ⊗ φ（成分は ψ i * φ j）。 -/
def kron {n : ℕ} (ψ φ : Fin n → ℂ) : Fin n × Fin n → ℂ := fun ij => ψ ij.1 * φ ij.2

/-- 内積 ⟨a|b⟩ = Σ conj(aᵢ) bᵢ。 -/
noncomputable def inner {ι : Type*} [Fintype ι] (a b : ι → ℂ) : ℂ := star a ⬝ᵥ b

/-- テンソル積の内積は内積の積（記事 §2 の事実 2）。 -/
theorem inner_kron {n : ℕ} (a b c d : Fin n → ℂ) :
    inner (kron a b) (kron c d) = inner a c * inner b d := by
  simp only [inner, kron, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- 記事 §3：複製する、内積を保つ U があれば、x = ⟨φ|ψ⟩ について x = x²、したがって x = 0 か 1。 -/
theorem inner_eq_sq_of_clone {n : ℕ} (U : (Fin n × Fin n → ℂ) → (Fin n × Fin n → ℂ))
    (hU : ∀ a b, inner (U a) (U b) = inner a b) (e φ ψ : Fin n → ℂ) (he : inner e e = 1)
    (hφ : U (kron φ e) = kron φ φ) (hψ : U (kron ψ e) = kron ψ ψ) :
    inner φ ψ = inner φ ψ ^ 2 ∧ (inner φ ψ = 0 ∨ inner φ ψ = 1) := by
  have h : inner φ ψ = inner φ ψ ^ 2 := by
    have := hU (kron φ e) (kron ψ e)
    rw [hφ, hψ, inner_kron, inner_kron, he, mul_one] at this
    rw [sq, this]
  refine ⟨h, ?_⟩
  have : inner φ ψ * (1 - inner φ ψ) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination -h1)

/-- |0⟩。 -/
def ket0 : Fin 2 → ℂ := ![1, 0]

/-- |+⟩ = (|0⟩ + |1⟩)/√2。 -/
noncomputable def ketPlus : Fin 2 → ℂ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]

/-- ⟨0|+⟩ = 1/√2。 -/
theorem inner_ket0_ketPlus : inner ket0 ketPlus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp [inner, ket0, ketPlus, dotProduct, Fin.sum_univ_two]

/-- 記事 §1・§3：|0⟩ と |+⟩ の両方を複製する、内積を保つ U は無い（1/√2 ≠ 1/2 の食い違い）。 -/
theorem no_clone_zero_plus (U : (Fin 2 × Fin 2 → ℂ) → (Fin 2 × Fin 2 → ℂ))
    (hU : ∀ a b, inner (U a) (U b) = inner a b) (e : Fin 2 → ℂ) (he : inner e e = 1) :
    ¬ (U (kron ket0 e) = kron ket0 ket0 ∧ U (kron ketPlus e) = kron ketPlus ketPlus) := by
  rintro ⟨h0, hp⟩
  rcases (inner_eq_sq_of_clone U hU e ket0 ketPlus he h0 hp).2 with h | h <;>
    rw [inner_ket0_ketPlus] at h
  · have : (Real.sqrt 2)⁻¹ = (0 : ℝ) := by exact_mod_cast h
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact (inv_pos.mpr h2).ne' this
  · have : (Real.sqrt 2)⁻¹ = (1 : ℝ) := by exact_mod_cast h
    have h2 : Real.sqrt 2 = 1 := by rw [← inv_inv (Real.sqrt 2), this, inv_one]
    have h3 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [h2] at h3
    norm_num at h3

/-- 記事 §5（線形性の見方）：次元 n ≥ 2 では、長さ 1 のどの ψ についても U(ψ ⊗ e) = ψ ⊗ ψ となる
線形写像 U は無い。e₀、e₁、(e₀ + e₁)/√2 の 3 つで、成分 (0, 1) が 0 と 1/2 に食い違う。 -/
theorem no_linear_cloner {n : ℕ} (hn : 2 ≤ n)
    (U : (Fin n × Fin n → ℂ) →ₗ[ℂ] (Fin n × Fin n → ℂ)) (e : Fin n → ℂ) :
    ¬ ∀ ψ : Fin n → ℂ, inner ψ ψ = 1 → U (kron ψ e) = kron ψ ψ := by
  intro h
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set e0 : Fin n → ℂ := Pi.single i0 1
  set e1 : Fin n → ℂ := Pi.single i1 1
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs : s * s = 1 / 2 := by
    simp only [s]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hss : star s = s := by simp [s]
  have n0 : inner e0 e0 = 1 := by simp [inner, e0, dotProduct, Pi.single_apply]
  have n1 : inner e1 e1 = 1 := by simp [inner, e1, dotProduct, Pi.single_apply]
  have nps : inner (s • (e0 + e1)) (s • (e0 + e1)) = 1 := by
    have h10 : i1 ≠ i0 := h01.symm
    simp only [inner, dotProduct, e0, e1, Pi.star_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, star_mul', star_add, hss]
    rw [Finset.sum_eq_add i0 i1 h01]
    · simp [h01, h10, star_one]
      linear_combination 2 * hs
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp
  have hkl : kron (s • (e0 + e1)) e = s • (kron e0 e + kron e1 e) := by
    funext ij
    simp only [kron, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have key := h _ nps
  rw [hkl, map_smul, map_add, h e0 n0, h e1 n1] at key
  have := congrFun key (i0, i1)
  simp only [kron, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e0, e1, Pi.single_apply, h01,
    h01.symm, if_true, if_false] at this
  have : (0 : ℂ) = 1 / 2 := by simpa [← hs] using this
  norm_num at this

end MathGarden.QuantumNoCloningInnerProduct
