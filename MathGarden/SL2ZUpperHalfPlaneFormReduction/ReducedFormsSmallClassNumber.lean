import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# 判別式 −23 と −163 の簡約された原始的 2 次形式を数える（L1）

記事（墓場）：

* `SL2(Z)が上半平面に働く_2次形式の簡約とガウスの格子簡約は同じ手順_…_2026-11-27` §7
  > 簡約形 |b| ≤ a ≤ c では |D| = 4ac − b² ≥ 4a² − a² = 3a² なので a ≤ √(|D|/3)。
  > a が有限通り、b は −a から a まで、c は D から決まるから、判別式を決めると簡約形は有限個
  （表：h(−23) = 3、h(−163) = 1）
* `判別式−23の3つの形が表す個数の和は2Σχ(d)で…_2026-11-21` §2
  > 判別式 −23 の簡約形（|b| ≤ a ≤ c、境目では b ≥ 0）を総当たりで探すと、
  > (a,b,c) = (1,1,6), (2,1,3), (2,−1,3) の 3 つだけが出る。

形 ax² + bxy + cy² を整数の組 (a, b, c) で表し、**簡約された原始的な形**を
`IsReducedPrimitive D a b c`：b² − 4ac = D、|b| ≤ a ≤ c、|b| = a または a = c なら b ≥ 0、
gcd(a, b, c) = 1、と定める。

* `reduced_neg23_iff`・`ncard_reduced_neg23`：D = −23 の簡約された原始的な形は (1,1,6)・(2,1,3)・(2,−1,3)
  の 3 つで、ちょうど 3 個。
* `reduced_neg163_iff`・`ncard_reduced_neg163`：D = −163 では (1,1,41) の 1 つだけ。

証明は記事の筋どおり：まず 3a² ≤ |D| と |b| ≤ a、4ac = b² + |D| で (a, b) を有限の範囲に閉じ込め、
`interval_cases` で (a, b) を総当たりし、残る c は一次の式なので `omega` で決める。

確かめたのは「簡約形を数えた個数」まで。簡約形が類にちょうど 1 つずつあること（記事 §4・§5）、
つまりこの個数が類数 h(D) に等しいことは確かめていない。Mathlib v4.30.0 には 2 元 2 次形式の簡約・
類数の宣言は見つからなかった（数体の `NumberField.classNumber` はあるが、−23・−163 の値は無い）。
-/

namespace MathGarden.SL2ZUpperHalfPlaneFormReduction

/-- (a, b, c) が判別式 D の簡約された原始的な 2 次形式 ax² + bxy + cy² である。 -/
def IsReducedPrimitive (D a b c : ℤ) : Prop :=
  b ^ 2 - 4 * a * c = D ∧ |b| ≤ a ∧ a ≤ c ∧ (|b| = a ∨ a = c → 0 ≤ b) ∧
    Int.gcd (Int.gcd a b) c = 1

/-- 簡約形なら 3a² ≤ −D（記事 §7 の不等式）。 -/
theorem three_mul_sq_le {D a b c : ℤ} (h : IsReducedPrimitive D a b c) : 3 * a ^ 2 ≤ -D := by
  obtain ⟨hD, hb, hac, -, -⟩ := h
  obtain ⟨h1, h2⟩ := abs_le.mp hb
  have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
  nlinarith

/-- **判別式 −23**：簡約された原始的な形は (1,1,6)・(2,1,3)・(2,−1,3) の 3 つだけ。 -/
theorem reduced_neg23_iff (a b c : ℤ) :
    IsReducedPrimitive (-23) a b c ↔
      (a, b, c) = (1, 1, 6) ∨ (a, b, c) = (2, 1, 3) ∨ (a, b, c) = (2, -1, 3) := by
  constructor
  · intro h
    have h3 := three_mul_sq_le h
    obtain ⟨hD, hb, hac, hbd, -⟩ := h
    have hb' := abs_le.mp (le_trans (le_refl |b|) hb)
    have ha0 : 0 ≤ a := le_trans (abs_nonneg b) hb
    have ha : a ≤ 2 := by nlinarith
    have hb1 : -2 ≤ b := by linarith [hb'.1]
    have hb2 : b ≤ 2 := by linarith [hb'.2]
    interval_cases a <;> interval_cases b <;> simp_all <;> omega
  · rintro (h | h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **判別式 −23**：簡約された原始的な形はちょうど 3 個。 -/
theorem ncard_reduced_neg23 :
    {f : ℤ × ℤ × ℤ | IsReducedPrimitive (-23) f.1 f.2.1 f.2.2}.ncard = 3 := by
  have : {f : ℤ × ℤ × ℤ | IsReducedPrimitive (-23) f.1 f.2.1 f.2.2} =
      {(1, 1, 6), (2, 1, 3), (2, -1, 3)} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_setOf_eq, reduced_neg23_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [this, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- **判別式 −163**：簡約された原始的な形は (1,1,41) の 1 つだけ。 -/
theorem reduced_neg163_iff (a b c : ℤ) :
    IsReducedPrimitive (-163) a b c ↔ (a, b, c) = (1, 1, 41) := by
  constructor
  · intro h
    have h3 := three_mul_sq_le h
    obtain ⟨hD, hb, hac, hbd, -⟩ := h
    have hb' := abs_le.mp (le_trans (le_refl |b|) hb)
    have ha0 : 0 ≤ a := le_trans (abs_nonneg b) hb
    have ha : a ≤ 7 := by nlinarith
    have hb1 : -7 ≤ b := by linarith [hb'.1]
    have hb2 : b ≤ 7 := by linarith [hb'.2]
    interval_cases a <;> interval_cases b <;> simp_all <;> omega
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **判別式 −163**：簡約された原始的な形はちょうど 1 個。 -/
theorem ncard_reduced_neg163 :
    {f : ℤ × ℤ × ℤ | IsReducedPrimitive (-163) f.1 f.2.1 f.2.2}.ncard = 1 := by
  have : {f : ℤ × ℤ × ℤ | IsReducedPrimitive (-163) f.1 f.2.1 f.2.2} = {(1, 1, 41)} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_setOf_eq, reduced_neg163_iff, Set.mem_singleton_iff]
  rw [this, Set.ncard_singleton]

end MathGarden.SL2ZUpperHalfPlaneFormReduction
