import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.FieldTheory.Perfect

/-!
# 記事 `庭_検算結果_ABCの質_整数と多項式で微分がある世界とない世界_2026-12-13` と
# `用語の畑_数論幾何と関数体–数体の類似_…_2026-12-13` ⑤：メイソン–ストーザーズの定理（L0 と L1）

記事の文（用語の畑 ⑤ から写す）：

> k を体とする。a, b, c ∈ k[T] が互いに素で a + b = c を満たし、a′, b′, c′ が全部 0 ではないとする
> （標数 0 なら「全部が定数ではない」と同じ）。このとき max(deg a, deg b, deg c) ≤ deg rad(abc) − 1。

検算結果の文（写す）：

> 多項式の世界では、Q ≥ 1 になるのは微分が消える組だけで、それ以外は例外なく Q < 1
> （メイソン–ストーザーズの定理どおり）。…これはフロベニウス（p 乗）で作った組で、
> 「微分がない方向」だけで ABC が破れる。

## L0：Mathlib の宣言

`Polynomial.abc`（`Mathlib/NumberTheory/FLT/MasonStothers.lean`、J. Baek と S. Lee）：

* 体 `k`（標数は任意）、`a b c : k[X]` は 0 でなく、`IsCoprime a b`、`a + b + c = 0`。
* 結論は「または」：3 つの次数がどれも `natDegree (radical (a * b * c)) - 1` 以下、
  **または** `derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0`。
  記事の仮定「a′, b′, c′ が全部 0 ではない」を、仮定に置かずに結論の「または」の側に回した形。
  仮定に標数の条件は無い。標数 p では「微分が全部 0」の側に p 乗の組（`T⁵ + 1 = (T + 1)⁵` など）が落ちる。
* `radical` は `UniqueFactorizationMonoid` の根基（相異なる素因子の積）で、その次数は
  **k の上の**相異なる既約因子の次数の和。記事の「代数閉包での相異なる根の数」と一致するのは
  既約因子がみな分離的なとき（完全体、たとえば標数 0 や有限体）。

## L1：ここで足したもの

* `derivative_eq_zero_iff_pow`：完全体 `k`（標数 p の素数）で、`derivative f = 0` ⇔ `f` はある `g` の p 乗。
  Mathlib の `expand_contract`（微分が 0 なら `f ∈ k[X^p]`）と、フロベニウスが全射であることから出す。
* `mason_stothers_perfect`：記事の形 `a + b = c` に直し、完全体で「微分が全部 0」を
  「a, b, c がみな p 乗」に言い換えた版。検算結果の「例外は p 乗の組だけ」に当たる。
* `mason_stothers_charZero`：標数 0 では「微分が全部 0」は「みな定数」。

Mathlib に元からあるもの：`Polynomial.abc`、`Polynomial.flt`（多項式のフェルマー）。
-/

namespace MathGarden.AbcQualityDerivativeWorlds

open Polynomial UniqueFactorizationMonoid

/- Mathlib の宣言の名前と型を確かめる（L0）。 -/
example {k : Type*} [Field k] [DecidableEq k] {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : IsCoprime a b) (hsum : a + b + c = 0) :
    (a.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      b.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      c.natDegree + 1 ≤ (radical (a * b * c)).natDegree) ∨
      derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0 :=
  Polynomial.abc ha hb hc hab hsum

/- 微分が 0 なら `k[X^p]` に入る（Mathlib の `expand_contract`）。 -/
example {k : Type*} [Field k] (p : ℕ) [CharP k p] {f : k[X]} (hf : derivative f = 0)
    (hp : p ≠ 0) : expand k p (contract p f) = f :=
  expand_contract p hf hp

/-- 記事の形（`a + b = c`）。Mathlib の `a + b + c = 0` に `-c` を入れて出す。 -/
theorem mason_stothers {k : Type*} [Field k] [DecidableEq k] {a b c : k[X]} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b) (hsum : a + b = c) :
    (a.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      b.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      c.natDegree + 1 ≤ (radical (a * b * c)).natDegree) ∨
      derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0 := by
  have hc' : -c ≠ 0 := neg_ne_zero.mpr hc
  have hs : a + b + -c = 0 := by rw [hsum, add_neg_cancel]
  have hrad : radical (a * b * -c) = radical (a * b * c) := by
    apply radical_eq_of_associated
    rw [mul_neg]
    exact Associated.neg_left (Associated.refl _)
  have := Polynomial.abc ha hb hc' hab hs
  rw [hrad, natDegree_neg, derivative_neg, neg_eq_zero] at this
  exact this

/-- 完全体（標数 p）で、微分が 0 ⇔ p 乗。 -/
theorem derivative_eq_zero_iff_pow {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (f : k[X]) : derivative f = 0 ↔ ∃ g : k[X], f = g ^ p := by
  constructor
  · intro hf
    refine ⟨map (frobeniusEquiv k p).symm.toRingHom (contract p f), ?_⟩
    rw [← map_frobenius_expand, map_expand, Polynomial.map_map]
    have : (frobenius k p).comp (frobeniusEquiv k p).symm.toRingHom = RingHom.id k := by
      ext x
      simp
    rw [this, Polynomial.map_id, expand_contract p hf (Fact.out : p.Prime).ne_zero]
  · rintro ⟨g, rfl⟩
    rw [derivative_pow, CharP.cast_eq_zero, map_zero, zero_mul, zero_mul]

/-- 記事の形で、完全体（標数 p、たとえば有限体）の場合：次数の不等式が成り立つか、
さもなければ a, b, c がみな p 乗である（検算結果の「例外は p 乗の組だけ」）。 -/
theorem mason_stothers_perfect {k : Type*} [Field k] [DecidableEq k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b = c) :
    (a.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      b.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      c.natDegree + 1 ≤ (radical (a * b * c)).natDegree) ∨
      (∃ a₀ : k[X], a = a₀ ^ p) ∧ (∃ b₀ : k[X], b = b₀ ^ p) ∧ (∃ c₀ : k[X], c = c₀ ^ p) := by
  rcases mason_stothers ha hb hc hab hsum with h | ⟨da, db, dc⟩
  · exact Or.inl h
  · exact Or.inr ⟨(derivative_eq_zero_iff_pow p a).mp da, (derivative_eq_zero_iff_pow p b).mp db,
      (derivative_eq_zero_iff_pow p c).mp dc⟩

/-- 記事の形で、標数 0 の場合：次数の不等式が成り立つか、さもなければ a, b, c はみな定数。 -/
theorem mason_stothers_charZero {k : Type*} [Field k] [DecidableEq k] [CharZero k]
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (hsum : a + b = c) :
    (a.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      b.natDegree + 1 ≤ (radical (a * b * c)).natDegree ∧
      c.natDegree + 1 ≤ (radical (a * b * c)).natDegree) ∨
      a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  rcases mason_stothers ha hb hc hab hsum with h | ⟨da, db, dc⟩
  · exact Or.inl h
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [eq_C_of_derivative_eq_zero da, natDegree_C]
    · rw [eq_C_of_derivative_eq_zero db, natDegree_C]
    · rw [eq_C_of_derivative_eq_zero dc, natDegree_C]

/-- 用語の畑 ⑤ の例 M1（ℚ[T]）：(T³ + 3T)² + (3T² + 8) = (T² + 2)³（展開の確認だけ）。 -/
theorem example_M1 :
    ((X ^ 3 + 3 * X) ^ 2 + (3 * X ^ 2 + 8) : ℚ[X]) = (X ^ 2 + 2) ^ 3 := by
  ring

end MathGarden.AbcQualityDerivativeWorlds
