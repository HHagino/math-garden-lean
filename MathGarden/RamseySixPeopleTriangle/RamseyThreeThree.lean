import Mathlib.Data.Sym.Sym2

/-!
# 記事 `6人いれば互いに知り合いの3人か互いに他人の3人が必ずいる_…_2026-11-01` §1・§3（L1）

記事の文（記事から写す）：

> 5 人を円に並べて隣どうしだけ知り合いにすると、どの 3 人を選んでも、知り合いだけの 3 人にも
> 他人だけの 3 人にもならない。ここに 6 人目を足すと、必ずどちらかができる。

人を `Fin n`、2 人の関係（知り合い＝`true`／他人＝`false`）を `Sym2 (Fin n) → Bool` で表す
（`Sym2` は順序のない 2 人組なので、「知り合いは互いのもの」が型に入っている）。
「単色の三角形」は、相異なる 3 人 x, y, z で 3 本の辺の色がそろうこと。

証明は記事 §3 の「1 人から見る」論法：人 0 から見た 5 人の色のうち 3 人が同じ色 b。
その 3 人の中に色 b の組があればその組と 0 で、なければ 3 人自身で単色の三角形ができる。
5 人の側は、五角形の塗り方（差が ±1 の組だけ知り合い）について 125 通りの 3 人組をカーネルの `decide` で調べる。

Mathlib v4.30.0 には、ラムゼーの定理・ラムゼー数の宣言は見つからなかった
（grep: "Ramsey" は Hales–Jewett・Hindman のタグと Archive の Erdős–Szekeres のタグだけ）。
-/

namespace MathGarden.RamseySixPeopleTriangle

/-- 塗り方 `c` に、相異なる 3 点 x, y, z で 3 辺の色がそろう三角形がある。 -/
def HasMonoTriangle {n : ℕ} (c : Sym2 (Fin n) → Bool) : Prop :=
  ∃ x y z : Fin n, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ c s(x, y) = c s(y, z) ∧ c s(x, y) = c s(x, z)

/-- 0 から見て同じ色 b の 3 点 x, y, z があれば、単色の三角形がある。 -/
theorem mono_of_three {c : Sym2 (Fin 6) → Bool} {x y z : Fin 6}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h0x : (0 : Fin 6) ≠ x) (h0y : (0 : Fin 6) ≠ y)
    (h0z : (0 : Fin 6) ≠ z) {b : Bool} (hx : c s(0, x) = b) (hy : c s(0, y) = b)
    (hz : c s(0, z) = b) : HasMonoTriangle c := by
  by_cases e1 : c s(x, y) = b
  · exact ⟨0, x, y, h0x, hxy, h0y, by rw [hx, e1], by rw [hx, hy]⟩
  by_cases e2 : c s(y, z) = b
  · exact ⟨0, y, z, h0y, hyz, h0z, by rw [hy, e2], by rw [hy, hz]⟩
  by_cases e3 : c s(x, z) = b
  · exact ⟨0, x, z, h0x, hxz, h0z, by rw [hx, e3], by rw [hx, hz]⟩
  refine ⟨x, y, z, hxy, hyz, hxz, ?_, ?_⟩ <;>
    cases b <;> simp_all

/-- 記事 §3：6 人（K₆ の辺の 2 色塗り）なら、必ず単色の三角形がある。 -/
theorem six_has_mono_triangle (c : Sym2 (Fin 6) → Bool) : HasMonoTriangle c := by
  cases h1 : c s(0, 1) <;> cases h2 : c s(0, 2) <;> cases h3 : c s(0, 3) <;>
    cases h4 : c s(0, 4) <;> cases h5 : c s(0, 5) <;>
    first
    | exact mono_of_three (x := 1) (y := 2) (z := 3) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h1 h2 h3
    | exact mono_of_three (x := 1) (y := 2) (z := 4) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h1 h2 h4
    | exact mono_of_three (x := 1) (y := 2) (z := 5) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h1 h2 h5
    | exact mono_of_three (x := 1) (y := 3) (z := 4) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h1 h3 h4
    | exact mono_of_three (x := 1) (y := 3) (z := 5) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h1 h3 h5
    | exact mono_of_three (x := 1) (y := 4) (z := 5) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h1 h4 h5
    | exact mono_of_three (x := 2) (y := 3) (z := 4) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h2 h3 h4
    | exact mono_of_three (x := 2) (y := 3) (z := 5) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h2 h3 h5
    | exact mono_of_three (x := 2) (y := 4) (z := 5) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h2 h4 h5
    | exact mono_of_three (x := 3) (y := 4) (z := 5) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h3 h4 h5

/-- 記事 §1 の五角形の塗り方：5 人を円に並べ、隣どうし（差が ±1 mod 5）だけ知り合い（`true`）。 -/
def pentagon : Sym2 (Fin 5) → Bool :=
  Sym2.lift ⟨fun i j => decide (i - j = 1 ∨ j - i = 1), fun i j => by simp only [or_comm]⟩

/-- 記事 §1：5 人（K₅）では、五角形の塗り方に単色の三角形がない。 -/
theorem pentagon_no_mono_triangle : ¬ HasMonoTriangle pentagon := by
  rintro ⟨x, y, z, hxy, hyz, hxz, h1, h2⟩
  revert x y z
  decide

/-- R(3,3) = 6 の二つの半分をまとめた形：6 点ではどの 2 色塗りにも単色の三角形があり、
5 点では単色の三角形のない 2 色塗りがある。 -/
theorem ramsey_three_three :
    (∀ c : Sym2 (Fin 6) → Bool, HasMonoTriangle c) ∧
      ∃ c : Sym2 (Fin 5) → Bool, ¬ HasMonoTriangle c :=
  ⟨six_has_mono_triangle, pentagon, pentagon_no_mono_triangle⟩

end MathGarden.RamseySixPeopleTriangle
