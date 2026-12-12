import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# 記事 `一筆書きができる図形はつながっていて奇数本の線が集まる点が0個か2個のものだけ_握手補題_2026-11-02` §4（L1）

記事の文（記事 §1 の表から写す）：

> 書けるための条件（十分）：線のある点が全部つながっていれば、奇数本の点が 0 個か 2 個で足りる

記事 §4 の論法（「いちばん長い道を取ると全部の線を使い切る」）を、奇数本の点が 0 個の場合
（閉じた一筆書き＝オイラー閉路）について、単純グラフ `SimpleGraph V`（V は有限）で書く。

* `exists_adj_not_mem_edges`：次数がすべて偶数のとき、歩道（同じ辺を二度通らない道）の辺のうち
  点 x を含むものが奇数本なら、x から出る辺で歩道が使っていないものがある。
* `longest_trail_closed`：次数がすべて偶数なら、いちばん長い歩道は始点と終点が同じ（閉じている）。
  開いていれば終点（ここでは始点の側で数える）に使っていない辺が残り、伸ばせてしまう。
* `exists_eulerian_circuit`（主定理）：連結で次数がすべて偶数なら、オイラー閉路（すべての辺を
  ちょうど 1 回ずつ通る閉じた歩道）がある。いちばん長い歩道が辺を取りこぼしていれば、
  連結性から取りこぼした辺に触れる点が歩道の上にあり、そこから回し直して伸ばせてしまう。

Mathlib v4.30.0 にあるのは必要条件の向き（`Walk.IsEulerian.even_degree_iff`、
`Walk.IsEulerian.card_odd_degree`）と、最長の歩道の存在
（`exists_isTrail_forall_isTrail_length_le_length`）まで。十分条件の宣言は見つからなかった。
-/

namespace MathGarden.EulerTrailOddDegreeHandshake

open SimpleGraph SimpleGraph.Walk Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- 次数がすべて偶数のとき、歩道の辺のうち x を含むものが奇数本なら、x から出る辺で
歩道が使っていないものがある。 -/
theorem exists_adj_not_mem_edges (heven : ∀ v, Even (G.degree v)) {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) (x : V) (hx : ¬ Even (p.edges.countP fun e => x ∈ e)) :
    ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges := by
  by_contra hcon
  push Not at hcon
  apply hx
  have hcount : (p.edges.countP fun e => x ∈ e) = G.degree x := by
    rw [← card_incidenceFinset_eq_degree, List.countP_eq_length_filter]
    have hnd : (p.edges.filter fun e => x ∈ e).Nodup := hp.edges_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext e
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_incidenceFinset]
    constructor
    · rintro ⟨he, hxe⟩
      exact ⟨p.edges_subset_edgeSet he, hxe⟩
    · rintro ⟨he, hxe⟩
      refine ⟨?_, hxe⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      exact hcon y he
  rw [hcount]
  exact heven x

/-- 次数がすべて偶数なら、いちばん長い歩道は閉じている。 -/
theorem longest_trail_closed (heven : ∀ v, Even (G.degree v)) {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail)
    (hmax : ∀ (u' v' : V) (q : G.Walk u' v'), q.IsTrail → q.length ≤ p.length) : u = v := by
  by_contra huv
  have hodd : ¬ Even (p.edges.countP fun e => u ∈ e) := by
    rw [hp.even_countP_edges_iff]
    intro h
    exact (h huv).1 rfl
  obtain ⟨y, hadj, hy⟩ := exists_adj_not_mem_edges heven hp u hodd
  have hq : (Walk.cons hadj.symm p).IsTrail := by
    rw [isTrail_cons]
    exact ⟨hp, by rwa [Sym2.eq_swap]⟩
  have := hmax _ _ _ hq
  simp at this; omega

/-- **オイラー閉路の十分条件**：有限の連結な単純グラフで、すべての点の次数が偶数なら、
すべての辺をちょうど 1 回ずつ通る閉じた歩道がある。 -/
theorem exists_eulerian_circuit (hconn : G.Connected) (heven : ∀ v, Even (G.degree v)) :
    ∃ (u : V) (p : G.Walk u u), p.IsEulerian := by
  haveI : Nonempty V := hconn.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := exists_isTrail_forall_isTrail_length_le_length G
  obtain rfl := longest_trail_closed heven hp hmax
  refine ⟨u, p, hp.isEulerian_of_forall_mem ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨e, heG, hep⟩ := hcon
  -- 歩道の上の点 x と、x から出る使っていない辺 s(x, y) を見つける
  have hfind : ∃ x y, x ∈ p.support ∧ G.Adj x y ∧ s(x, y) ∉ p.edges := by
    induction e using Sym2.ind with
    | h a b =>
      by_cases ha : a ∈ p.support
      · exact ⟨a, b, ha, heG, hep⟩
      · obtain ⟨q⟩ := hconn.preconnected u a
        obtain ⟨d, -, hd1, hd2⟩ :=
          q.exists_boundary_dart {x | x ∈ p.support} p.start_mem_support ha
        exact ⟨d.fst, d.snd, hd1, d.adj, fun hmem => hd2 (p.snd_mem_support_of_mem_edges hmem)⟩
  obtain ⟨x, y, hx, hxy, hxyp⟩ := hfind
  have hr : (p.rotate x hx).IsTrail := (isTrail_rotate hx).mpr hp
  have hyr : s(y, x) ∉ (p.rotate x hx).edges := by
    rw [(p.rotate_edges x hx).perm.mem_iff, Sym2.eq_swap]
    exact hxyp
  have hq : (Walk.cons hxy.symm (p.rotate x hx)).IsTrail := (isTrail_cons _ _).mpr ⟨hr, hyr⟩
  have := hmax _ _ _ hq
  simp at this; omega

end MathGarden.EulerTrailOddDegreeHandshake
