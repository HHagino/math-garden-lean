import MathGarden.EulerTrailOddDegreeHandshake.EulerCircuitEvenDegree
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# 記事 `一筆書きができる図形はつながっていて奇数本の線が集まる点が0個か2個のものだけ_握手補題_2026-11-02` §4.2（L1）

記事の文（記事 §4.2 から写す）：

> 奇点を a, b とする。a と b を結ぶ線を 1 本、新しく足す。a と b の次数が 1 ずつ増えて偶数になるので、
> 全部の点が偶点で、つながりも変わらない。4.1 から、新しい線を使う閉じた一筆書きができる。
> 新しい線は 1 回だけ通るので、その線を取り除いて、新しい線の直後の点から書き始めると、
> a と b の一方から出て他方に着く一筆書きになる。

単純グラフでは a と b が既に線で結ばれていることがあるので、線を 1 本足す代わりに、
**新しい点 `none` を 1 つ足して a・b の両方と結ぶ**（`Option V` の上のグラフ `addApex G a b`）。
新しい点の次数は 2、a・b の次数は 1 ずつ増えるので、全部の点が偶点になる。

* `degree_addApex_some`・`degree_addApex_none`：足したグラフの次数。
* `connected_addApex`：G が連結なら、足したグラフも連結。
* `exists_eulerian_trail`（主定理）：有限の連結な単純グラフで、奇数次の点がちょうど u と v（u ≠ v）
  なら、u から v へのオイラー路（すべての辺をちょうど 1 回ずつ通る歩道）がある。
  足したグラフのオイラー閉路（`exists_eulerian_circuit`、同じフォルダ）を新しい点から始まるように
  回し、最初と最後の辺（新しい点に触れる 2 本）を外して G に戻す。

Mathlib v4.30.0 には十分条件の向きの宣言は見つからなかった（`IsEulerian` の定理は
`isTrail`・`mem_edges_iff`・`edgeSet_eq`・`even_degree_iff`・`card_odd_degree` などの必要条件の側だけ）。
-/

namespace MathGarden.EulerTrailOddDegreeHandshake

open SimpleGraph SimpleGraph.Walk Finset

variable {V : Type*}

/-- G に新しい点 `none` を足し、u・v の両方と結んだグラフ（`Option V` の上）。 -/
def addApex (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some x, some y => G.Adj x y
    | none, some y => y = u ∨ y = v
    | some x, none => x = u ∨ x = v
    | none, none => False
  symm a b h := by
    cases a <;> cases b <;> simp_all [G.adj_comm]
  loopless := ⟨fun a h => by cases a <;> simp_all⟩

section

variable (G : SimpleGraph V) (u v : V)

@[simp] theorem addApex_some_some (x y : V) : (addApex G u v).Adj (some x) (some y) ↔ G.Adj x y :=
  Iff.rfl

@[simp] theorem addApex_none_some (y : V) : (addApex G u v).Adj none (some y) ↔ (y = u ∨ y = v) :=
  Iff.rfl

@[simp] theorem addApex_some_none (x : V) : (addApex G u v).Adj (some x) none ↔ (x = u ∨ x = v) :=
  Iff.rfl

@[simp] theorem addApex_none_none : ¬ (addApex G u v).Adj none none := id

/-- G の点を `some` で足したグラフに送る準同型。 -/
def someHom : G →g addApex G u v where
  toFun := some
  map_rel' h := h

end

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}

/-- 足したグラフで、もとの点 x の次数は、G での次数に（x が u か v なら）1 を足したもの。 -/
theorem degree_addApex_some [DecidableRel (addApex G u v).Adj] (x : V) :
    (addApex G u v).degree (some x) = G.degree x + if x = u ∨ x = v then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    neighborFinset_eq_filter, card_filter, card_filter, Fintype.sum_option]
  simp only [addApex_some_none, addApex_some_some]
  ring

omit [DecidableRel G.Adj] in
/-- 足したグラフで、新しい点の次数は 2。 -/
theorem degree_addApex_none [DecidableRel (addApex G u v).Adj] (huv : u ≠ v) :
    (addApex G u v).degree none = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter, Fintype.sum_option]
  simp only [addApex_none_none, addApex_none_some, if_false, zero_add]
  rw [← card_filter]
  have : (univ.filter fun y : V => y = u ∨ y = v) = {u, v} := by
    ext y; simp
  rw [this, card_pair huv]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- G が連結なら、足したグラフも連結。 -/
theorem connected_addApex (hconn : G.Connected) : (addApex G u v).Connected := by
  have hu : ∀ z, (addApex G u v).Reachable (some u) z := by
    intro z
    cases z with
    | none => exact (Adj.reachable (by simp : (addApex G u v).Adj (some u) none))
    | some y => exact (hconn.preconnected u y).map (someHom G u v)
  haveI : Nonempty (Option V) := ⟨none⟩
  exact ⟨fun a b => (hu a).symm.trans (hu b)⟩

/-- 新しい点を通らない歩道を、G の歩道に戻す（点 `x` は `x.getD u` に戻す）。 -/
def pull (u : V) : ∀ {x y : Option V} (p : (addApex G u v).Walk x y),
    (∀ z ∈ p.support, z ≠ none) → G.Walk (x.getD u) (y.getD u)
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := w) h p, hs =>
    .cons (by
      have hx : x ≠ none := hs x (by simp)
      have hw : w ≠ none := hs w (by simp)
      cases x with
      | none => exact absurd rfl hx
      | some x =>
        cases w with
        | none => exact absurd rfl hw
        | some w => exact h)
      (pull u p fun z hz => hs z (by simp [hz]))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- 戻した歩道の辺を `some` で送ると、もとの歩道の辺になる。 -/
theorem edges_pull (u : V) : ∀ {x y : Option V} (p : (addApex G u v).Walk x y)
    (hs : ∀ z ∈ p.support, z ≠ none),
    (pull u p hs).edges.map (Sym2.map some) = p.edges
  | _, _, .nil, _ => rfl
  | x, _, .cons (v := w) h p, hs => by
    have hx : x ≠ none := hs x (by simp)
    have hw : w ≠ none := hs w (by simp)
    simp only [pull, edges_cons, List.map_cons, edges_pull u p]
    congr 1
    cases x with
    | none => exact absurd rfl hx
    | some x =>
      cases w with
      | none => exact absurd rfl hw
      | some w => rfl

/-- オイラー路の向きを逆にしてもオイラー路。 -/
theorem isEulerian_reverse {W : Type*} [DecidableEq W] {H : SimpleGraph W} {a b : W} {p : H.Walk a b}
    (hp : p.IsEulerian) : p.reverse.IsEulerian := by
  intro e he
  rw [edges_reverse, List.count_reverse]
  exact hp e he

/-- **オイラー路の十分条件**：有限の連結な単純グラフで、奇数次の点がちょうど u と v（u ≠ v）なら、
u から v へ、すべての辺をちょうど 1 回ずつ通る歩道がある。 -/
theorem exists_eulerian_trail (hconn : G.Connected) (huv : u ≠ v)
    (hodd : ∀ x, ¬ Even (G.degree x) ↔ (x = u ∨ x = v)) :
    ∃ p : G.Walk u v, p.IsEulerian := by
  classical
  set H := addApex G u v with hH
  -- 1. 足したグラフは連結で、次数はすべて偶数
  have heven : ∀ z, Even (H.degree z) := by
    intro z
    cases z with
    | none => rw [degree_addApex_none huv]; exact even_two
    | some x =>
      rw [degree_addApex_some]
      by_cases hx : x = u ∨ x = v
      · rw [if_pos hx, Nat.even_add_one]; exact (hodd x).mpr hx
      · rw [if_neg hx, add_zero]; exact not_not.mp (fun h => hx ((hodd x).mp h))
  obtain ⟨w0, p, hp⟩ := exists_eulerian_circuit (connected_addApex (u := u) (v := v) hconn) heven
  -- 2. 新しい点から始まるように回す
  have hmem : none ∈ p.support := by
    have : s(none, some u) ∈ p.edges := hp.mem_edges_iff.mpr (by simp)
    exact p.fst_mem_support_of_mem_edges this
  have hqE : (p.rotate none hmem).IsEulerian := by
    intro e he
    rw [(p.rotate_edges none hmem).perm.count_eq]
    exact hp e he
  -- 3. 回した閉路 = (none → w) ++ r、r の逆向き = (none → w2) ++ t
  generalize p.rotate none hmem = q at hqE
  have hu_in : s(none, some u) ∈ H.edgeSet := by simp [H]
  rcases q with _ | ⟨h1, r⟩
  · exact absurd (hqE.mem_edges_iff.mpr hu_in) (by simp)
  rename_i w
  have hrr := r.reverse_reverse
  generalize r.reverse = r' at hrr
  rcases r' with _ | ⟨h2, t⟩
  · exact absurd h1 (by simp)
  rename_i w2
  subst hrr
  have hedges : (Walk.cons h1 (Walk.cons h2 t).reverse).edges =
      s(none, w) :: (t.edges.reverse ++ [s(w2, none)]) := by
    simp
  have hnd := hqE.isTrail.edges_nodup
  rw [hedges] at hnd
  have hcnt : ∀ e, List.count e (s(none, w) :: (t.edges.reverse ++ [s(w2, none)])) ≤ 1 :=
    fun e => List.nodup_iff_count_le_one.mp hnd e
  -- w と w2 はもとの点で、片方が u、もう片方が v
  obtain ⟨a, rfl, ha⟩ : ∃ a, w = some a ∧ (a = u ∨ a = v) := by
    cases w with
    | none => exact absurd h1 (by simp)
    | some a => exact ⟨a, rfl, h1⟩
  obtain ⟨b, rfl, hb⟩ : ∃ b, w2 = some b ∧ (b = u ∨ b = v) := by
    cases w2 with
    | none => exact absurd h2 (by simp)
    | some b => exact ⟨b, rfl, h2⟩
  have hab : a ≠ b := by
    rintro rfl
    simp [Sym2.eq_swap] at hnd
  -- 新しい点に触れる辺は s(none, a) と s(none, b) だけで、t はそれを含まない
  have hnone_edge : ∀ e ∈ t.edges, none ∉ e := by
    intro e het hne
    have heH : e ∈ H.edgeSet := t.edges_subset_edgeSet het
    induction e using Sym2.ind with
    | h x y =>
      have key : ∀ z, s(none, z) ∈ H.edgeSet → s(none, z) ∈ t.edges → False := by
        intro z hz hzt
        cases z with
        | none => simp at hz
        | some z =>
          have hz' : z = u ∨ z = v := hz
          have : z = a ∨ z = b := by
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
          rcases this with rfl | rfl
          · have := hcnt s(none, some z)
            rw [List.count_cons, List.count_append, List.count_reverse] at this
            have h0 : 0 < List.count s(none, some z) t.edges := List.count_pos_iff.mpr hzt
            simp at this; omega
          · have := hcnt s(none, some z)
            rw [List.count_cons, List.count_append, List.count_reverse] at this
            have h0 : 0 < List.count s(none, some z) t.edges := List.count_pos_iff.mpr hzt
            simp [Sym2.eq_swap] at this; omega
      rcases Sym2.mem_iff.mp hne with rfl | rfl
      · exact key y heH het
      · rw [Sym2.eq_swap] at heH het; exact key x heH het
  have hsupp : ∀ z ∈ t.support, z ≠ none := by
    rintro z hz rfl
    rcases mem_support_iff_exists_mem_edges.mp hz with h | ⟨e, he, hne⟩
    · exact absurd h (by simp)
    · exact hnone_edge e he hne
  -- 4. t を G に戻すとオイラー路
  set s := pull u t hsupp
  have hsE : s.IsEulerian := by
    intro e he
    rw [← List.count_map_of_injective _ _ (Sym2.map.injective (Option.some_injective V)),
      edges_pull]
    have hcount := hqE (e.map some) (by
      induction e using Sym2.ind with
      | h x y => simpa using he)
    rw [hedges, List.count_cons, List.count_append, List.count_reverse] at hcount
    have h1' : (s(none, some a) == Sym2.map some e) = false := by
      induction e using Sym2.ind with
      | h x y => simp
    have h2' : List.count (Sym2.map some e) [s(some b, none)] = 0 := by
      induction e using Sym2.ind with
      | h x y => simp
    simpa [h1', h2'] using hcount
  rcases hb with rfl | rfl
  · rcases ha with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨s, hsE⟩
  · rcases ha with rfl | rfl
    · exact ⟨s.reverse, isEulerian_reverse hsE⟩
    · exact absurd rfl hab

end MathGarden.EulerTrailOddDegreeHandshake
