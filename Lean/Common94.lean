import Reduction94

/-! The singleton-transversal branch of Problem 94, Section 4. -/

namespace P94
open Finset

private def Triple (G S : Family) : Prop :=
  ∀ C ∈ S, C.card = 3 ∧ Hits G C ∧
    ∀ D : Edge, D ⊆ C → D.card < 3 → ∃ E ∈ G, Disjoint D E

private theorem reduceCommon {F : Family} {a : ℕ} (ha : ∀ E ∈ F, a ∈ E) :
    ∃ S, Triple (project F {a}) S ∧ N F = N (project F {a}) + S.card := by
  let U := (good F).filter (fun C ↦ a ∈ C)
  refine ⟨U.image (fun C ↦ C.erase a), ?_, ?_⟩
  · intro C hc
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hc
    obtain ⟨hg, had⟩ := mem_filter.mp hd
    obtain ⟨⟨_, h4⟩, hcov, hmin⟩ := mem_good.mp hg
    rw [project_singleton]
    refine ⟨by rw [card_erase_of_mem had, h4], ?_, ?_⟩
    · intro H hh
      obtain ⟨E, he, rfl⟩ := mem_image.mp hh
      have hi := hcov E he
      have hpos : 0 < ((D ∩ E).erase a).card := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨had, ha E he⟩)]
        omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      obtain ⟨hne, hde⟩ := mem_erase.mp hx
      obtain ⟨hxd, hxe⟩ := mem_inter.mp hde
      exact ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hne,hxe⟩, mem_erase.mpr ⟨hne,hxd⟩⟩⟩
    · intro P hp hc
      have hs : insert a P ⊂ D := by
        refine ⟨insert_subset had (hp.trans (erase_subset _ _)), ?_⟩
        intro h
        have h1 := card_le_card h
        have h2 := card_insert_le a P
        omega
      obtain ⟨E, he, hlt⟩ := hmin _ hs
      refine ⟨E.erase a, mem_image_of_mem _ he, disjoint_left.mpr ?_⟩
      intro x hx hxe
      obtain ⟨hne, hxe⟩ := mem_erase.mp hxe
      exact hne (card_le_one.mp (by omega : (insert a P ∩ E).card ≤ 1) x
        (mem_inter.mpr ⟨mem_insert_of_mem hx, hxe⟩) a
        (mem_inter.mpr ⟨mem_insert_self _ _, ha E he⟩))
  · have hj : Set.InjOn (fun C : Edge ↦ C.erase a) (U : Set Edge) := by
      intro C hc D hd h
      exact erase_injOn' a (mem_filter.mp hc).2 (mem_filter.mp hd).2 h
    have heq : good (project F {a}) = (good F).filter (fun C ↦ a ∉ C) := by
      rw [project_singleton, ← avoiding_singleton]
      simp [avoiding, disjoint_singleton_right]
    rw [card_image_of_injOn hj, N, N, heq, Nat.add_comm]
    exact (card_filter_add_card_filter_not (s := good F) (fun C ↦ a ∈ C)).symm

private def containing (S : Family) (x : ℕ) := S.filter (fun C ↦ x ∈ C)

private theorem incidences (S : Family) (X : Edge) (w : Edge → ℕ) :
    (∑ x ∈ X, ∑ C ∈ containing S x, w C) = ∑ C ∈ S, (X ∩ C).card * w C := by
  simp only [containing, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, Nat.nsmul_eq_mul]

private theorem pairCap {G S : Family} (ht : Triple G S) {x y : ℕ} (hne : y ≠ x)
    {m : ℕ} (hu : ∀ E ∈ G, E.card = m) :
    (containing (containing S x) y).card ≤ m := by
  let T := containing (containing S x) y
  by_cases h : T.Nonempty
  · obtain ⟨C, hc⟩ := h
    obtain ⟨hc', hy⟩ := mem_filter.mp hc
    obtain ⟨hc'', hx⟩ := mem_filter.mp hc'
    obtain ⟨E, he, hd⟩ := (ht C hc'').2.2 {y,x}
      (insert_subset hy (singleton_subset_iff.mpr hx)) (by rw [card_pair hne]; decide)
    rw [← hu E he, ← Nat.choose_one_right E.card, ← card_powersetCard]
    refine card_le_card_of_injOn (fun C : Edge ↦ (C.erase x).erase y) ?_ ?_
    · intro D hD
      obtain ⟨h1, hyD⟩ := mem_filter.mp hD
      obtain ⟨h2, hxD⟩ := mem_filter.mp h1
      have hc1 : ((D.erase x).erase y).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hyD⟩), card_erase_of_mem hxD, (ht D h2).1]
      obtain ⟨z, hz⟩ := (ht D h2).2.1 E he
      obtain ⟨hze, hzd⟩ := mem_inter.mp hz
      have hn : z ∉ ({y,x} : Edge) := disjoint_right.mp hd hze
      simp only [mem_insert, mem_singleton, not_or] at hn
      have hz' : z ∈ (D.erase x).erase y :=
        mem_erase.mpr ⟨hn.1, mem_erase.mpr ⟨hn.2, hzd⟩⟩
      refine mem_powersetCard.mpr ⟨?_, hc1⟩
      intro t ht'
      exact (card_le_one.mp hc1.le z hz' t ht') ▸ hze
    · intro D hD A hA hab
      obtain ⟨h1, hyD⟩ := mem_filter.mp hD
      obtain ⟨h2, hyA⟩ := mem_filter.mp hA
      exact erase_injOn' x (mem_filter.mp h1).2 (mem_filter.mp h2).2
        (erase_injOn' y (mem_erase.mpr ⟨hne,hyD⟩) (mem_erase.mpr ⟨hne,hyA⟩) hab)
  · change T.card ≤ m
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

/-- The doubled weight is one when the first point has an alternative. -/
private def wt (X C : Edge) : ℕ := if 2 ≤ (X ∩ C).card then 1 else 2

private theorem secondLevel {G S : Family} (ht : Triple G S) {m : ℕ}
    (hu : ∀ E ∈ G, E.card = m) {X Y : Edge} {x : ℕ} (hx : x ∈ X)
    (hy : Y ∈ G) (hxy : x ∉ Y) :
    (∑ C ∈ containing S x, wt X C) + (Y ∩ X).card * m ≤ m * (2*m) := by
  have hb (y : ℕ) (hy' : y ∈ Y) :
      (∑ C ∈ containing (containing S x) y, wt X C) +
        (if y ∈ X then m else 0) ≤ 2*m := by
    have hn : y ≠ x := fun e ↦ hxy (e ▸ hy')
    have hcap := pairCap (x := x) ht hn hu
    by_cases hyx : y ∈ X
    · have h1 := sum_le_card_nsmul (containing (containing S x) y) (wt X) 1
        (by
          intro C hc
          obtain ⟨hc, hyc⟩ := mem_filter.mp hc
          have h2 : 2 ≤ (X ∩ C).card :=
            one_lt_card.mpr ⟨y, mem_inter.mpr ⟨hyx,hyc⟩, x,
              mem_inter.mpr ⟨hx,(mem_filter.mp hc).2⟩, hn⟩
          rw [wt, if_pos h2])
      rw [Nat.nsmul_eq_mul, Nat.mul_one] at h1
      rw [if_pos hyx]
      exact le_trans (Nat.add_le_add_right h1 m) (by omega)
    · have h2 := sum_le_card_nsmul (containing (containing S x) y) (wt X) 2
        (by intro C _; unfold wt; split <;> decide)
      rw [Nat.nsmul_eq_mul] at h2
      rw [if_neg hyx]
      exact le_trans (Nat.add_le_add_right h2 0) (by omega)
  have h := sum_le_sum hb
  rw [sum_add_distrib, incidences, ← sum_filter, filter_mem_eq_inter, sum_const,
    Nat.nsmul_eq_mul, sum_const, Nat.nsmul_eq_mul, hu Y hy] at h
  refine le_trans (Nat.add_le_add_right (sum_le_sum ?_) _) h
  intro C hc
  have hpos := card_pos.mpr ((ht C (mem_filter.mp hc).1).2.1 Y hy)
  exact Nat.le_mul_of_pos_left _ hpos

private theorem firstLevel {G S : Family} (ht : Triple G S) {m : ℕ}
    (hu : ∀ E ∈ G, E.card = m) {X Y : Edge} {x : ℕ} (hx : x ∈ X)
    (hy : Y ∈ G) :
    (∑ C ∈ containing S x, wt X C) +
      (if x ∉ Y then (Y ∩ X).card * m else 0) ≤ m * (2*m) := by
  by_cases hxy : x ∈ Y
  · rw [if_neg (not_not.mpr hxy), Nat.add_zero]
    by_cases h : (containing S x).Nonempty
    · obtain ⟨C,hc⟩ := h
      obtain ⟨hc,hxc⟩ := mem_filter.mp hc
      obtain ⟨Z,hz,hd⟩ := (ht C hc).2.2 {x}
        (singleton_subset_iff.mpr hxc) (by simp)
      exact (Nat.le_add_right _ _).trans
        (secondLevel ht hu hx hz (disjoint_singleton_left.mp hd))
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact Nat.zero_le _
  · rw [if_pos hxy]
    exact secondLevel ht hu hx hy hxy

private theorem tripleCount {G S : Family} (ht : Triple G S) {m : ℕ}
    (hu : ∀ E ∈ G, E.card = m) {X Y : Edge} (hx : X ∈ G) (hy : Y ∈ G) :
    2 * S.card + (X \ Y).card * (X ∩ Y).card * m ≤ 2 * m^3 := by
  have hl : S.card * 2 ≤ ∑ C ∈ S, (X ∩ C).card * wt X C := by
    have h (C : Edge) (hc : C ∈ S) : 2 ≤ (X ∩ C).card * wt X C := by
      have hp := card_pos.mpr ((ht C hc).2.1 X hx)
      unfold wt
      split <;> omega
    have hs := sum_le_sum h
    rwa [sum_const, Nat.nsmul_eq_mul] at hs
  have h := sum_le_sum (fun x h ↦ firstLevel ht hu (show x ∈ X from h) hy)
  rw [sum_add_distrib, incidences, ← sum_filter, filter_notMem_eq_sdiff, sum_const,
    Nat.nsmul_eq_mul, sum_const, Nat.nsmul_eq_mul, hu X hx, inter_comm Y X,
    ← Nat.mul_assoc, show m * (m * (2*m)) = 2 * m^3 by grind only] at h
  rw [Nat.mul_comm 2 S.card]
  exact le_trans (Nat.add_le_add_right hl _) h

private theorem savingCommon (d r m : ℕ) (hd : 0 < d) (hr : 0 < r) (he : d + r = m) :
    2 * m.choose 2 ≤ d * r * m := by
  have h : m ≤ d * r + 1 := by
    cases d with
    | zero => omega
    | succ p =>
      cases r with
      | zero => omega
      | succ q =>
        rw [Nat.succ_mul, Nat.mul_succ]
        omega
  have hh := Nat.mul_le_mul_right m h
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_two] at hh
  have h2 := twice_choose_two m
  omega

private theorem intersectingCommon {G S : Family} (ht : Triple G S) {m : ℕ}
    (hu : ∀ E ∈ G, E.card = m) (ih : Upper m)
    {X Y : Edge} (hx : X ∈ G) (hy : Y ∈ G) (hne : X ≠ Y) (hi : (X ∩ Y).Nonempty) :
    N G + S.card + (m+1).choose 3 ≤ B (m+1) := by
  have ha : Allowed m G := by
    refine ⟨⟨X, hx⟩, hu, ?_⟩
    rintro ⟨A, B, _, hd, he⟩
    rw [he, mem_insert, mem_singleton] at hx hy
    rcases hx with h | h <;> rcases hy with h' | h'
    · exact hne (h.trans h'.symm)
    · rw [h, h', disjoint_iff_inter_eq_empty.mp hd] at hi
      exact not_nonempty_empty hi
    · rw [h, h', disjoint_iff_inter_eq_empty.mp hd.symm] at hi
      exact not_nonempty_empty hi
    · exact hne (h.trans h'.symm)
  have hd : 0 < (X \ Y).card := by
    have hn : ¬ X ⊆ Y := fun h ↦ hne (eq_of_subset_of_card_le h
      (by rw [hu X hx, hu Y hy]))
    obtain ⟨x,hx',hy'⟩ := not_subset.mp hn
    exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx',hy'⟩⟩
  have hs := savingCommon _ _ m hd (card_pos.mpr hi)
    ((card_sdiff_add_card_inter X Y).trans (hu X hx))
  have hc := tripleCount ht hu hx hy
  have hb := ih G ha
  rw [stepB, Nat.choose_succ_succ m 2]
  change N G + S.card + (m.choose 2 + m.choose 3) ≤ B m + m^3
  omega

/-- Three disjoint edges cannot be doubly met by four points. -/
private theorem threeDisjoint {G : Family} {X Y Z : Edge}
    (hx : X ∈ G) (hy : Y ∈ G) (hz : Z ∈ G)
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z) : N G = 0 := by
  unfold N
  apply card_eq_zero.mpr
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨C,hc⟩
  obtain ⟨⟨_,h4⟩, hcov, _⟩ := mem_good.mp hc
  obtain ⟨_,_,he⟩ := split_disjoint_hits hxy h4 (hcov X hx) (hcov Y hy)
  have hd : Disjoint C Z := by
    rw [← he]
    exact disjoint_union_left.mpr ⟨disjoint_of_subset_left inter_subset_right hxz,
      disjoint_of_subset_left inter_subset_right hyz⟩
  have hh := hcov Z hz
  rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at hh
  omega

private theorem disjointWithTriple {G S : Family} (ht : Triple G S)
    (hd : ∀ X ∈ G, ∀ Y ∈ G, X ≠ Y → Disjoint X Y)
    (hg : G.Nonempty) (hs : S.Nonempty) : N G = 0 := by
  obtain ⟨C,hc⟩ := hs
  obtain ⟨_, hh, hp⟩ := ht C hc
  obtain ⟨X,hx⟩ := hg
  obtain ⟨x,hx'⟩ := hh X hx
  obtain ⟨hxx,hxc⟩ := mem_inter.mp hx'
  obtain ⟨Y,hy,hdy⟩ := hp {x} (singleton_subset_iff.mpr hxc) (by simp)
  have hne : X ≠ Y := fun h ↦ disjoint_singleton_left.mp hdy (h ▸ hxx)
  obtain ⟨y,hy'⟩ := hh Y hy
  obtain ⟨hyy,hyc⟩ := mem_inter.mp hy'
  obtain ⟨Z,hz,hdz⟩ := hp {x,y} (insert_subset hxc (singleton_subset_iff.mpr hyc))
    (by have h := card_insert_le x ({y} : Edge); rw [card_singleton] at h; omega)
  have hxz : X ≠ Z := fun h ↦ disjoint_left.mp hdz (mem_insert_self _ _) (h ▸ hxx)
  have hyz : Y ≠ Z := fun h ↦ disjoint_left.mp hdz (by simp : y ∈ ({x,y} : Edge)) (h ▸ hyy)
  exact threeDisjoint hx hy hz (hd X hx Y hy hne) (hd X hx Z hz hxz) (hd Y hy Z hz hyz)

private theorem baseLoss {m : ℕ} (hm : 2 ≤ m) :
    (m+1).choose 3 ≤ B m ∧ (m+1).choose 3 ≤ m^3 := by
  have h2 := Nat.choose_succ_right_eq m 1
  rw [Nat.choose_one_right] at h2
  have h3 := Nat.choose_succ_right_eq m 2
  change m.choose 2 * 2 = m * (m - 1) at h2
  change m.choose 3 * 3 = m.choose 2 * (m - 2) at h3
  have h4 := Nat.mul_le_mul_right (m-1) hm
  have h5 := Nat.mul_le_mul_left (m.choose 2) (show m + 1 ≤ 3 * m.choose 2 by omega)
  have h6 := Nat.mul_le_mul_left (m.choose 2) (show m + 1 ≤ 3 * m by omega)
  have h7 := Nat.mul_le_mul_left (m.choose 2) (show m - 2 + 3 ≤ m + 1 by omega)
  rw [Nat.mul_add, ← h3] at h7
  rw [Nat.mul_left_comm, ← Nat.pow_two] at h5
  rw [Nat.mul_left_comm] at h6
  have h8 := Nat.mul_le_mul_right m (show m.choose 2 ≤ m^2 by
    have := twice_choose_two m
    omega)
  rw [← Nat.pow_succ] at h8
  change m.choose 2 * m ≤ m^3 at h8
  rw [Nat.choose_succ_succ m 2, B]
  change m.choose 2 + m.choose 3 ≤ m.choose 2 ^ 2 ∧ m.choose 2 + m.choose 3 ≤ m^3
  omega

private theorem plainBound {G : Family} {m : ℕ} (hg : G.Nonempty)
    (hu : ∀ E ∈ G, E.card = m) (ih : Upper m) : N G ≤ B m := by
  by_cases h : ∃ X Y : Edge, X ≠ Y ∧ Disjoint X Y ∧ G = {X,Y}
  · obtain ⟨X,Y,_,hd,he⟩ := h
    have hx : X ∈ G := by rw [he]; simp
    have hy : Y ∈ G := by rw [he]; simp
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := ground G)
      (t := range ((ground G).card + 1)) (by rw [card_range]; omega)
    have hh := card_le_pairs_erase (S := good G) (z := z) hd (by
      intro C hc
      obtain ⟨⟨hs,h4⟩,hcov,_⟩ := mem_good.mp hc
      exact ⟨h4,hcov X hx,hcov Y hy,fun hc' ↦ hz (hs hc')⟩)
    have hn : z ∉ X := fun h ↦ hz (mem_biUnion.mpr ⟨X,hx,h⟩)
    rw [erase_eq_of_notMem hn, hu X hx, hu Y hy, ← Nat.pow_two] at hh
    exact hh
  · exact (Nat.le_add_right _ _).trans (ih G ⟨hg,hu,h⟩)

theorem commonStep : CommonStep := by
  intro m hm ih F hf _ a ha
  have hg := project_nonempty hf.1 ({a} : Edge)
  have hu := project_uniform hf.2.1 (P := {a}) (by simp)
    (fun E he ↦ ⟨a, mem_inter.mpr ⟨ha E he, mem_singleton_self _⟩⟩)
  obtain ⟨S,ht,he⟩ := reduceCommon ha
  rw [he]
  by_cases h : ∃ X ∈ project F {a}, ∃ Y ∈ project F {a}, X ≠ Y ∧ (X ∩ Y).Nonempty
  · obtain ⟨X,hx,Y,hy,hn,hi⟩ := h
    exact intersectingCommon ht hu ih hx hy hn hi
  · have hd : ∀ X ∈ project F {a}, ∀ Y ∈ project F {a}, X ≠ Y → Disjoint X Y := by
      intro X hx Y hy hn
      exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp
        (fun hi ↦ h ⟨X,hx,Y,hy,hn,hi⟩))
    rw [stepB]
    obtain ⟨h1,h2⟩ := baseLoss hm
    by_cases hs : S.Nonempty
    · rw [disjointWithTriple ht hd hg hs]
      obtain ⟨X,hx⟩ := hg
      have hc := tripleCount ht hu hx hx
      omega
    · have hb := plainBound hg hu ih
      rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
      omega

end P94
#print axioms P94.commonStep
