import Core94

/-! Projections away from one or two transversal points in Problem 94. -/

namespace P94
open Finset

/-- Give every edge its own point outside a prescribed finite set. -/
theorem exists_private_points (F : Family) (V : Edge) :
    ∃ z : Edge → ℕ, (∀ E ∈ F, z E ∉ V) ∧ Set.InjOn z (F : Set Edge) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp [Set.InjOn]⟩
  | @insert E F he ih =>
    obtain ⟨z, hz, hi⟩ := ih
    let S := V ∪ F.image z
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (range (S.card + 1)).card by rw [card_range]; omega)
    have hV : x ∉ V := fun h ↦ hx (mem_union.mpr (.inl h))
    have hF (D) (hd : D ∈ F) : x ≠ z D := by
      intro h
      exact hx (mem_union.mpr (.inr (mem_image.mpr ⟨D, hd, h.symm⟩)))
    refine ⟨fun D ↦ if D = E then x else z D, ?_, ?_⟩
    · intro D hd
      dsimp only
      split
      · exact hV
      · next h => exact hz D ((mem_insert.mp hd).resolve_left h)
    · intro A ha B hb hab
      by_cases hA : A = E
      · by_cases hB : B = E
        · exact hA.trans hB.symm
        · simp only [if_pos hA, if_neg hB] at hab
          exact (hF B ((mem_insert.mp hb).resolve_left hB) hab).elim
      · have ha' := (mem_insert.mp ha).resolve_left hA
        by_cases hB : B = E
        · simp only [if_neg hA, if_pos hB] at hab
          exact (hF A ha' hab.symm).elim
        · simp only [if_neg hA, if_neg hB] at hab
          exact hi ha' ((mem_insert.mp hb).resolve_left hB) hab

/-- Private points are chosen outside both the old ground and the transversal. -/
noncomputable def privatePoint (F : Family) (P : Edge) : Edge → ℕ :=
  (exists_private_points F (ground F ∪ P)).choose

theorem privatePoint_fresh {F : Family} {P E : Edge} (he : E ∈ F) :
    privatePoint F P E ∉ ground F ∪ P :=
  (exists_private_points F (ground F ∪ P)).choose_spec.1 E he

theorem privatePoint_inj (F : Family) (P : Edge) :
    Set.InjOn (privatePoint F P) (F : Set Edge) :=
  (exists_private_points F (ground F ∪ P)).choose_spec.2

/-- A double hit requires one extra point to keep the projected rank constant. -/
noncomputable def projectEdge (F : Family) (P E : Edge) : Edge :=
  if (E ∩ P).card = 2 then insert (privatePoint F P E) (E \ P) else E \ P

/-- Using an image automatically discards repeated projected edges. -/
noncomputable def project (F : Family) (P : Edge) : Family :=
  F.image (projectEdge F P)

/-- The bucket avoiding the transversal. -/
noncomputable def avoiding (F : Family) (P : Edge) : Family :=
  (good F).filter fun C ↦ Disjoint C P

variable {F : Family} {P E C : Edge} {m : ℕ}

theorem mem_project (he : E ∈ F) : projectEdge F P E ∈ project F P :=
  mem_image_of_mem _ he

theorem project_nonempty (hf : F.Nonempty) (P : Edge) : (project F P).Nonempty := by
  obtain ⟨E, he⟩ := hf
  exact ⟨_, mem_project he⟩

theorem projectEdge_keep {x : ℕ} (hx : x ∈ E) (hp : x ∉ P) :
    x ∈ projectEdge F P E := by
  unfold projectEdge
  split
  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hx, hp⟩)
  · exact mem_sdiff.mpr ⟨hx, hp⟩

theorem project_uniform (hu : ∀ E ∈ F, E.card = m + 1)
    (hp : P.card ≤ 2) (ht : ∀ E ∈ F, (E ∩ P).Nonempty) :
    ∀ G ∈ project F P, G.card = m := by
  intro G hg
  obtain ⟨E, he, rfl⟩ := mem_image.mp hg
  have hpos := card_pos.mpr (ht E he)
  have hle := card_le_card (inter_subset_right (s₁ := E) (s₂ := P))
  have hc := card_sdiff_add_card_inter E P
  rw [hu E he] at hc
  unfold projectEdge
  split
  · have hn : privatePoint F P E ∉ E \ P := by
      intro hz
      exact privatePoint_fresh he (mem_union.mpr (.inl
        (mem_biUnion.mpr ⟨E, he, (mem_sdiff.mp hz).1⟩)))
    rw [card_insert_of_notMem hn]
    omega
  · omega

/-- All traces on the original ground away from P are preserved, including proper subsets. -/
theorem inter_projectEdge (he : E ∈ F) (hc : C ⊆ ground F) (hd : Disjoint C P) :
    C ∩ projectEdge F P E = C ∩ E := by
  ext x
  constructor
  · intro h
    obtain ⟨hx, hx'⟩ := mem_inter.mp h
    refine mem_inter.mpr ⟨hx, ?_⟩
    have hne : x ≠ privatePoint F P E := by
      intro heq
      exact privatePoint_fresh he (mem_union.mpr (.inl (heq ▸ hc hx)))
    unfold projectEdge at hx'
    split at hx'
    · exact (mem_sdiff.mp ((mem_insert.mp hx').resolve_left hne)).1
    · exact (mem_sdiff.mp hx').1
  · intro h
    obtain ⟨hx, hx'⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨hx, projectEdge_keep hx' (disjoint_left.mp hd hx)⟩

/-- The identity on four-sets gives the required injection, even if projections coincide. -/
theorem avoiding_subset_good_project (F : Family) (P : Edge) :
    avoiding F P ⊆ good (project F P) := by
  intro C hc
  obtain ⟨hc, hd⟩ := mem_filter.mp hc
  obtain ⟨⟨hsub, hcard⟩, hcov, hmin⟩ := mem_good.mp hc
  refine mem_good.mpr ⟨⟨?_, hcard⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨E, he, hxe⟩ := mem_biUnion.mp (hsub hx)
    exact mem_biUnion.mpr ⟨_, mem_project he,
      projectEdge_keep hxe (disjoint_left.mp hd hx)⟩
  · intro G hg
    obtain ⟨E, he, rfl⟩ := mem_image.mp hg
    rw [inter_projectEdge he hsub hd]
    exact hcov E he
  · intro D hD
    obtain ⟨E, he, hlt⟩ := hmin D hD
    refine ⟨_, mem_project he, ?_⟩
    rw [inter_projectEdge he (Subset.trans hD.1 hsub) (disjoint_of_subset_left hD.1 hd)]
    exact hlt

/-- The empty-intersection bucket has coefficient one in the rank reduction. -/
theorem avoiding_card_le (F : Family) (P : Edge) :
    (avoiding F P).card ≤ N (project F P) :=
  card_le_card (avoiding_subset_good_project F P)

/-- If two projected edges are disjoint, all old common points lie in P. -/
theorem shared_mem_of_disjoint_project {D : Edge} {x : ℕ}
    (hd : Disjoint (projectEdge F P E) (projectEdge F P D))
    (he : x ∈ E) (hx : x ∈ D) : x ∈ P := by
  by_contra hn
  exact disjoint_left.mp hd (projectEdge_keep he hn) (projectEdge_keep hx hn)

/-- A two-edge disjoint projection of an intersecting family without a common point
in P must have padded at least one edge. -/
theorem project_pair_padded {A B : Edge} (hp : P.card ≤ 2)
    (hi : ∀ E ∈ F, ∀ D ∈ F, (E ∩ D).Nonempty)
    (hn : ∀ x ∈ P, ∃ G ∈ F, x ∉ G) (hd : Disjoint A B) (heq : project F P = {A, B}) :
    ∃ E ∈ F, (E ∩ P).card = 2 := by
  have ha : A ∈ project F P := by rw [heq]; simp
  have hb : B ∈ project F P := by rw [heq]; simp
  obtain ⟨E, he, hE⟩ := mem_image.mp ha
  obtain ⟨D, hd', hD⟩ := mem_image.mp hb
  obtain ⟨x, hx⟩ := hi E he D hd'
  obtain ⟨hxe, hxd⟩ := mem_inter.mp hx
  have hxp := shared_mem_of_disjoint_project
    (F := F) (P := P) (by rw [hE, hD]; exact hd) hxe hxd
  obtain ⟨G, hg, hxg⟩ := hn x hxp
  have pad (U : Edge) (hu : U ∈ F) (hxu : x ∈ U)
      (hdis : Disjoint (projectEdge F P U) (projectEdge F P G)) : (U ∩ P).card = 2 := by
    obtain ⟨y, hy⟩ := hi U hu G hg
    obtain ⟨hyu, hyg⟩ := mem_inter.mp hy
    have hyp := shared_mem_of_disjoint_project hdis hyu hyg
    have hl : 1 < (U ∩ P).card := one_lt_card.mpr
      ⟨x, mem_inter.mpr ⟨hxu, hxp⟩, y, mem_inter.mpr ⟨hyu, hyp⟩, fun h ↦ hxg (h ▸ hyg)⟩
    exact Nat.le_antisymm ((card_le_card inter_subset_right).trans hp) hl
  have hg' := mem_project (P := P) hg
  rw [heq, mem_insert, mem_singleton] at hg'
  rcases hg' with h | h
  · exact ⟨D, hd', pad D hd' hxd (by rw [hD, h]; exact hd.symm)⟩
  · exact ⟨E, he, pad E he hxe (by rw [hE, h]; exact hd)⟩

/-- A four-set doubly hitting two disjoint edges splits into two pairs. -/
theorem split_disjoint_hits {A B : Edge} (hd : Disjoint A B) (hc : C.card = 4)
    (ha : 2 ≤ (C ∩ A).card) (hb : 2 ≤ (C ∩ B).card) :
    (C ∩ A).card = 2 ∧ (C ∩ B).card = 2 ∧ (C ∩ A) ∪ (C ∩ B) = C := by
  have hd' : Disjoint (C ∩ A) (C ∩ B) :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd)
  have hs : (C ∩ A) ∪ (C ∩ B) ⊆ C := union_subset inter_subset_left inter_subset_left
  have hle := card_le_card hs
  rw [card_union_of_disjoint hd'] at hle
  refine ⟨by omega, by omega, eq_of_subset_of_card_le hs ?_⟩
  rw [card_union_of_disjoint hd']
  omega

/-- A bucket doubly hitting two disjoint edges and avoiding z on the first edge
injects into pairs on the two sides with z erased. -/
theorem card_le_pairs_erase {A B : Edge} {z : ℕ} {S : Family} (hd : Disjoint A B)
    (hs : ∀ C ∈ S, C.card = 4 ∧ 2 ≤ (C ∩ A).card ∧ 2 ≤ (C ∩ B).card ∧ z ∉ C) :
    S.card ≤ (A.erase z).card.choose 2 * B.card.choose 2 := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_le_card_of_injOn (fun C ↦ (C ∩ A, C ∩ B))
  · intro C hc
    obtain ⟨h4, ha, hb, hz⟩ := hs C hc
    obtain ⟨h1, h2, _⟩ := split_disjoint_hits hd h4 ha hb
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_, h1⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, h2⟩⟩
    intro x hx
    obtain ⟨hxc, hxa⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨fun heq ↦ hz (heq ▸ hxc), hxa⟩
  · intro C hc D hd' heq
    obtain ⟨h4, ha, hb, _⟩ := hs C hc
    obtain ⟨h4', ha', hb', _⟩ := hs D hd'
    exact (split_disjoint_hits hd h4 ha hb).2.2.symm.trans
      ((congrArg (fun t : Edge × Edge ↦ t.1 ∪ t.2) heq).trans
        (split_disjoint_hits hd h4' ha' hb').2.2)

/-- Drop the private point from its side of the disjoint pair before counting. -/
theorem avoiding_card_le_of_pair {X Y : Edge} (hu : ∀ G ∈ project F P, G.card = m)
    (hd : Disjoint X Y) (heq : project F P = {X, Y})
    (hpad : ∃ E ∈ F, (E ∩ P).card = 2) :
    (avoiding F P).card ≤ (m - 1).choose 2 * m.choose 2 := by
  obtain ⟨E, he, htwo⟩ := hpad
  let z := privatePoint F P E
  have hz : z ∈ projectEdge F P E := by
    rw [projectEdge, if_pos htwo]
    exact mem_insert_self _ _
  have hbound (A B : Edge) (ha : A ∈ project F P) (hb : B ∈ project F P)
      (hdis : Disjoint A B) (hza : z ∈ A) :
      (avoiding F P).card ≤ (m - 1).choose 2 * m.choose 2 := by
    have hs (C : Edge) (hc : C ∈ avoiding F P) :
        C.card = 4 ∧ 2 ≤ (C ∩ A).card ∧ 2 ≤ (C ∩ B).card ∧ z ∉ C := by
      obtain ⟨⟨_, h4⟩, hcovers, _⟩ := mem_good.mp (avoiding_subset_good_project F P hc)
      have hs' := (mem_good.mp (mem_filter.mp hc).1).1.1
      exact ⟨h4, hcovers A ha, hcovers B hb,
        fun hz' ↦ privatePoint_fresh he (mem_union.mpr (.inl (hs' hz')))⟩
    have h := card_le_pairs_erase hdis hs
    rw [card_erase_of_mem hza, hu A ha, hu B hb] at h
    exact h
  have hx : X ∈ project F P := by rw [heq]; simp
  have hy : Y ∈ project F P := by rw [heq]; simp
  have he' := mem_project (P := P) he
  rw [heq, mem_insert, mem_singleton] at he'
  rcases he' with h | h
  · exact hbound X Y hx hy hd (h ▸ hz)
  · exact hbound Y X hy hx hd.symm (h ▸ hz)

/-- The rank reduction either stays within the allowed class or yields the loss in §5.3.
The second case uses no inductive hypothesis on a disjoint two-edge family. -/
theorem project_or_loss (hf : Allowed (m + 1) F) (hp : P.card ≤ 2)
    (ht : ∀ E ∈ F, (E ∩ P).Nonempty) (hi : ∀ E ∈ F, ∀ D ∈ F, (E ∩ D).Nonempty)
    (hn : ∀ x ∈ P, ∃ G ∈ F, x ∉ G) :
    Allowed m (project F P) ∨ (avoiding F P).card + (m - 1) * m.choose 2 ≤ B m := by
  have hu := project_uniform hf.2.1 hp ht
  by_cases hex : ∃ X Y : Edge, X ≠ Y ∧ Disjoint X Y ∧ project F P = {X, Y}
  · right
    obtain ⟨X, Y, _, hd, heq⟩ := hex
    have h := avoiding_card_le_of_pair hu hd heq (project_pair_padded hp hi hn hd heq)
    have hq : (m - 1).choose 2 + (m - 1) = m.choose 2 := by
      cases m with
      | zero => rfl
      | succ n =>
        rw [Nat.succ_sub_one, Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.add_comm]
    refine (Nat.add_le_add_right h _).trans ?_
    rw [← Nat.add_mul, hq, B, Nat.pow_two]
  · exact .inl ⟨project_nonempty hf.1 P, hu, hex⟩

/-- Each used private point occurs in exactly its own projected edge. -/
theorem privatePoint_mem_projectEdge_iff {D : Edge} (he : E ∈ F) (hd : D ∈ F) :
    privatePoint F P E ∈ projectEdge F P D ↔ E = D ∧ (E ∩ P).card = 2 := by
  have hn : privatePoint F P E ∉ D \ P := by
    intro hx
    exact privatePoint_fresh he (mem_union.mpr (.inl
      (mem_biUnion.mpr ⟨D, hd, (mem_sdiff.mp hx).1⟩)))
  constructor
  · intro h
    unfold projectEdge at h
    split at h
    · next h2 =>
        have heq := privatePoint_inj F P he hd ((mem_insert.mp h).resolve_right hn)
        exact ⟨heq, heq ▸ h2⟩
    · exact (hn h).elim
  · rintro ⟨rfl, h2⟩
    rw [projectEdge, if_pos h2]
    exact mem_insert_self _ _

/-- Without padding the projection does not create any new four-sets. -/
theorem avoiding_eq_good_of_unpadded (hn : ∀ E ∈ F, (E ∩ P).card ≠ 2) :
    avoiding F P = good (project F P) := by
  refine Finset.Subset.antisymm (avoiding_subset_good_project F P) ?_
  intro C hc
  obtain ⟨⟨hsub, h4⟩, hcov, hmin⟩ := mem_good.mp hc
  have hs : C ⊆ ground F \ P := by
    intro x hx
    obtain ⟨G, hg, hxg⟩ := mem_biUnion.mp (hsub hx)
    obtain ⟨E, he, rfl⟩ := mem_image.mp hg
    change x ∈ projectEdge F P E at hxg
    rw [projectEdge, if_neg (hn E he)] at hxg
    obtain ⟨hxe, hxp⟩ := mem_sdiff.mp hxg
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨E, he, hxe⟩, hxp⟩
  have hs' : C ⊆ ground F := fun _ hx ↦ (mem_sdiff.mp (hs hx)).1
  have hd : Disjoint C P := disjoint_left.mpr fun _ hx ↦ (mem_sdiff.mp (hs hx)).2
  refine mem_filter.mpr ⟨mem_good.mpr ⟨⟨hs', h4⟩, ?_, ?_⟩, hd⟩
  · intro E he
    rw [← inter_projectEdge he hs' hd]
    exact hcov _ (mem_project he)
  · intro D hD
    obtain ⟨G, hg, hlt⟩ := hmin D hD
    obtain ⟨E, he, rfl⟩ := mem_image.mp hg
    rw [inter_projectEdge he (Subset.trans hD.1 hs') (disjoint_of_subset_left hD.1 hd)] at hlt
    exact ⟨E, he, hlt⟩

/-- For a singleton transversal, the uniform projection reduces to erasure. -/
theorem project_singleton (F : Family) (a : ℕ) :
    project F {a} = F.image (fun E ↦ E.erase a) := by
  apply image_congr
  intro E _
  have hle : (E ∩ {a}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
  rw [projectEdge, if_neg (by omega), sdiff_singleton_eq_erase]

/-- The common-point bucket avoiding a is precisely the reduced family's covers. -/
theorem avoiding_singleton (F : Family) (a : ℕ) :
    avoiding F {a} = good (F.image (fun E ↦ E.erase a)) := by
  rw [← project_singleton]
  apply avoiding_eq_good_of_unpadded
  intro E _
  have hle : (E ∩ {a}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
  omega

end P94
