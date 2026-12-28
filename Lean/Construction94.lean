import Core94

/-! The lower bound from two edges with a single common vertex. -/

namespace P94
open Finset

/-- When every edge meets the cover exactly twice, deleting any vertex loses a hit. -/
private theorem tight_minimal {F : Family} {C : Edge} (hground : C ⊆ ground F)
    (htight : ∀ E ∈ F, (C ∩ E).card = 2) : Minimal F C := by
  refine ⟨fun E hE ↦ (htight E hE).ge, ?_⟩
  intro D hD
  obtain ⟨x, hx, hxD⟩ := exists_of_ssubset hD
  obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp (hground hx)
  refine ⟨E, hE, ?_⟩
  rw [← htight E hE]
  apply card_lt_card
  refine ⟨inter_subset_inter_right hD.1, ?_⟩
  intro h
  exact hxD (mem_inter.mp (h (mem_inter.mpr ⟨hx, hxE⟩))).1

/-- Intersecting with one edge recovers its chosen pair. -/
private theorem recover_pair {X Y P Q : Edge} {a : ℕ} (hd : Disjoint X Y)
    (ha : a ∉ Y) (hp : P ⊆ X) (hq : Q ⊆ Y) : (P ∪ Q) ∩ insert a X = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨hu, hi⟩ := mem_inter.mp hx
    rcases mem_union.mp hu with h | h
    · exact h
    rcases mem_insert.mp hi with rfl | hX
    · exact (ha (hq h)).elim
    · exact (disjoint_left.mp hd hX (hq h)).elim
  · intro h
    exact mem_inter.mpr ⟨mem_union.mpr (.inl h), mem_insert_of_mem (hp h)⟩

/-- Choose two vertices independently in each petal and take the union. -/
theorem attain (k : ℕ) (hk : 3 ≤ k) : Attain k := by
  let a := k - 1
  let X := range a
  let Y := X.image (fun x ↦ x + k)
  have hX : X.card = k - 1 := card_range a
  have hY : Y.card = k - 1 := by
    exact (card_image_of_injective X (fun _ _ h ↦ Nat.add_right_cancel h)).trans hX
  have haX : a ∉ X := by simp [X]
  have haY : a ∉ Y := by
    intro h
    obtain ⟨x, _, he⟩ := mem_image.mp h
    dsimp [a] at he
    omega
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro x hx hy
    have hlt : x < k - 1 := mem_range.mp hx
    obtain ⟨y, _, he⟩ := mem_image.mp hy
    omega
  let A := insert a X
  let T := insert a Y
  let F : Family := {A, T}
  have hA : A ∈ F := by simp [F]
  have hT : T ∈ F := by simp [F]
  have casesF : ∀ E ∈ F, E = A ∨ E = T := by simp [F]
  refine ⟨F, ⟨⟨A, hA⟩, ?_, ?_⟩, ?_⟩
  · intro E hE
    rcases casesF E hE with rfl | rfl
    · rw [show A.card = X.card + 1 from card_insert_of_notMem haX, hX]
      omega
    · rw [show T.card = Y.card + 1 from card_insert_of_notMem haY, hY]
      omega
  · have hall : ∀ E ∈ F, a ∈ E := by
      intro E hE
      rcases casesF E hE with rfl | rfl <;> exact mem_insert_self _ _
    rintro ⟨U, V, _, huv, hF⟩
    exact disjoint_left.mp huv (hall U (by rw [hF]; simp)) (hall V (by rw [hF]; simp))
  let pairs := (X.powersetCard 2) ×ˢ (Y.powersetCard 2)
  have splitPairs : ∀ p ∈ pairs, (p.1 ⊆ X ∧ p.1.card = 2) ∧ (p.2 ⊆ Y ∧ p.2.card = 2) := by
    intro p hp
    exact ⟨mem_powersetCard.mp (mem_product.mp hp).1, mem_powersetCard.mp (mem_product.mp hp).2⟩
  let join : Edge × Edge → Edge := fun p ↦ p.1 ∪ p.2
  have recover : ∀ p ∈ pairs, join p ∩ A = p.1 ∧ join p ∩ T = p.2 := by
    intro p hp
    obtain ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ := splitPairs p hp
    refine ⟨recover_pair hd haY h₁ h₂, ?_⟩
    unfold join
    rw [union_comm]
    exact recover_pair hd.symm haX h₂ h₁
  have hcount : pairs.card = B (k - 1) := by
    unfold pairs B
    rw [card_product, card_powersetCard, card_powersetCard, hX, hY, Nat.pow_two]
  rw [← hcount]
  apply card_le_card_of_injOn join
  · intro p hp
    obtain ⟨⟨h₁, hc₁⟩, ⟨h₂, hc₂⟩⟩ := splitPairs p hp
    obtain ⟨h₃, h₄⟩ := recover p hp
    have hg : join p ⊆ ground F := by
      intro x hx
      apply mem_biUnion.mpr
      rcases mem_union.mp hx with h | h
      · exact ⟨A, hA, mem_insert_of_mem (h₁ h)⟩
      · exact ⟨T, hT, mem_insert_of_mem (h₂ h)⟩
    refine mem_good.mpr ⟨⟨hg, ?_⟩, tight_minimal hg ?_⟩
    · unfold join
      rw [card_union_of_disjoint (Disjoint.mono h₁ h₂ hd), hc₁, hc₂]
    · intro E hE
      rcases casesF E hE with rfl | rfl
      · rw [h₃, hc₁]
      · rw [h₄, hc₂]
  · intro p hp q hq he
    apply Prod.ext
    · rw [← (recover p hp).1, ← (recover q hq).1, he]
    · rw [← (recover p hp).2, ← (recover q hq).2, he]

end P94
