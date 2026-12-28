import Core94

/-! Upper bound in the presence of two disjoint edges. -/

namespace P94
open Finset

/-- The loss from one third edge. Here a is the larger intersection with that edge,
and v is the size of the complement of the smaller intersection in its edge. -/
private theorem disjoint_loss (k a v : ℕ) (hk : 3 ≤ k) (ha : a < k)
    (hav : a ≤ v) (hv : k ≤ 2 * v) :
    k.choose 3 ≤ (k.choose 2 - a.choose 2) * v.choose 2 := by
  have hp := Nat.choose_succ_right k 1 (by omega)
  rw [Nat.choose_one_right] at hp
  change k.choose 2 = (k - 1) + (k - 1).choose 2 at hp
  have hl := Nat.add_one_mul_choose_eq (k - 1) 2
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at hl
  change k * (k - 1).choose 2 = k.choose 3 * 3 at hl
  by_cases he : a = k - 1
  · subst a
    have hc := Nat.choose_le_choose 2 hav
    have h := Nat.mul_le_mul (show k ≤ 3 * (k.choose 2 - (k - 1).choose 2) by omega) hc
    rw [Nat.mul_assoc 3] at h
    omega
  have hp' := Nat.choose_succ_right (k - 1) 1 (by omega)
  rw [Nat.choose_one_right] at hp'
  change (k - 1).choose 2 = k - 1 - 1 + (k - 1 - 1).choose 2 at hp'
  have hc := Nat.choose_le_choose 2 (show a ≤ k - 1 - 1 by omega)
  have h₁ : 4 * (k - 1) ≤ 3 * (k.choose 2 - a.choose 2) := by omega
  have hm := Nat.mul_le_mul hv (show k - 1 - 1 ≤ 2 * (v - 1) by omega)
  have hn := Nat.mul_le_mul_left (k - 1) hm
  have hq := Nat.choose_succ_right_eq (k - 1) 1
  have hr := Nat.choose_succ_right_eq v 1
  rw [Nat.choose_one_right] at hq hr
  have left : (k - 1) * (k * (k - 1 - 1)) = 2 * (k * (k - 1).choose 2) := by
    grind only
  have right : (k - 1) * (2 * v * (2 * (v - 1))) = 2 * (4 * (k - 1) * v.choose 2) := by
    grind only
  rw [left, right] at hn
  have h := Nat.mul_le_mul_right (v.choose 2) h₁
  rw [Nat.mul_assoc 3] at h
  omega

/-- A four-point double cover is recovered from its two traces. -/
private theorem disjoint_split {F : Family} {A T C : Edge}
    (ha : A ∈ F) (ht : T ∈ F) (hd : Disjoint A T) (hC : C ∈ good F) :
    (C ∩ A).card = 2 ∧ (C ∩ T).card = 2 ∧ (C ∩ A) ∪ (C ∩ T) = C := by
  obtain ⟨⟨_, hc⟩, hcov, _⟩ := mem_good.mp hC
  have h₁ := hcov A ha
  have h₂ := hcov T ht
  have hs : (C ∩ A) ∪ (C ∩ T) ⊆ C := union_subset inter_subset_left inter_subset_left
  have he : ((C ∩ A) ∪ (C ∩ T)).card = (C ∩ A).card + (C ∩ T).card :=
    card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hd)
  have hu := card_le_card hs
  exact ⟨by omega, by omega, eq_of_subset_of_card_le hs (by omega)⟩

/-- Exclude the rectangle of choices in which the first pair misses H at least once
and the second pair misses H twice. -/
private theorem disjoint_count {k : ℕ} {F : Family} {A T H : Edge}
    (hf : Allowed k F) (ha : A ∈ F) (ht : T ∈ F) (hh : H ∈ F) (hd : Disjoint A T) :
    N F + (k.choose 2 - (A ∩ H).card.choose 2) * (T \ H).card.choose 2 ≤ B k := by
  let pairs := A.powersetCard 2 ×ˢ T.powersetCard 2
  let bad := (A.powersetCard 2 \ (A ∩ H).powersetCard 2) ×ˢ (T \ H).powersetCard 2
  have hbad : bad ⊆ pairs := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨(mem_sdiff.mp h₁).1, powersetCard_mono sdiff_subset h₂⟩
  have hcount : N F ≤ (pairs \ bad).card := by
    apply card_le_card_of_injOn (fun C : Edge ↦ (C ∩ A, C ∩ T))
    · intro C hC
      obtain ⟨h₁, h₂, he⟩ := disjoint_split ha ht hd hC
      refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, h₁⟩,
        mem_powersetCard.mpr ⟨inter_subset_right, h₂⟩⟩, ?_⟩
      intro h
      obtain ⟨hp, hq⟩ := mem_product.mp h
      have ht' : C ∩ T ⊆ T \ H := (mem_powersetCard.mp hq).1
      have hs : C ∩ H ⊆ C ∩ A := by
        intro x hx
        obtain ⟨hc, hhx⟩ := mem_inter.mp hx
        rw [← he] at hc
        exact (mem_union.mp hc).resolve_right fun ht ↦ (mem_sdiff.mp (ht' ht)).2 hhx
      have he' := eq_of_subset_of_card_le hs (h₁.le.trans ((mem_good.mp hC).2.1 H hh))
      apply (mem_sdiff.mp hp).2
      apply mem_powersetCard.mpr
      refine ⟨?_, h₁⟩
      change C ∩ A ⊆ A ∩ H
      apply subset_inter_iff.mpr
      exact ⟨inter_subset_right, he' ▸ (show C ∩ H ⊆ H from inter_subset_right)⟩
    · intro C hC D hD he
      have he₁ : C ∩ A = D ∩ A := congrArg Prod.fst he
      have he₂ : C ∩ T = D ∩ T := congrArg Prod.snd he
      have hs := (disjoint_split ha ht hd hC).2.2
      rw [he₁, he₂, (disjoint_split ha ht hd hD).2.2] at hs
      exact hs.symm
  have he : pairs.card = B k := by
    unfold pairs B
    rw [card_product, card_powersetCard, card_powersetCard, hf.2.1 A ha, hf.2.1 T ht, Nat.pow_two]
  have hc : bad.card = (k.choose 2 - (A ∩ H).card.choose 2) * (T \ H).card.choose 2 := by
    unfold bad
    rw [card_product, card_sdiff_of_subset (powersetCard_mono inter_subset_left),
      card_powersetCard, card_powersetCard, card_powersetCard, hf.2.1 A ha]
  have hu := card_sdiff_add_card_eq_card hbad
  rw [hc, he] at hu
  omega

private theorem disjoint_ordered {k : ℕ} {F : Family} {A T H : Edge}
    (hk : 3 ≤ k) (hf : Allowed k F) (ha : A ∈ F) (ht : T ∈ F) (hh : H ∈ F)
    (hd : Disjoint A T) (hne : H ≠ A) (ho : (T ∩ H).card ≤ (A ∩ H).card) :
    N F + k.choose 3 ≤ B k := by
  have hA := hf.2.1 A ha
  have hT := hf.2.1 T ht
  have hH := hf.2.1 H hh
  have hlt : (A ∩ H).card < k := by
    apply Nat.lt_of_not_ge
    intro h
    have h₁ : A ∩ H = A := eq_of_subset_of_card_le inter_subset_left (hA.le.trans h)
    have h₂ : A ∩ H = H := eq_of_subset_of_card_le inter_subset_right (hH.le.trans h)
    exact hne (h₂.symm.trans h₁)
  have hs : (A ∩ H) ∪ (T ∩ H) ⊆ H := union_subset inter_subset_right inter_subset_right
  have hu := card_le_card hs
  rw [card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left hd)] at hu
  have hv := card_sdiff_add_card_inter T H
  have hl := disjoint_loss k (A ∩ H).card (T \ H).card hk hlt (by omega) (by omega)
  exact (Nat.add_le_add_left hl (N F)).trans (disjoint_count hf ha ht hh hd)

/-- The excluded two-edge family is the only obstruction in the disjoint case. -/
theorem disjoint_upper (k : ℕ) (hk : 3 ≤ k) (F : Family) (hf : Allowed k F)
    (A B' : Edge) (ha : A ∈ F) (hb : B' ∈ F) (hd : Disjoint A B') :
    N F + k.choose 3 ≤ B k := by
  have hne : A ≠ B' := by
    intro h
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by rw [hf.2.1 A ha]; omega)
    exact disjoint_left.mp hd hx (h ▸ hx)
  have hthird : ∃ H ∈ F, H ≠ A ∧ H ≠ B' := by
    by_contra hn
    apply hf.2.2
    refine ⟨A, B', hne, hd, ?_⟩
    ext E
    rw [mem_insert, mem_singleton]
    constructor
    · intro he
      by_cases h : E = A
      · exact .inl h
      · exact .inr (by by_contra h'; exact hn ⟨E, he, h, h'⟩)
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
  obtain ⟨H, hh, h₁, h₂⟩ := hthird
  rcases le_total (B' ∩ H).card (A ∩ H).card with ho | ho
  · exact disjoint_ordered hk hf ha hb hh hd h₁ ho
  · exact disjoint_ordered hk hf hb ha hh hd.symm h₂ ho

end P94
