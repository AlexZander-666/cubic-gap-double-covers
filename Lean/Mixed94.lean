import Reduction94
import Extension94

/-! Single-endpoint saving for two distinct edges avoiding the endpoint (case A). -/

namespace P94
open Finset

/-- The four points must include a common point of the two traces, since both traces
have size at least two and all their points lie in the three positions other than a. -/
private theorem common_trace {a : ℕ} {C U V : Edge} (hc : C.card = 4) (ha : a ∈ C)
    (hau : a ∉ U) (hav : a ∉ V) (hu : 2 ≤ (C ∩ U).card) (hv : 2 ≤ (C ∩ V).card) :
    (C ∩ (U ∩ V)).Nonempty := by
  have hs : (C ∩ U) ∪ (C ∩ V) ⊆ C.erase a := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨h, h'⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun e ↦ hau (e ▸ h'), h⟩
    · obtain ⟨h, h'⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun e ↦ hav (e ▸ h'), h⟩
  have h := card_le_card hs
  rw [card_erase_of_mem ha, hc] at h
  have he : (C ∩ U) ∩ (C ∩ V) = C ∩ (U ∩ V) := by
    ext x
    simp only [mem_inter]
    exact ⟨fun t ↦ ⟨t.1.1, t.1.2, t.2.2⟩, fun t ↦ ⟨⟨t.1, t.2.1⟩, t.1, t.2.2⟩⟩
  have hsum := card_union_add_card_inter (C ∩ U) (C ∩ V)
  rw [he] at hsum
  exact card_pos.mp (by omega)

/-- When there is no common pair, the three free positions come from three disjoint sets. -/
private theorem mixed_trace {a : ℕ} {C U V : Edge} (hc : C.card = 4) (ha : a ∈ C)
    (hau : a ∉ U) (hav : a ∉ V) (hu : 2 ≤ (C ∩ U).card) (hv : 2 ≤ (C ∩ V).card)
    (hl : (C ∩ (U ∩ V)).card < 2) :
    C ∈ ((U ∩ V) ×ˢ ((U \ V) ×ˢ (V \ U))).image
      (fun t ↦ ({a, t.1, t.2.1, t.2.2} : Edge)) := by
  obtain ⟨x, hx⟩ := common_trace hc ha hau hav hu hv
  obtain ⟨hxc, hxi⟩ := mem_inter.mp hx
  obtain ⟨hxu, hxv⟩ := mem_inter.mp hxi
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card (hl.trans_le hu)
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card (hl.trans_le hv)
  obtain ⟨hyc, hyu⟩ := mem_inter.mp hy
  obtain ⟨hzc, hzv⟩ := mem_inter.mp hz
  have hyv : y ∉ V := fun h ↦ hy' (mem_inter.mpr ⟨hyc, mem_inter.mpr ⟨hyu, h⟩⟩)
  have hzu : z ∉ U := fun h ↦ hz' (mem_inter.mpr ⟨hzc, mem_inter.mpr ⟨h, hzv⟩⟩)
  refine mem_image.mpr ⟨(x, y, z), mem_product.mpr ⟨hxi, mem_product.mpr
    ⟨mem_sdiff.mpr ⟨hyu, hyv⟩, mem_sdiff.mpr ⟨hzv, hzu⟩⟩⟩, ?_⟩
  have hs : ({a, x, y, z} : Edge) ⊆ C := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨ha, hxc, hyc, hzc⟩
  have ht : ({a, x, y, z} : Edge).card = 4 :=
    card_eq_four.mpr ⟨a, x, y, z, fun e ↦ hau (e.symm ▸ hxu), fun e ↦ hau (e.symm ▸ hyu),
      fun e ↦ hav (e.symm ▸ hzv), fun e ↦ hyv (e ▸ hxv), fun e ↦ hzu (e ▸ hxu),
      fun e ↦ hzu (e ▸ hyu), rfl⟩
  exact eq_of_subset_of_card_le hs (hc.trans ht.symm).le

/-- Charging each cover with at least two common points to a common pair leaves only
mixed pairs whose last point lies outside the first edge. -/
private theorem mixed_saving (m d r : ℕ) (hm : 2 ≤ m) (hd : 1 ≤ d) (he : m = d + r) :
    r.choose 2 * m + r * (d * d) + m.choose 2 ≤ m * m.choose 2 := by
  have hr := twice_choose_two r
  have hq : m.choose 2 = d.choose 2 + r.choose 2 + d * r := he ▸ choose_two_add d r
  have hid : m * m.choose 2 =
      r.choose 2 * m + r * (d * d) + m * d.choose 2 + d * (2 * r.choose 2) + d * r := by
    grind only
  have h₁ := Nat.mul_le_mul_right (d.choose 2) (show 1 ≤ m by omega)
  have h₂ := Nat.mul_le_mul_right (2 * r.choose 2) hd
  omega

/-- In case A, the bucket containing a but not b saves at least one pair budget. -/
theorem mixed (m : ℕ) (hm : 2 ≤ m) (F : Family) (hf : Allowed (m + 1) F)
    (a b : ℕ) (hab : a ≠ b) (ht : Hits F {a, b}) (X Y : Edge) (hx : X ∈ F) (hy : Y ∈ F)
    (hax : a ∉ X) (hay : a ∉ Y) (hne : X ≠ Y) :
    ((good F).filter fun C ↦ a ∈ C ∧ b ∉ C).card + m.choose 2 ≤ m * m.choose 2 := by
  have hb : ∀ E ∈ F, a ∉ E → b ∈ E := by
    intro E he ha
    obtain ⟨x, h⟩ := ht E he
    obtain ⟨hxe, hx'⟩ := mem_inter.mp h
    rw [mem_insert, mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact (ha hxe).elim
    · exact hxe
  have hbx := hb X hx hax
  have hby := hb Y hy hay
  let U := X.erase b
  let V := Y.erase b
  have hu : U.card = m := by
    unfold U
    rw [card_erase_of_mem hbx, hf.2.1 X hx, Nat.add_sub_cancel]
  have hv : V.card = m := by
    unfold V
    rw [card_erase_of_mem hby, hf.2.1 Y hy, Nat.add_sub_cancel]
  have hau : a ∉ U := by simpa only [U, mem_erase, and_iff_right hab] using hax
  have hav : a ∉ V := by simpa only [V, mem_erase, and_iff_right hab] using hay
  have hd : 1 ≤ (U \ V).card := by
    have hsum := card_sdiff_add_card_inter U V
    by_contra! hl
    have h₁ : U ∩ V = U := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h₂ : U ∩ V = V := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (erase_injOn' b hbx hby (h₁.symm.trans h₂))
  have he : m = (U \ V).card + (U ∩ V).card := (hu.symm.trans
    (card_sdiff_add_card_inter U V).symm)
  have hd' : (V \ U).card = (U \ V).card := by
    have hsum := card_sdiff_add_card_inter V U
    rw [inter_comm] at hsum
    omega
  let extQ := fun Q : Edge ↦ (good F).filter fun C ↦ insert a Q ⊆ C
  let A := ((U ∩ V).powersetCard 2).biUnion extQ
  let D := ((U ∩ V) ×ˢ ((U \ V) ×ˢ (V \ U))).image
    (fun t ↦ ({a, t.1, t.2.1, t.2.2} : Edge))
  have hA : A.card ≤ (U ∩ V).card.choose 2 * m := by
    rw [← card_powersetCard]
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro Q hQ
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hQ
    have ha : a ∉ Q := fun ha ↦ hau (mem_inter.mp (hs ha)).1
    exact extensionBound m F hf (insert a Q) (by rw [card_insert_of_notMem ha, hc])
  have hD : D.card ≤ (U ∩ V).card * ((U \ V).card * (U \ V).card) := by
    unfold D
    exact card_image_le.trans (by rw [card_product, card_product, hd'])
  have hs : ((good F).filter fun C ↦ a ∈ C ∧ b ∉ C) ⊆ A ∪ D := by
    intro C hC
    obtain ⟨hg, ha, hb'⟩ := mem_filter.mp hC
    by_cases hp : 2 ≤ (C ∩ (U ∩ V)).card
    · obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq hp
      exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨Q,
        mem_powersetCard.mpr ⟨hQ.trans inter_subset_right, hc⟩,
        mem_filter.mpr ⟨hg, insert_subset_iff.mpr ⟨ha, hQ.trans inter_subset_left⟩⟩⟩))
    · have hc := mem_good.mp hg
      have h₁ : 2 ≤ (C ∩ U).card := by
        unfold U
        rw [← erase_inter_comm, erase_eq_of_notMem hb']
        exact hc.2.1 X hx
      have h₂ : 2 ≤ (C ∩ V).card := by
        unfold V
        rw [← erase_inter_comm, erase_eq_of_notMem hb']
        exact hc.2.1 Y hy
      exact mem_union.mpr (.inr (mixed_trace hc.1.2 ha hau hav h₁ h₂ (by omega)))
  have hn := (card_le_card hs).trans ((card_union_le A D).trans (Nat.add_le_add hA hD))
  exact (Nat.add_le_add_right hn _).trans (mixed_saving m _ _ hm hd he)

end P94
