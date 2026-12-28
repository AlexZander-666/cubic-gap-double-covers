import Reduction94
namespace P94
open Finset

theorem extensionBound (m : ℕ) (F : Family) (hf : Allowed (m+1) F)
    (T : Edge) (ht : T.card = 3) : ((good F).filter fun C ↦ T ⊆ C).card ≤ m := by
  let S := (good F).filter fun C ↦ T ⊆ C
  change S.card ≤ m
  rcases S.eq_empty_or_nonempty with h | ⟨W,hw⟩
  · simp [h]
  obtain ⟨hw',hs⟩ := mem_filter.mp hw
  have hwc := (mem_good.mp hw').1.2
  have hss : T ⊂ W := ⟨hs,fun he ↦ by have := card_le_card he; omega⟩
  obtain ⟨E,he,he'⟩ := (mem_good.mp hw').2.2 T hss
  rw [inter_comm] at he'
  have key : ∀ C ∈ S, (C \ T).card = 1 ∧ C \ T ⊆ E \ T ∧ 1 ≤ (E ∩ T).card := by
    intro C hc
    obtain ⟨hc',hsc⟩ := mem_filter.mp hc
    have hh := mem_good.mp hc'
    have ch : (C \ T).card = 1 := by rw [card_sdiff_of_subset hsc,hh.1.2,ht]
    have h1 := card_sdiff_add_card_inter (C ∩ E) T
    have h2 : (C ∩ E) ∩ T = E ∩ T := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨⟨hsc h.2,h.1⟩,h.2⟩⟩
    rw [h2] at h1
    have h3 : (C ∩ E) \ T ⊆ C \ T := fun _ h ↦
      mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
    have h4 := card_le_card h3
    have h5 := hh.2.1 E he
    refine ⟨ch,?_,by omega⟩
    rw [← eq_of_subset_of_card_le h3 (by omega)]
    exact fun _ h ↦ mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).2,(mem_sdiff.mp h).2⟩
  refine le_trans (b := ((E \ T).powersetCard 1).card) ?_ ?_
  · refine card_le_card_of_injOn (fun C : Edge ↦ C \ T) ?_ ?_
    · intro C hc
      exact mem_powersetCard.mpr ⟨(key C hc).2.1,(key C hc).1⟩
    · intro C hc D hd eq
      exact (sdiff_union_of_subset (mem_filter.mp hc).2).symm.trans
        ((congrArg (fun X : Edge ↦ X ∪ T) eq).trans (sdiff_union_of_subset (mem_filter.mp hd).2))
  · rw [card_powersetCard,Nat.choose_one_right]
    have h1 := card_sdiff_add_card_inter E T
    have h2 := (key W hw).2.2
    have h3 := hf.2.1 E he
    omega
end P94
