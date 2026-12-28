import Core94
import Mathlib.Data.Finset.Max
namespace P94
open Finset

theorem minimal_iff {F : Family} {C : Edge} :
    Minimal F C ↔ Covers F C ∧ ∀ x ∈ C, ¬ Covers F (C.erase x) := by
  constructor
  · rintro ⟨h,hmin⟩
    refine ⟨h, fun x hx h' ↦ ?_⟩
    obtain ⟨E,he,hbad⟩ := hmin _ (erase_ssubset hx)
    exact (Nat.not_lt.mpr (h' E he)) hbad
  · rintro ⟨h,hmin⟩
    refine ⟨h, fun D hd ↦ ?_⟩
    obtain ⟨x,hx,hxd⟩ := not_subset.mp hd.2
    by_contra! hbad
    apply hmin x hx
    intro E he
    exact (hbad E he).trans (card_le_card (inter_subset_inter
      (subset_erase.mpr ⟨hd.1,hxd⟩) (Subset.refl E)))

theorem base : Upper 2 := by
  intro F hf
  have hsub : good F ⊆ {ground F} := by
    intro C hc
    obtain ⟨⟨hs,_⟩,h,_⟩ := mem_good.mp hc
    apply mem_singleton.mpr
    apply Subset.antisymm hs
    intro x hx
    obtain ⟨E,he,hx⟩ := mem_biUnion.mp hx
    have hEq : C ∩ E = E := eq_of_subset_of_card_le inter_subset_right
      ((hf.2.1 E he).le.trans (h E he))
    have hm : x ∈ C ∩ E := by rw [hEq]; exact hx
    exact (mem_inter.mp hm).1
  have hh := card_le_card hsub
  rw [card_singleton] at hh
  simpa [N,B] using hh

theorem exists_max {k : ℕ} (hu : Upper k) (ha : Attain k) :
    ∃ F, Allowed k F ∧ (∀ G, Allowed k G → N G ≤ N F) ∧ B (k-1) ≤ N F := by
  classical
  let S := (range (B k + 1)).filter (fun n ↦ ∃ F, Allowed k F ∧ N F = n)
  have mem : ∀ G, Allowed k G → N G ∈ S := by
    intro G h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_add_right _ _).trans (hu G h))), G,h,rfl⟩
  obtain ⟨A,hA,h'⟩ := ha
  have hn : S.Nonempty := ⟨_,mem A hA⟩
  obtain ⟨F,hF,heq⟩ := (mem_filter.mp (max'_mem S hn)).2
  have hh : ∀ G, Allowed k G → N G ≤ N F := by
    intro G hg
    rw [heq]
    exact le_max' S _ (mem G hg)
  exact ⟨F,hF,hh,h'.trans (hh A hA)⟩
end P94
