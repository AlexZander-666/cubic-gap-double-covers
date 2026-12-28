import Core94
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Count minimal four-point double covers when every pair misses some edge. -/

namespace P94
open Finset

/-- Every cover in a subfamily of the good covers has at least two incidences with E. -/
private theorem incidence {F S : Family} {E : Edge} {n : ℕ} (hS : S ⊆ good F)
    (hE : E ∈ F) (hn : ∀ x ∈ E, (S.filter (fun C ↦ x ∈ C)).card ≤ n) :
    S.card * 2 ≤ E.card * n := by
  refine card_mul_le_card_mul (fun (C : Edge) (x : ℕ) ↦ x ∈ C) ?_ hn
  intro C hC
  have hi : E.bipartiteAbove (fun (D : Edge) (x : ℕ) ↦ x ∈ D) C = C ∩ E := by
    ext x
    simp [bipartiteAbove, and_comm]
  rw [hi]
  exact (mem_good.mp (hS hC)).2.1 E hE

/-- Once x and y are specified, the remaining pair belongs to any edge missing both. -/
private theorem pairBound {F : Family} {x y : ℕ} {E : Edge} (hne : y ≠ x)
    (hE : E ∈ F) (hx : x ∉ E) (hy : y ∉ E) :
    (((good F).filter (fun C ↦ x ∈ C)).filter (fun C ↦ y ∈ C)).card ≤ E.card.choose 2 := by
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun C : Edge ↦ (C.erase x).erase y) ?_ ?_
  · intro C hC
    obtain ⟨h₁, hyC⟩ := mem_filter.mp hC
    obtain ⟨hg, hxC⟩ := mem_filter.mp h₁
    have hm := mem_good.mp hg
    have hc : ((C.erase x).erase y).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hyC⟩), card_erase_of_mem hxC, hm.1.2]
    have hs : C ∩ E ⊆ (C.erase x).erase y := by
      intro z hz
      obtain ⟨hzC, hzE⟩ := mem_inter.mp hz
      exact mem_erase.mpr ⟨fun e ↦ hy (e ▸ hzE), mem_erase.mpr ⟨fun e ↦ hx (e ▸ hzE), hzC⟩⟩
    have he := eq_of_subset_of_card_le hs (hc.le.trans (hm.2.1 E hE))
    exact mem_powersetCard.mpr ⟨he.symm.subset.trans inter_subset_right, hc⟩
  · intro C hC D hD he
    obtain ⟨h₁, hyC⟩ := mem_filter.mp hC
    obtain ⟨h₂, hyD⟩ := mem_filter.mp hD
    exact erase_injOn' x (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
      (erase_injOn' y (mem_erase.mpr ⟨hne, hyC⟩) (mem_erase.mpr ⟨hne, hyD⟩) he)

/-- Two successive incidence counts give a factor of four, including when there are no covers. -/
theorem tauCount (k : ℕ) (F : Family) (hf : Allowed k F)
    (h : ∀ x y : ℕ, ∃ E ∈ F, x ∉ E ∧ y ∉ E) : 4 * N F ≤ k^2 * k.choose 2 := by
  obtain ⟨A, hA⟩ := hf.1
  have h₁ : (good F).card * 2 ≤ A.card * (k * k.choose 2 / 2) := by
    refine incidence (Subset.refl _) hA ?_
    intro x _
    obtain ⟨H, hH, hxH, _⟩ := h x x
    have h₂ : ((good F).filter (fun C ↦ x ∈ C)).card * 2 ≤ H.card * k.choose 2 := by
      refine incidence (filter_subset _ _) hH ?_
      intro y hyH
      obtain ⟨J, hJ, hxJ, hyJ⟩ := h x y
      have hb := pairBound (show y ≠ x from fun e ↦ hxH (e ▸ hyH)) hJ hxJ hyJ
      rwa [hf.2.1 J hJ] at hb
    rw [hf.2.1 H hH] at h₂
    omega
  rw [hf.2.1 A hA] at h₁
  have h₃ := Nat.mul_le_mul_left k (show 2 * (k * k.choose 2 / 2) ≤ k * k.choose 2 by omega)
  rw [Nat.mul_left_comm, ← Nat.mul_assoc k k, ← Nat.pow_two] at h₃
  unfold N
  omega

end P94
