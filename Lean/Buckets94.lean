import Extension94
namespace P94
open Finset

private theorem bucketBound {ι : Type} (m : ℕ) (F : Family) (hf : Allowed (m+1) F)
    (S : Family) (hS : S ⊆ good F) (I : Finset ι) (t : ι → Edge)
    (ht : ∀ i ∈ I, (t i).card = 3) (h : ∀ C ∈ S, ∃ i ∈ I, t i ⊆ C) :
    S.card ≤ m * I.card := by
  let f := fun i ↦ (good F).filter (fun C ↦ t i ⊆ C)
  have hs : S ⊆ I.biUnion f := by
    intro C hc
    obtain ⟨i,hi,hc'⟩ := h C hc
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hS hc,hc'⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _i ∈ I, m := by
      exact Finset.sum_le_sum fun i hi ↦ extensionBound m F hf _ (ht i hi)
    _ = m * I.card := by simp [Nat.mul_comm]

theorem oneEnd (m : ℕ) (F : Family) (hf : Allowed (m+1) F)
    (hn : NoCommon F) (a b : ℕ) (ht : Hits F {a,b}) :
    ((good F).filter fun C ↦ a ∈ C ∧ b ∉ C).card ≤ m * m.choose 2 := by
  obtain ⟨X,hx,ha⟩ := hn a
  have hb : b ∈ X := by
    obtain ⟨z,hz⟩ := ht X hx
    simp only [mem_inter,mem_insert,mem_singleton] at hz
    rcases hz with ⟨h,rfl|rfl⟩
    · contradiction
    · exact h
  let I := (X.erase b).powersetCard 2
  have hi : I.card = m.choose 2 := by
    simp [I,card_powersetCard,card_erase_of_mem hb,hf.2.1 X hx]
  rw [← hi]
  refine bucketBound m F hf _ (filter_subset _ _) I (fun Q ↦ insert a Q) ?_ ?_
  · intro Q hq
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hq
    have hna : a ∉ Q := fun h ↦ ha (mem_erase.mp (hs h)).2
    rw [card_insert_of_notMem hna,hc]
  · intro C hc
    obtain ⟨hg,hac,hbc⟩ := mem_filter.mp hc
    obtain ⟨Q,hs,hq⟩ := exists_subset_card_eq ((mem_good.mp hg).2.1 X hx)
    refine ⟨Q,mem_powersetCard.mpr ⟨?_,hq⟩,insert_subset hac (hs.trans inter_subset_left)⟩
    intro z hz
    obtain ⟨hzC,hzX⟩ := mem_inter.mp (hs hz)
    exact mem_erase.mpr ⟨fun e ↦ hbc (e ▸ hzC),hzX⟩

theorem bothEnds (m : ℕ) (F : Family) (hf : Allowed (m+1) F)
    (hn : NoCommon F) (a b : ℕ) (hab : a ≠ b) (ht : Hits F {a,b}) :
    ((good F).filter fun C ↦ a ∈ C ∧ b ∈ C).card ≤ m^2 := by
  obtain ⟨X,hx,ha⟩ := hn a
  have hb : b ∈ X := by
    obtain ⟨z,hz⟩ := ht X hx
    simp only [mem_inter,mem_insert,mem_singleton] at hz
    grind
  have hc : (X.erase b).card = m := by rw [card_erase_of_mem hb,hf.2.1 X hx]; omega
  rw [Nat.pow_two]
  refine (bucketBound m F hf _ (filter_subset _ _) (X.erase b)
    (fun x ↦ insert x {a,b}) ?_ ?_).trans (by rw [hc])
  · intro x h
    obtain ⟨hxb,hx'⟩ := mem_erase.mp h
    have hxa : x ≠ a := fun e ↦ ha (e ▸ hx')
    simp [hxa,hxb,hab]
  · intro C h
    obtain ⟨hg,hac,hbc⟩ := mem_filter.mp h
    have h2 := (mem_good.mp hg).2.1 X hx
    have h3 := card_erase_of_mem (mem_inter.mpr ⟨hbc,hb⟩ : b ∈ C ∩ X)
    obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < ((C ∩ X).erase b).card by omega)
    obtain ⟨hne,hx''⟩ := mem_erase.mp hx'
    obtain ⟨hxc,hxx⟩ := mem_inter.mp hx''
    exact ⟨x,mem_erase.mpr ⟨hne,hxx⟩,insert_subset hxc
      (insert_subset hac (singleton_subset_iff.mpr hbc))⟩
end P94

namespace P94
open Finset
theorem fourBuckets (F : Family) (a b : ℕ) :
    N F = (avoiding F {a,b}).card +
      ((good F).filter fun C ↦ a ∈ C ∧ b ∉ C).card +
      ((good F).filter fun C ↦ b ∈ C ∧ a ∉ C).card +
      ((good F).filter fun C ↦ a ∈ C ∧ b ∈ C).card := by
  have h0 : avoiding F {a,b} = ((good F).filter fun C ↦ a ∉ C).filter (fun C ↦ b ∉ C) := by
    ext C
    simp [avoiding,disjoint_insert_right,disjoint_singleton_right,and_assoc]
  have h1 := card_filter_add_card_filter_not (s := good F) (fun C ↦ a ∈ C)
  have h2 := card_filter_add_card_filter_not (s := (good F).filter fun C ↦ a ∈ C)
    (fun C ↦ b ∈ C)
  have h3 := card_filter_add_card_filter_not (s := (good F).filter fun C ↦ a ∉ C)
    (fun C ↦ b ∈ C)
  rw [h0,filter_filter]
  simp only [filter_filter] at h2 h3
  have eq : ((good F).filter fun C ↦ b ∈ C ∧ a ∉ C) =
      ((good F).filter fun C ↦ a ∉ C ∧ b ∈ C) := by simp only [and_comm]
  rw [eq]
  unfold N
  omega

theorem pairOfSaving
    (sel : ∀ m ≥ 2, ∀ F, Allowed (m+1) F → Intersecting F → NoCommon F →
      (∃ x y : ℕ, Hits F {x,y}) →
      ∃ a b : ℕ, a ≠ b ∧ Hits F {a,b} ∧
      ((good F).filter fun C ↦ a ∈ C ∧ b ∉ C).card + m.choose 2 ≤ m * m.choose 2) :
    PairSaving := by
  intro m hm F hf hi hn hp
  obtain ⟨a,b,hab,ht,hs⟩ := sel m hm F hf hi hn hp
  refine ⟨{a,b},by simp [hab],ht,?_⟩
  have h1 := bothEnds m F hf hn a b hab ht
  have h2 := oneEnd m F hf hn b a (by rw [pair_comm]; exact ht)
  rw [fourBuckets F a b]
  have h3 := budget m
  rw [Nat.mul_assoc 2] at h3
  omega
end P94
