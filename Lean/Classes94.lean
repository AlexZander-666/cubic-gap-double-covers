import Reduction94
import Extension94

/-! Choosing one transversal pair and the saving from case B of §5.2. -/

namespace P94
open Finset

private theorem classArithmetic {m s t : ℕ} (hs : 0 < s) (ht : 0 < t) (h : s + t = m) :
    (s.choose 2 + t.choose 2) * m + m.choose 2 ≤ m * m.choose 2 := by
  have hst : m - 1 ≤ s * t := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [Nat.succ_mul, Nat.mul_succ]
    omega
  have hq := Nat.choose_succ_right_eq m 1
  rw [Nat.choose_one_right] at hq
  change m.choose 2 * 2 = m * (m - 1) at hq
  have hc := Nat.mul_le_mul_left m hst
  have hd : m.choose 2 = s.choose 2 + t.choose 2 + s * t := h ▸ choose_two_add s t
  rw [Nat.mul_comm _ m, hd, Nat.mul_add m _ (s * t)]
  omega

private def TwoMiss (F : Family) (x : ℕ) : Prop :=
  ∃ X ∈ F, ∃ Y ∈ F, x ∉ X ∧ x ∉ Y ∧ X ≠ Y

private theorem hitOfUnique {F : Family} {a b : ℕ} {D : Edge} (hd : D ∈ F)
    (ha : a ∉ D) (hb : b ∈ D) (h : ¬ TwoMiss F a) : Hits F {a,b} := by
  intro H hh
  by_cases haH : a ∈ H
  · exact ⟨a, mem_inter.mpr ⟨haH, by simp⟩⟩
  have he : D = H := by
    by_contra he
    exact h ⟨D, hd, H, hh, ha, haH, he⟩
  exact ⟨b, mem_inter.mpr ⟨he ▸ hb, by simp⟩⟩

/-- The edge witnessing failure of the triple misses both points of its pair.
It either equals E or misses no point of D outside E. -/
private theorem sameSide {F : Family} {a b : ℕ} {D E C : Edge}
    (hd : D ∈ F) (ha : a ∉ D) (he : E ∈ F)
    (hx : ¬ TwoMiss F a) (huniq : ∀ y ∈ D, ¬ TwoMiss F y)
    (hc : C ∈ good F) (hac : a ∈ C) (hbc : b ∉ C) :
    ∃ Q ∈ ((D.erase b ∩ E).powersetCard 2 ∪ (D.erase b \ E).powersetCard 2),
      insert a Q ⊆ C := by
  obtain ⟨⟨_, hc4⟩, hcov, hmin⟩ := mem_good.mp hc
  obtain ⟨Q, hq, hq2⟩ := exists_subset_card_eq (hcov D hd)
  have hqd : Q ⊆ D := hq.trans inter_subset_right
  have hqc : Q ⊆ C := hq.trans inter_subset_left
  have hqu : Q ⊆ D.erase b := subset_erase.mpr ⟨hqd, fun h ↦ hbc (hqc h)⟩
  have hs : insert a Q ⊆ C := insert_subset hac hqc
  have h3 : (insert a Q).card = 3 := by
    rw [card_insert_of_notMem (fun h ↦ ha (hqd h)), hq2]
  obtain ⟨H, hh, hbad⟩ := hmin _ ⟨hs, fun h ↦ by
    have := card_le_card h
    omega⟩
  have hne : D ≠ H := by
    rintro rfl
    have hhq : Q ⊆ insert a Q ∩ D := subset_inter (subset_insert _ _) hqd
    have := card_le_card hhq
    omega
  have hah : a ∈ H := by
    by_contra h
    exact hx ⟨D, hd, H, hh, ha, h, hne⟩
  have miss : ∀ y ∈ Q, y ∉ H := by
    intro y hy hyh
    have hay : a ≠ y := fun e ↦ ha (e.symm ▸ hqd hy)
    have h2 : 1 < (insert a Q ∩ H).card :=
      one_lt_card.mpr ⟨a, mem_inter.mpr ⟨mem_insert_self _ _, hah⟩,
        y, mem_inter.mpr ⟨mem_insert_of_mem hy, hyh⟩, hay⟩
    omega
  refine ⟨Q, mem_union.mpr ?_, hs⟩
  by_cases heq : H = E
  · subst H
    exact Or.inr (mem_powersetCard.mpr ⟨fun y hy ↦ mem_sdiff.mpr ⟨hqu hy, miss y hy⟩, hq2⟩)
  · left
    refine mem_powersetCard.mpr ⟨subset_inter hqu ?_, hq2⟩
    intro y hy
    by_contra h
    exact huniq y (hqd hy) ⟨H, hh, E, he, miss y hy, h, heq⟩

private theorem classBound {m a b : ℕ} {F : Family} {D E : Edge}
    (hf : Allowed (m+1) F) (hd : D ∈ F) (ha : a ∉ D) (hb : b ∈ D) (he : E ∈ F)
    (hx : ¬ TwoMiss F a) (huniq : ∀ y ∈ D, ¬ TwoMiss F y)
    (hs : (D.erase b ∩ E).Nonempty) (ht : (D.erase b \ E).Nonempty) :
    ((good F).filter fun C ↦ a ∈ C ∧ b ∉ C).card + m.choose 2 ≤ m * m.choose 2 := by
  let U := D.erase b
  let P := (U ∩ E).powersetCard 2 ∪ (U \ E).powersetCard 2
  let S := (good F).filter fun C ↦ a ∈ C ∧ b ∉ C
  have hcount : S.card * 1 ≤ P.card * m := by
    refine card_mul_le_card_mul (fun (C Q : Edge) ↦ insert a Q ⊆ C) ?_ ?_
    · intro C hc
      obtain ⟨hg, hac, hbc⟩ := mem_filter.mp hc
      obtain ⟨Q, hq, hsub⟩ := sameSide hd ha he hx huniq hg hac hbc
      exact card_pos.mpr ⟨Q, mem_filter.mpr ⟨hq, hsub⟩⟩
    · intro Q hq
      have hqu : Q ⊆ U ∧ Q.card = 2 := by
        rcases mem_union.mp hq with h | h
        · exact mem_powersetCard.mp (powersetCard_mono inter_subset_left h)
        · exact mem_powersetCard.mp (powersetCard_mono sdiff_subset h)
      have h3 : (insert a Q).card = 3 := by
        rw [card_insert_of_notMem (fun h ↦ ha (mem_of_mem_erase (hqu.1 h))), hqu.2]
      refine le_trans (card_le_card ?_) (extensionBound m F hf _ h3)
      intro C hc
      obtain ⟨hsC, hsub⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨(mem_filter.mp hsC).1, hsub⟩
  have hparts : (U ∩ E).card + (U \ E).card = m := by
    rw [card_inter_add_card_sdiff, show U = D.erase b from rfl,
      card_erase_of_mem hb, hf.2.1 D hd, Nat.add_sub_cancel]
  have hP : P.card ≤ (U ∩ E).card.choose 2 + (U \ E).card.choose 2 := by
    rw [← card_powersetCard, ← card_powersetCard]
    exact card_union_le _ _
  rw [Nat.mul_one] at hcount
  exact (Nat.add_le_add_right (hcount.trans (Nat.mul_le_mul_right m hP)) _).trans
    (classArithmetic (card_pos.mpr hs) (card_pos.mpr ht) hparts)

/-- Keep both classes nonempty after removing b, or orient the pair toward case A. -/
theorem selectPair (m : ℕ) (hm : 2 ≤ m) (F : Family) (hf : Allowed (m+1) F)
    (hi : Intersecting F) (hn : NoCommon F) (hp : ∃ x y : ℕ, Hits F {x,y}) :
    ∃ a b : ℕ, a ≠ b ∧ Hits F {a,b} ∧
      ((∃ X ∈ F, ∃ Y ∈ F, a ∉ X ∧ a ∉ Y ∧ X ≠ Y) ∨
       ((good F).filter fun C ↦ a ∈ C ∧ b ∉ C).card + m.choose 2 ≤ m * m.choose 2) := by
  obtain ⟨x, w, hp⟩ := hp
  obtain ⟨D, hd, hx⟩ := hn x
  by_cases h : TwoMiss F x
  · refine ⟨x, w, ?_, hp, Or.inl h⟩
    rintro rfl
    obtain ⟨v, hv⟩ := hp D hd
    obtain ⟨hvD, hvx⟩ := mem_inter.mp hv
    have hv' : v = x := by simpa using hvx
    exact hx (hv' ▸ hvD)
  by_cases hy : ∃ y ∈ D, TwoMiss F y
  · obtain ⟨y, hyD, hy⟩ := hy
    have hyx : y ≠ x := fun e ↦ hx (e ▸ hyD)
    refine ⟨y, x, hyx, ?_, Or.inl hy⟩
    rw [pair_comm]
    exact hitOfUnique hd hx hyD h
  have huniq : ∀ y ∈ D, ¬ TwoMiss F y := fun y hyD h' ↦ hy ⟨y, hyD, h'⟩
  have hD := hf.2.1 D hd
  obtain ⟨y, hyD⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨E, he, hyE⟩ := hn y
  obtain ⟨z, hz⟩ := hi D hd E he
  obtain ⟨hzD, hzE⟩ := mem_inter.mp hz
  have hlarge : ¬ D ⊆ ({y,z} : Edge) := by
    intro hs
    have hle := card_le_card hs
    have hyz : y ≠ z := fun e ↦ hyE (e.symm ▸ hzE)
    rw [card_pair hyz] at hle
    omega
  obtain ⟨b, hb, hb'⟩ := not_subset.mp hlarge
  simp only [mem_insert, mem_singleton, not_or] at hb'
  refine ⟨x, b, fun e ↦ hx (e.symm ▸ hb), hitOfUnique hd hx hb h, Or.inr ?_⟩
  exact classBound hf hd hx hb he h huniq
    ⟨z, mem_inter.mpr ⟨mem_erase.mpr ⟨Ne.symm hb'.2, hzD⟩, hzE⟩⟩
    ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hb'.1, hyD⟩, hyE⟩⟩

#print axioms selectPair

end P94
