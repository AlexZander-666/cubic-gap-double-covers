import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic

namespace P94
open Finset
abbrev Edge := Finset ℕ
abbrev Family := Finset Edge

def ground (F : Family) : Edge := F.biUnion id
def Allowed (k : ℕ) (F : Family) : Prop :=
  F.Nonempty ∧ (∀ E ∈ F, E.card = k) ∧
  ¬ ∃ A B : Edge, A ≠ B ∧ Disjoint A B ∧ F = {A, B}

def Covers (F : Family) (C : Edge) : Prop := ∀ E ∈ F, 2 ≤ (C ∩ E).card

def Minimal (F : Family) (C : Edge) : Prop :=
  Covers F C ∧ ∀ D : Edge, D ⊂ C → ∃ E ∈ F, (D ∩ E).card < 2

noncomputable def good (F : Family) : Family := by
  classical
  exact ((ground F).powersetCard 4).filter (Minimal F)

noncomputable def N (F : Family) : ℕ := (good F).card
def B (k : ℕ) := (k.choose 2)^2

theorem mem_good {F : Family} {C : Edge} :
    C ∈ good F ↔ (C ⊆ ground F ∧ C.card = 4) ∧ Minimal F C := by
  simp only [good, mem_filter, mem_powersetCard]

def Upper (k : ℕ) : Prop := ∀ F : Family, Allowed k F → N F + k.choose 3 ≤ B k
def Attain (k : ℕ) : Prop := ∃ F : Family, Allowed k F ∧ B (k-1) ≤ N F
def Target (k : ℕ) : Prop :=
  ∃ F : Family, Allowed k F ∧ (∀ G : Family, Allowed k G → N G ≤ N F) ∧
    N F + k.choose 3 ≤ B k ∧ B k ≤ N F + (k-1)^3 ∧
    k^3 ≤ 27 * (B k - N F) ∧ B k - N F ≤ k^3
end P94
