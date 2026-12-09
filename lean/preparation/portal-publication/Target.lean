import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval

open scoped Pointwise

/-- Ordinary sumset sizes of k-element subsets of the closed interval [0, N]. -/
def nathansonOrdinarySizeProfile (h k N : ℕ) : Finset ℕ :=
  ((Finset.Icc (0 : ℤ) (N : ℤ)).powersetCard k).image fun A => (h • A).card

/-- Count the endpoints below the published search limit whose profiles are incomplete. -/
def nathansonLeastOrdinaryBoundFormula (h k : ℕ) : ℕ :=
  if h = 1 ∨ k = 1 then
    k - 1
  else
    let U := 4 * (4 * h) ^ (k - 1) - 1
    let fullProfile := nathansonOrdinarySizeProfile h k U
    ((Finset.range U).filter fun j => nathansonOrdinarySizeProfile h k j ≠ fullProfile).card

/-- Every ordinary `h`-fold sumset size of a `k`-element integer set is
realized by some `k`-element set in the closed interval `[0, N]`. -/
def nathansonOrdinaryRealizationBound (h k N : ℕ) : Prop :=
  ∀ A : Finset ℤ, A.card = k →
    ∃ B : Finset ℤ, B.card = k ∧ B ⊆ Finset.Icc 0 (N : ℤ) ∧
      (h • B).card = (h • A).card

/-- The explicit formula gives the exact minimum in Nathanson's Problem 2. -/
def wishpool_target_prop : Prop :=
  ∀ h k : ℕ, 0 < h → 0 < k →
    nathansonOrdinaryRealizationBound h k (nathansonLeastOrdinaryBoundFormula h k) ∧
      ∀ N : ℕ, nathansonOrdinaryRealizationBound h k N →
        nathansonLeastOrdinaryBoundFormula h k ≤ N
