module

public import QFTModel.Ising3D.StatisticalMechanics.Transfer.Definition

/-! Rigidity of finite-range charges for one periodic Ising slice. -/

@[expose] public section
namespace QFTModel.Ising3D.StatisticalMechanics.Transfer

/-- A sum of local operators intertwining a slice transfer with a nonzero
multiple of itself is scalar, and vanishes unless the multiplier is one. -/
theorem finite_transfer_rigidity {N r : ℕ} [NeZero N] {β h : ℝ} {q : ℂ} {Q : Op (Site N)}
    (hN : 4 * (r + 3) < N) (hβ : β ≠ 0) (hh : h ≠ 0) (hq : q ≠ 0)
    (hQ : LocalSum r Q) (hu : U β h * Q = q • (Q * U β h)) :
    (∃ c : ℂ, Q = c • 1) ∧ (q ≠ 1 → Q = 0) := by
  sorry

end QFTModel.Ising3D.StatisticalMechanics.Transfer
