module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Joint Schwartz tests

The coordinate seminorm Q and the finite supremum P of Schwartz seminorms
are defined before choosing any Euclidean or relativistic distributions.
-/

/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Adapted from xiyin137/OSreconstruction at cf0904e34a7c146a9f312f601e3707dca4a87697,
`os-reconstruction/verification/comparator/Definitions.lean`.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Foundation

/-- Complex Schwartz functions of all n insertion points. -/
abbrev Test (d n : ℕ) : Type := SchwartzMap (Config d n) ℂ

/-- OS II (2.1). Take the supremum over configurations and coordinate derivatives
of total order at most p, with the Euclidean weight (1 + |x|²)^(p/2). Coordinates
are indexed jointly by the insertion and the spacetime coordinate. -/
def growthSeminorm {d n : ℕ} (p : ℕ) (f : Test d n) : ℝ :=
  sSup {v | ∃ (x : Config d n) (k : ℕ), k ≤ p ∧
    ∃ dir : Fin k → Fin n × Fin (d + 1),
      v = Real.sqrt (1 + ∑ i, ∑ j, x i j ^ 2) ^ p *
        ‖iteratedFDeriv ℝ k (f : Config d n → ℂ) x
          (fun a => Pi.single (dir a).1 (Pi.single (dir a).2 1))‖}

/-- A family of complex functionals on joint tests, before imposing any axioms. -/
abbrev NPointFamily (d : ℕ) : Type := (n : ℕ) → Test d n → ℂ

/-- Supremum of the Schwartz seminorms with independent weight and
derivative orders between zero and r, including the order (0,0). -/
def schwartzBound {d n : ℕ} (r : ℕ) : Seminorm ℝ (Test d n) :=
  (Finset.Iic (r, r)).sup (schwartzSeminormFamily ℝ (Config d n) ℂ)

end QFTInfra.Foundation
end
