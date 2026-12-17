module

public import Mathlib.Analysis.Complex.Basic

/-!
# Spacetime coordinates

Coordinate zero is time. A configuration is an ordered list of insertions.
The choice of Euclidean or Lorentzian metric comes later.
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

/-- A spacetime point with time indexed by 0 and d spatial coordinates. -/
abbrev Point (d : ℕ) : Type := Fin (d + 1) → ℝ
/-- The ordered configuration of n labelled insertion points. -/
abbrev Config (d n : ℕ) : Type := Fin n → Point d

/-- Complex coordinates for the same list of insertions. -/
abbrev ComplexConfig (d n : ℕ) : Type := Fin n → Fin (d + 1) → ℂ

end QFTInfra.Foundation
end
