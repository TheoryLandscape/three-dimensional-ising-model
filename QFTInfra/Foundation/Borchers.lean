module

public import QFTInfra.Foundation.TestFunction

/-!
# Finite Borchers sequences

Euclidean reflection positivity and relativistic positivity both use
finite sequences of joint tests. Each axiom specifies its own involution.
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

/-- A finitely supported sequence of Schwartz tests. -/
structure Borchers (d : ℕ) where
  /-- Test function at each particle number. -/
  funcs : (n : ℕ) → Test d n
  /-- Largest degree allowed to have a nonzero component. -/
  bound : ℕ
  bound_spec : ∀ n, bound < n → funcs n = 0

end QFTInfra.Foundation
end
