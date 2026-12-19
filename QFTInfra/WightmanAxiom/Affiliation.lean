module

public import QFTInfra.WightmanAxiom.JointField
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Local affiliation on the specified field domain

The graph is closed starting from the action on the given invariant
domain. Each operator in the commutant must preserve that closed graph.
This works for components that are not self-adjoint.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.WightmanAxiom

open QFTInfra.Foundation

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Label : Type*}

/-- The partial operator on the original Hilbert space, with exactly
the common domain of the joint field. -/
def JointField.letterOp (J : JointField d H Label) (a : JointField.Letter d Label) :
    H →ₗ.[ℂ] H :=
  ⟨J.domain, J.domain.subtype.comp (J.act a.1 a.2)⟩

variable [CompleteSpace H]

/-- Affiliation of the closure of a closable operator with a von Neumann
algebra, expressed by invariance of the graph under its commutant. -/
def IsAffiliated (A : H →ₗ.[ℂ] H) (M : VonNeumannAlgebra H) : Prop :=
  A.IsClosable ∧ ∀ B ∈ M.commutant, ∀ p ∈ A.closure.graph, (B p.1, B p.2) ∈ A.closure.graph

/-- Every smearing of the indicated component with compact support in
the given region is affiliated with the specified algebra. -/
def JointField.AffiliatedOn (J : JointField d H Label) (l : Label)
    (O : Set (Point d)) (M : VonNeumannAlgebra H) : Prop :=
  ∀ f : SchwartzMap (Point d) ℂ, HasCompactSupport ⇑f → tsupport ⇑f ⊆ O →
    IsAffiliated (J.letterOp (l, f)) M

end QFTInfra.WightmanAxiom
end
