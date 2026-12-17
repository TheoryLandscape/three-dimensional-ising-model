# The three-dimensional Ising model

[Theorem in Lean](QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean) · [Proof repository](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean)

## The unique conformal scaling limit

Consider the zero-field nearest-neighbor ferromagnetic Ising model on the cubic lattice at its critical inverse temperature. For every infinite-volume critical free state, there is a deterministic normalization $Z(a)>0$ such that the magnetization field

$$
\Phi_a(f)=Z(a)\,a^3\sum_{x\in\mathbb Z^3}\sigma_x f(ax)
$$

converges as $a\downarrow 0$ in law on the space of tempered distributions and in all mixed moments of Schwartz tests. The same limiting field $\Phi$ has all of the following properties.

* Its Schwinger distributions satisfy the Osterwalder–Schrader reconstruction hypotheses. They determine a nonzero Wightman theory in $2+1$ dimensions. The Euclidean fourth cumulant is strictly negative for every quartet of nonzero nonnegative Schwartz tests, and the truncated Wightman four-point function is nonzero.
* The law is scale covariant. At distinct points the correlation functions are smooth and conformally covariant with scaling dimension $\Delta$. The field unit is fixed by $\langle\Phi(x)\Phi(y)\rangle=|x-y|^{-2\Delta}$.
* Choose any other deterministic positive normalization $w(a)$ and any sequence $a_j>0$ tending to zero. If the resulting fields converge weakly to a nonzero law, then $w(a_j)/Z(a_j)\to c$ for a unique $c>0$. That law is the law of $c\Phi$, its scaling dimension is $\Delta$, and its reconstructed $n$-point functions are $c^n W_n$.

The [Lean statement](QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean) is named `exists_unique_cft_limit`. Its only input is a [critical free state](QFTModel/Ising3D/Definition.lean). See the definitions of [field convergence and reconstruction](QFTModel/Ising3D/QuantumFieldTheory/Definition.lean), [non-Gaussianity](QFTModel/Ising3D/QuantumFieldTheory/Definition/NonGaussianField.lean), and [conformal covariance and classification](QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Definition.lean).

## Build the statement

With [elan](https://github.com/leanprover/elan) installed, run these commands in the repository root.

```sh
lake exe cache get
lake build
```

This repository contains the definitions and a single challenge. The `sorry` in `Challenge.lean` marks the proposition to be checked. The [proof](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/main/UniqueCFT/Comparator/Unique.lean) imports the definitions independently. Run the Lean comparator in the proof repository.

## Attribution

Parts of the axiomatic framework adapt definitions from [OSReconstruction](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697), copyright 2025 ModularPhysics Contributors. The source files retain their notices. See the [Apache 2.0 license](license/Apache-2.0.txt).
