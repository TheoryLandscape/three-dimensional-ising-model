# The three-dimensional Ising model

**We put both repositories together in a rush, so their architecture is currently a complete mess and will be refactored later.**

This repository states ten theorems in Lean about the zero-field nearest-neighbor model on the cubic lattice at criticality. The [proof repository](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean) uses these same definitions.

| Topic | Statement | Proof |
| --- | --- | --- |
| [Magnetization field](#magnetization-field) | [A₁, A₁′, A₂, B₁, B₁′, B₂](QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean) | [Field limits](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/main/IsingI/Comparator/MagnetizationField.lean) |
| [Statistical mechanics](#statistical-mechanics) | [SM1, SM2, SM3](QFTModel/Ising3D/StatisticalMechanics/Challenge.lean) | [Lattice estimates](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/main/IsingI/Comparator/StatisticalMechanics.lean) |
| [Conformal covariance](#the-unique-conformal-scaling-limit) | [Unique CFT limit](QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean) | [Classification](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/main/UniqueCFT/Comparator/Unique.lean) |

The first two groups follow the statement section of [From the 3D Lattice Ising Model to the Ising CFT. I. A Non-Gaussian Interacting Quantum Field Theory](https://hexagonmath.org/2612.02172v1). The [spin model](QFTModel/Ising3D/Definition.lean) fixes the critical free state, the magnetization and the test functions. The [field definitions](QFTModel/Ising3D/QuantumFieldTheory/Definition.lean) specify convergence and Wightman reconstruction using the [axiomatic framework](QFTInfra).

## Magnetization field

Let $X_a(f)=z(a)a^3\sum_x \sigma_x f(ax)$ with arbitrary deterministic $z(a)>0$. A [scaling limit](QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Definition.lean) includes convergence in law and in all mixed moments along a sequence $a_j\to 0$ of positive spacings. The limiting law $\mu$ is centered and nonzero. Its Schwinger distributions reconstruct the Wightman family $W$ in $2+1$ dimensions.

| Quantifier | Scaling limit | Non-Gaussian scaling limit |
| --- | --- | --- |
| There exist a critical free state, sequence, normalization, law and reconstruction. | [A₁](QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L18) | [B₁](QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L46) |
| For each critical free state, choose one tuple $(a,z,\mu,W)$ before choosing any variance test $p$. | [A₁′](QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L25) | [B₁′](QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L53) |
| Every nonzero weak limit in the given units has the conclusion on the original sequence. | [A₂](QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L36) | [B₂](QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Challenge.lean#L64) |

For the primed statements, every nonzero nonnegative real Schwartz test $p$ has limiting standard deviation $v_\mu(p)>0$. Write $c=1/v_\mu(p)$. Variance normalization at $p$ gives the law of $c\Phi$ for $\Phi\sim\mu$ and the family $W^p_n=c^nW_n$ at every order.

The B statements add [three properties](QFTModel/Ising3D/QuantumFieldTheory/Definition/NonGaussianField.lean) of the same law and reconstruction. Some marginal is non-Gaussian, the Euclidean fourth cumulant is strictly negative for every quartet of nonzero nonnegative tests, and the truncated Wightman four-point distribution is nonzero.

## Statistical mechanics

| Statement | Conclusion for every critical free state |
| --- | --- |
| [SM1](QFTModel/Ising3D/StatisticalMechanics/Challenge.lean#L15) | The [bubble sum](QFTModel/Ising3D/StatisticalMechanics/Definition/Bubble.lean) $B_R$ is comparable to $\chi_R^2/R^3$ uniformly over integers $R\ge1$. |
| [SM2](QFTModel/Ising3D/StatisticalMechanics/Challenge.lean#L23) | For all four labeled sites, including coincidences, $-\kappa_4/2$ lies between $cP$ and $P$ for one $c>0$, where $P$ is the [least pairing product](QFTModel/Ising3D/StatisticalMechanics/Definition.lean). |
| [SM3](QFTModel/Ising3D/StatisticalMechanics/Challenge.lean#L32) | For each fixed quartet of nonzero nonnegative tests, some $c>0$ gives $0<c\prod_i Z_a(f_i)\le -\kappa_4$ at all sufficiently small positive spacings. Here $Z_a(f_i)$ is the standard deviation of the lattice magnetization at $f_i$. |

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

Each `sorry` in a `Challenge.lean` file marks a target for comparison. The proof modules import the definitions independently. See the [proof repository](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean#build-and-compare) for the three Comparator configurations.

## Verification status

Using Lean's default kernel on macOS without a sandbox, `lake comparator` accepted [all nine public Ising I targets](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean#verification-status). Kernel replay for the unique CFT limit ended without a verdict.

## Attribution

Parts of the axiomatic framework adapt definitions from [OSReconstruction](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697), copyright 2025 ModularPhysics Contributors. The source files retain their notices. See the [Apache 2.0 license](license/Apache-2.0.txt).
