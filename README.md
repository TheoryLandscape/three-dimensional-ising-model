# The three-dimensional Ising model

**We put both repositories together in a rush, so their architecture is currently a complete mess and will be refactored later.**

---

This repository states **29 theorems in Lean** about the zero-field nearest-neighbor Ising model on the cubic lattice at criticality. The [proof repository](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean) shares these definitions. The [joint stress theorem](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/main/StressTensor/IsingIII/Assembly/Main.lean#L47) starts with a critical free state and constructs the stress tensor on the vacuum Hilbert space of the limiting magnetization field.

[Stress tensor](#stress-tensor) · [Magnetization field](#magnetization-field) · [Lattice estimates](#statistical-mechanics) · [Unique CFT limit](#the-unique-conformal-scaling-limit) · [Build](#build-the-statement) · [Papers](#papers)

## Stress tensor

A fixed rule uses only spins in a $3\times3\times3$ block. Bond differences give the diagonal components and differences of products across a square give the off-diagonal components. Exactly one positive pair of [calibration constants](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Definition/Lattice.lean#L41) puts these components in the units fixed by the translation Ward identity.

The same stress tensor $T$ governs the leading angular difference of a close magnetic pair and the conformal Ward action. Its smeared products generate the complete spin-flip even sector. The tables below cover all 19 stress and related statements.

| Result | Lean statement |
| --- | --- |
| Lattice construction | [Stress tensor and contact convention](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Challenge.lean#L21) · [Moving insertion sites](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/MovingSite/Challenge.lean#L17) |
| Locality and uniqueness | [Real-time field on the original magnetic space and uniqueness up to a real multiple](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Challenge.lean#L16) |
| Conformal Ward identity | [Geometric action and flux for local fields](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Ward/Challenge.lean#L15) · [Flow on integrable observations](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/ConformalCharge/Observable/Flow/Challenge.lean#L15) |
| Magnetic operator product | [Uniform recovery of the stress from a pair of spins](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/OperatorProduct/Challenge.lean#L15) |
| Higher spin | [Vanishing of primary currents of integer spin at least three](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/PrimaryField/Challenge.lean#L15) |
| Spin reversal | [Generation of the full even subspace and of the even algebras of wedges and double cones](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Generation/Challenge.lean#L15) |
| Correlation data | [Two-point coefficient from lattice spins](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Challenge.lean#L33) · [Three-point decomposition](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/ThreePoint/Wick/Decomposition/Challenge.lean#L16) |

For an admissible local tensor of scaling dimension three, symmetry, tracelessness and conservation give uniqueness up to a real factor in the magnetic representation. [Matching the unit translation response](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/main/StressTensor/IsingIII/FieldIdentity/Normalization/Main.lean#L86) fixes that factor. At separated points, the two structures below are the Wick contractions of one free real scalar and one free Majorana field. The coefficients are unique and satisfy

$$
\langle TTT\rangle = n_B \langle TTT\rangle_B + n_F \langle TTT\rangle_F,
\qquad n_B+n_F=\frac{32\pi^2}{3}C_T .
$$

Here $C_T>0$ is the coefficient of the stress two-point function. The sum rule leaves one independent three-point parameter at fixed $C_T$.

### Lattice conservation and fluctuations

Exact conservation at every mesh is a stronger requirement than conservation in the continuum limit. There is also a distinction between reproducing mixed correlations and representing the stress by ordinary random variables. The following statements specify the test classes and ranges of the lattice rules.

| Question | Lean statement |
| --- | --- |
| Can an exactly conserved local lattice current generate relative translations? | [Finite transfer matrix](QFTModel/Ising3D/StatisticalMechanics/Transfer/Challenge.lean#L12) · [Conditional identity](QFTModel/Ising3D/StatisticalMechanics/LocalConservation/Challenge.lean#L12) · [Scaling obstruction](QFTModel/Ising3D/StatisticalMechanics/LocalConservation/Scaling/Challenge.lean#L15) |
| How does a smeared lattice stress fluctuate? | [Anti-concentration for every fixed rule in the stated class](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Covariance/Template/Challenge.lean#L16) · [Counterexample with a mesh-dependent rule](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Sparse/Challenge.lean#L17) |
| Can a random variable represent a local deformation? | [Continuum entropy obstruction](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Entropy/Challenge.lean#L16) · [Diverging lattice entropy cost](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Entropy/Challenge.lean#L28) · [Unbounded response on smooth cylinders](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Deformation/Variation/Challenge.lean#L17) |
| Can local magnetic observations detect a change of geometry? | [Mutual singularity under unequal stretches](QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/Probability/Deformation/Challenge.lean#L17) |

## Magnetization field

The [spin model](QFTModel/Ising3D/Definition.lean) fixes the critical free state and the lattice magnetization. Let $X_a(f)=z(a)a^3\sum_x \sigma_x f(ax)$ with arbitrary deterministic $z(a)>0$. A [scaling limit](QFTModel/Ising3D/QuantumFieldTheory/MagnetizationField/Definition.lean) includes convergence in law and in all mixed moments along a sequence $a_j\to 0$ of positive spacings. The limiting law $\mu$ is centered and nonzero. Its Schwinger distributions reconstruct the Wightman family $W$ in $2+1$ dimensions.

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

The [Lean statement](QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Challenge.lean#L16) is named `exists_unique_cft_limit`. Its only input is a [critical free state](QFTModel/Ising3D/Definition.lean). See the definitions of [field convergence and reconstruction](QFTModel/Ising3D/QuantumFieldTheory/Definition.lean), [non-Gaussianity](QFTModel/Ising3D/QuantumFieldTheory/Definition/NonGaussianField.lean), and [conformal covariance and classification](QFTModel/Ising3D/QuantumFieldTheory/ScaleAndConformalCovariance/Definition.lean).

## Build the statement

Install [elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) selects Lean 4.37.0-rc1 and the [manifest](lake-manifest.json) pins Mathlib. Run in the repository root.

```sh
lake exe cache get
lake build
```

Each `sorry` in a `Challenge.lean` file marks an independent statement. The [proof code](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean#build-and-check) imports only the definitions and proved results. Its [native check](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/main/Verify.lean) applies the proof of each theorem to its full statement type and examines the proof term and its axiom dependencies.

## Verification status

The [verification record](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean#verification-status) distinguishes native Lean checks from the [earlier Comparator run](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/f339630163792719524599b8a05268244be3bf3a/README.md#verification-status), which accepted the nine Ising I targets and returned no verdict on the unique CFT limit.

## Papers

* [Ising I. A Non-Gaussian Interacting Quantum Field Theory](publication/ising-i-non-gaussian-qft-v1.pdf) · [Statement labels on Hexagon](https://hexagonmath.org/2612.02172v1)
* [Ising II. The unique conformal scaling limit](publication/ising-ii-unique-cft-v1.pdf)

## Attribution

The code is distributed under the [Apache License 2.0](LICENSE) and the papers under [CC BY 4.0](publication/LICENSE). Parts of the [axiomatic framework](QFTInfra) adapt definitions from [OSReconstruction](https://github.com/xiyin137/OSreconstruction/tree/cf0904e34a7c146a9f312f601e3707dca4a87697), copyright 2025 ModularPhysics Contributors. The source files retain their notices.
