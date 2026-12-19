# Building the statements

Run the following commands from the repository root with elan installed. The toolchain selects Lean 4.37.0-rc1 and the manifest pins Mathlib.

```sh
lake exe cache get
lake build
```

The 27 declarations in `Challenge.lean` files use `sorry` as a placeholder. The [proof repository](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean) pins this package, imports its definitions and checks the corresponding proofs in `Verify.lean`.

The joint statement is `RealTime.exists_joint_stress_tensor` in `QFTModel/Ising3D/QuantumFieldTheory/StressEnergyTensor/RealTime/Challenge.lean`. The fields of `IsJointStressTheory` in `Joint.lean` describe its conclusions for one representation.
