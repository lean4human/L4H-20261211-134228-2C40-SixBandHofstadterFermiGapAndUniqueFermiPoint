import Mathlib

open Matrix

def wishpool_target_prop : Prop :=
  let radical : ℝ := -13 + 3 * Real.sqrt 33
  let dcr : ℝ :=
    (2 / 3) * (4 - 4 * Real.rpow 2 (2 / 3) / Real.rpow radical (1 / 3) +
      Real.rpow (2 * radical) (1 / 3))
  let upper (k₁ k₂ m : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    let d : ℝ := dcr + m
    let a (j : ℝ) : ℝ := -2 * Real.cos (k₁ - j * Real.pi / 3)
    let z : ℂ := Complex.exp (6 * Complex.I * (k₂ : ℂ))
    !![(((a 0 + d / 2) / 2 : ℝ) : ℂ), -1, 0, 0, 0, -z;
       0, ((a 1 / 2 : ℝ) : ℂ), -1, 0, 0, 0;
       0, 0, (((a 2 - d) / 2 : ℝ) : ℂ), -1, 0, 0;
       0, 0, 0, ((a 3 / 2 : ℝ) : ℂ), -1, 0;
       0, 0, 0, 0, (((a 4 + d / 2) / 2 : ℝ) : ℂ), -1;
       0, 0, 0, 0, 0, ((a 5 / 2 : ℝ) : ℂ)]
  let bloch (k₁ k₂ m : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    upper k₁ k₂ m + (upper k₁ k₂ m).conjTranspose
  let hermitian (k₁ k₂ m : ℝ) : (bloch k₁ k₂ m).IsHermitian := by
    change (upper k₁ k₂ m + (upper k₁ k₂ m).conjTranspose).conjTranspose =
      upper k₁ k₂ m + (upper k₁ k₂ m).conjTranspose
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    exact add_comm _ _
  let band (k₁ k₂ m : ℝ) (j : Fin 6) : ℝ :=
    (hermitian k₁ k₂ m).eigenvalues₀ j.rev
  let mu : ℝ := band (-Real.pi / 3) 0 0 1
  let inZone (k₁ k₂ : ℝ) : Prop :=
    -Real.pi < k₁ ∧ k₁ ≤ Real.pi ∧
      -Real.pi / 6 < k₂ ∧ k₂ ≤ Real.pi / 6
  band (-Real.pi / 3) 0 0 2 = mu ∧
    (∀ k₁ k₂ : ℝ, inZone k₁ k₂ →
      band k₁ k₂ 0 1 ≤ mu ∧ mu ≤ band k₁ k₂ 0 2 ∧
        (band k₁ k₂ 0 1 = mu ↔ k₁ = -Real.pi / 3 ∧ k₂ = 0) ∧
        (band k₁ k₂ 0 2 = mu ↔ k₁ = -Real.pi / 3 ∧ k₂ = 0)) ∧
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m : ℝ, -m₀ ≤ m → m ≤ m₀ → m ≠ 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ k₁ k₂ : ℝ, inZone k₁ k₂ →
        band k₁ k₂ m 1 ≤ mu - δ ∧ mu + δ ≤ band k₁ k₂ m 2
