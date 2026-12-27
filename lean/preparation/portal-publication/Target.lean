import Mathlib

def blochDot (u v : Fin 3 → ℝ) : ℝ := ∑ k, u k * v k

def blochReference (i : Fin 6) : Fin 3 → ℝ :=
  ![![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1],
    ![0, 1, 1], ![0, 1, -1]] i

def blochSign (b : Bool) : ℝ := if b then 1 else -1

def blochSignedSum (ε : Fin 6 → Bool) (u : Fin 6 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => ∑ i, blochSign (ε i) * u i k

def wishpool_target_prop : Prop :=
  ∀ u : Fin 6 → Fin 3 → ℝ,
    (∀ i, blochDot (u i) (u i) = 1) →
    (∀ ε : Fin 6 → Bool,
      blochDot (blochSignedSum ε u) (blochSignedSum ε u) ≤ 10) →
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ)
      (π : Equiv.Perm (Fin 6)) (ε : Fin 6 → Bool),
      O.transpose * O = 1 ∧
      ∀ i, u i = (blochSign (ε i) / Real.sqrt 2) • O.mulVec (blochReference (π i))
