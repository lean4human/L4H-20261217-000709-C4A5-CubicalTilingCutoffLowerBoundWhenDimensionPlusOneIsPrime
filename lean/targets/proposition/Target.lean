import Mathlib

def erdos769ClosedCube {n : ℕ} (a : Fin n → ℝ) (s : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ j, a j ≤ x j ∧ x j ≤ a j + s}

def erdos769Admissible (n k : ℕ) : Prop :=
  ∃ (a : Fin k → Fin n → ℝ) (s : Fin k → ℝ),
    (∀ i, 0 < s i) ∧
    (⋃ i : Fin k, erdos769ClosedCube (a i) (s i)) =
      erdos769ClosedCube (fun _ => 0) 1 ∧
    ∀ i j : Fin k, i ≠ j →
      Disjoint (interior (erdos769ClosedCube (a i) (s i)))
        (interior (erdos769ClosedCube (a j) (s j)))

def erdos769IsCutoff (n c : ℕ) : Prop :=
  IsLeast {m : ℕ | ∀ k : ℕ, m ≤ k → erdos769Admissible n k} c

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n → Nat.Prime (n + 1) →
    ∃ c : ℕ, erdos769IsCutoff n c ∧ n ^ n < c
