module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A vertex congruence for modular inversions

This is the statement side of the comparison. Solution.lean proves each declaration
independently and never imports this file.

Khan, Shparlinski and Yankov, arXiv:0711.4100, pp. 27–28, Conjecture 18.
The second and third statements are supplementary results from the note.
-/

@[expose] public section
namespace ModularHulls
open Filter Finset

/-- The number of positive divisors. -/
def tau (m : ℕ) : ℕ := m.divisors.card

/-- The graph of inversion on the reduced residues, embedded in the real plane. -/
def G (n : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ a * b % n = 1 ∧ z = ((a : ℝ), (b : ℝ))}

/-- The vertices, including the two endpoints when the hull is a segment. -/
def vertices (n : ℕ) : Set (ℝ × ℝ) :=
  (convexHull ℝ (G n)).extremePoints ℝ

/-- Number of vertices. -/
noncomputable def v (n : ℕ) : ℕ := (vertices n).ncard

/-- A modulus where the proposed congruence modulo four fails. -/
def exception (n : ℕ) : Prop :=
  2 ≤ n ∧ v n % 4 ≠ (2 * (tau (n - 1) - 1)) % 4

noncomputable instance : DecidablePred exception :=
  fun n => Classical.propDecidable (exception n)

/-- Theorem 1. The set of failures has natural density zero. -/
theorem conjecture18 :
    Tendsto (fun N : ℕ => (((range N).filter exception).card : ℝ) / N)
      atTop (nhds 0) := by
  sorry

/-- Proposition 4. The two residues vanish for shifted squares greater than two. -/
theorem shifted_square {n s : ℕ} (hn : 3 ≤ n) (hs : n = s * s + 1) :
    v n % 4 = 0 ∧ 2 * (tau (n - 1) - 1) % 4 = 0 := by
  sorry

/-- Proposition 5. An explicit exception to the congruence. -/
theorem explicit_exception : exception 294002 := by
  sorry

end ModularHulls
