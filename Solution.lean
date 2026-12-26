module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Positivity
public import Std

/-!
# A vertex congruence for modular inversions
Manas Agarwal, with assistance from OpenAI Codex. December 2026.

Khan, Shparlinski and Yankov, arXiv:0711.4100, Conjecture 18.
https://arxiv.org/pdf/0711.4100#page=27

Lean 4.35.0 and Mathlib v4.35.0. No proof placeholders are used.
Check with lake env lean Solution.lean in a matching Mathlib project.
-/

@[expose] public section

/-!
The exceptional congruence can occur only at a divisor of some x² + 1.
This file handles the arithmetic side, using Mathlib's positive divisors.
-/

namespace ModularHulls

def tau (m : ℕ) : ℕ := m.divisors.card

theorem tau_pos {m : ℕ} (hm : m ≠ 0) : 0 < tau m :=
  Finset.card_pos.mpr ⟨m, Nat.mem_divisors_self _ hm⟩

/-- If the number of divisors is odd, every prime exponent is even. -/
theorem square_of_odd_tau {m : ℕ} (hm : m ≠ 0) (h : tau m % 2 = 1) :
    ∃ x : ℕ, m = x * x := by
  change IsSquare m
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  by_cases hd : p ∣ m
  · have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hm⟩
    have hdv : m.factorization p + 1 ∣ tau m := by
      unfold tau
      rw [Nat.card_divisors hm]
      exact Finset.dvd_prod_of_mem (fun q => m.factorization q + 1) hmem
    have hodd := (Nat.odd_iff.mpr h).not_two_dvd_nat
    have hnot : ¬ 2 ∣ m.factorization p + 1 := fun e => hodd (dvd_trans e hdv)
    rw [even_iff_two_dvd]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact ⟨0, rfl⟩

/-- The right side of the conjecture is two except at shifted squares. -/
theorem rhs_two {n : ℕ} (hn : 3 ≤ n) (h : ¬ ∃ x : ℕ, n = x * x + 1) :
    2 * (tau (n-1) - 1) % 4 = 2 := by
  have hp : n - 1 ≠ 0 := by omega
  have ht := tau_pos hp
  have he : tau (n - 1) % 2 ≠ 1 := by
    intro hodd
    obtain ⟨x, hx⟩ := square_of_odd_tau hp hodd
    exact h ⟨x, by omega⟩
  omega

end ModularHulls

/-!
# Counting vertices of the modular inversion graph modulo four

We take the extreme points of the actual real convex hull. Transposition
and reflection across the other diagonal preserve that set. If no integer
has square congruent to minus one, then the latter diagonal is empty.
The two ends of the first diagonal are vertices. Every other vertex lies
in a four-element orbit.
-/


namespace ModularHulls

open Set

/-- The graph of inversion on the reduced residues, embedded in the real plane. -/
def G (n : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ a * b % n = 1 ∧ z = ((a : ℝ), (b : ℝ))}

/-- The vertices, including the two endpoints when the hull is a segment. -/
def vertices (n : ℕ) : Set (ℝ × ℝ) :=
  (convexHull ℝ (G n)).extremePoints ℝ

/-- Number of vertices. -/
noncomputable def v (n : ℕ) : ℕ := (vertices n).ncard

theorem vertices_finite (n : ℕ) : (vertices n).Finite := by
  have h : (G n).Finite := by
    refine (((Set.finite_lt_nat n).prod (Set.finite_lt_nat n)).image
      (fun z : ℕ × ℕ => ((z.1 : ℝ), (z.2 : ℝ)))).subset ?_
    rintro _ ⟨a, b, _, ha, _, hb, _, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  exact h.subset extremePoints_convexHull_subset

/-- An affine involution preserving the graph preserves every vertex. -/
private theorem affine_vertex {n : ℕ} {f : ℝ × ℝ → ℝ × ℝ}
    (inv : Function.Involutive f) (stable : MapsTo f (G n) (G n))
    (aff : ∀ x y : ℝ × ℝ, ∀ a b : ℝ, a + b = 1 →
      f (a • x + b • y) = a • f x + b • f y) :
    MapsTo f (vertices n) (vertices n) := by
  have fh : MapsTo f (convexHull ℝ (G n)) (convexHull ℝ (G n)) := by
    change convexHull ℝ (G n) ⊆ f ⁻¹' (convexHull ℝ (G n))
    apply convexHull_min
    · exact fun _ h => subset_convexHull ℝ _ (stable h)
    · intro x hx y hy a b ha hb hab
      change f (a • x + b • y) ∈ convexHull ℝ (G n)
      rw [aff x y a b hab]
      exact convex_convexHull ℝ _ hx hy ha hb hab
  intro z hz
  refine mem_extremePoints_iff_left.mpr ⟨fh hz.1, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, hxy⟩
  have heq : f x = z := by
    apply hz.2 (fh hx) (fh hy)
    exact ⟨a, b, ha, hb, hab, by rw [← aff x y a b hab, hxy, inv z]⟩
  exact inv.injective (by rw [heq, inv z])

theorem swap_vertex (n : ℕ) : MapsTo Prod.swap (vertices n) (vertices n) := by
  apply affine_vertex (fun _ => rfl)
  · rintro _ ⟨a, b, ha, han, hb, hbn, hab, rfl⟩
    exact ⟨b, a, hb, hbn, ha, han, by rw [Nat.mul_comm, hab], rfl⟩
  · intros
    rfl

private noncomputable def reflect (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (n - z.2, n - z.1)

private theorem reflect_inv (n : ℕ) : Function.Involutive (reflect n) := by
  intro z
  simp [reflect]

private theorem complement_product {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (n - b) * (n - a) ≡ a * b [MOD n] := by
  apply Nat.ModEq.add_right_cancel' ((n - b) * a)
  rw [← Nat.mul_add, Nat.sub_add_cancel ha.le,
      Nat.mul_comm a b, ← Nat.add_mul, Nat.add_sub_of_le hb.le]
  exact (Nat.dvd_mul_left n (n - b)).modEq_zero_nat.trans (Nat.dvd_mul_right n a).zero_modEq_nat

private theorem reflect_vertex (n : ℕ) :
    MapsTo (reflect n) (vertices n) (vertices n) := by
  apply affine_vertex (reflect_inv n)
  · rintro _ ⟨a, b, ha, han, hb, hbn, hab, rfl⟩
    refine ⟨n - b, n - a, by omega, by omega, by omega, by omega,
      Eq.trans (complement_product han hbn) hab, ?_⟩
    simp [reflect, Nat.cast_sub han.le, Nat.cast_sub hbn.le]
  · intro x y a b hab
    have scaled : (n : ℝ) * (a + b) = n * 1 := congrArg ((n : ℝ) * ·) hab
    apply Prod.ext
    · change (n : ℝ) - (a * x.2 + b * y.2) = a * (n - x.2) + b * (n - y.2)
      linarith only [scaled]
    · change (n : ℝ) - (a * x.1 + b * y.1) = a * (n - x.1) + b * (n - y.1)
      linarith only [scaled]

private theorem hull_lower {n : ℕ} {z : ℝ × ℝ} (h : z ∈ convexHull ℝ (G n)) :
    1 ≤ z.1 ∧ 1 ≤ z.2 := by
  have incl : G n ⊆ {z : ℝ × ℝ | 1 ≤ z.1 ∧ 1 ≤ z.2} := by
    rintro _ ⟨a, b, ha, _, hb, _, _, rfl⟩
    change 1 ≤ (a : ℝ) ∧ 1 ≤ (b : ℝ)
    exact ⟨by exact_mod_cast (show 1 ≤ a by omega), by exact_mod_cast (show 1 ≤ b by omega)⟩
  apply convexHull_min incl _ h
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  change 1 ≤ a * x.1 + b * y.1 ∧ 1 ≤ a * x.2 + b * y.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · linarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]

private theorem endpoint_vertex {n : ℕ} (hn : 3 ≤ n) : (1, 1) ∈ vertices n := by
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ (G n) ?_, ?_⟩
  · exact ⟨1, 1, by decide, by omega, by decide, by omega,
      Nat.mod_eq_of_lt (by omega), by simp⟩
  · rintro x hx y hy ⟨a, b, ha, hb, hab, hxy⟩
    have aux (s t : ℝ) (hs : 1 ≤ s) (ht : 1 ≤ t) (he : a*s + b*t = 1) : s = 1 := by
      by_contra hne
      have hlt : 1 < s := lt_of_le_of_ne hs (Ne.symm hne)
      linarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left ht hb.le]
    exact Prod.ext
      (aux _ _ (hull_lower hx).1 (hull_lower hy).1 (congrArg Prod.fst hxy))
      (aux _ _ (hull_lower hx).2 (hull_lower hy).2 (congrArg Prod.snd hxy))

private theorem diagonal {n : ℕ} (hn : 3 ≤ n) :
    {z ∈ vertices n | z.1 = z.2} = {(1, 1), ((n : ℝ)-1, (n : ℝ)-1)} := by
  have e := endpoint_vertex hn
  have e' : ((n : ℝ)-1, (n : ℝ)-1) ∈ vertices n := reflect_vertex n e
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  ext z
  constructor
  · rintro ⟨hz, he⟩
    have h1 := (hull_lower hz.1).1
    have h2 : 1 ≤ (n : ℝ) - z.1 := (hull_lower (reflect_vertex n hz).1).2
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inl (Prod.ext h.symm (he.symm.trans h.symm))
    rcases eq_or_lt_of_le h2 with h' | h'
    · have hh : z.1 = (n : ℝ) - 1 := by linarith
      exact Or.inr (Prod.ext hh (he.symm.trans hh))
    exfalso
    have den : (0 : ℝ) < n - 2 := by linarith
    have hs : z ∈ openSegment ℝ (1,1) ((n : ℝ)-1, (n : ℝ)-1) := by
      refine ⟨(n - 1 - z.1) / (n - 2), (z.1 - 1) / (n - 2),
        div_pos (by linarith) den, div_pos (by linarith) den, ?_, ?_⟩
      · field_simp
        ring
      · have hc : ((n : ℝ)-1-z.1)/(n-2) * 1 + (z.1-1)/(n-2) * (n-1) = z.1 := by
          field_simp
          ring
        exact Prod.ext hc (hc.trans he)
    have hbad : (1 : ℝ) = z.1 := congrArg Prod.fst (hz.2 e.1 e'.1 hs)
    exact h.ne hbad
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨e, rfl⟩
    · exact ⟨e', rfl⟩

private theorem avoid_axis {n : ℕ} (hno : ¬ ∃ x : ℕ, n ∣ x * x + 1)
    {z : ℝ × ℝ} (hz : z ∈ vertices n) : z.1 + z.2 ≠ n := by
  have hg : z ∈ G n := extremePoints_convexHull_subset hz
  obtain ⟨a, b, _, _, _, _, hab, rfl⟩ := hg
  intro hs
  change (a : ℝ) + (b : ℝ) = n at hs
  have he : a + b = n := by exact_mod_cast hs
  apply hno
  refine ⟨a, ?_⟩
  have hdiv := Nat.mod_add_div (a * b) n
  rw [hab] at hdiv
  have hmul : n ∣ a * a + a * b := by
    rw [← Nat.mul_add, he]
    exact Nat.dvd_mul_left _ _
  have hsub := Nat.dvd_sub hmul (Nat.dvd_mul_right n (a * b / n))
  have e : a * a + a * b - n * (a * b / n) = a * a + 1 := by omega
  rwa [e] at hsub

private theorem split_count {V : Set (ℝ × ℝ)} (hf : V.Finite)
    (P : ℝ × ℝ → Prop) (f : ℝ × ℝ → ℝ × ℝ)
    (hi : Function.Involutive f) (hs : MapsTo f V V)
    (hc : ∀ z ∈ V, P (f z) ↔ ¬ P z) :
    V.ncard = 2 * {z ∈ V | P z}.ncard := by
  let W := {z ∈ V | P z}
  have hw : W.Finite := hf.subset fun _ hz => hz.1
  have he : V = W ∪ f '' W := by
    ext z
    constructor
    · intro hz
      by_cases hp : P z
      · exact Or.inl ⟨hz, hp⟩
      · exact Or.inr ⟨f z, ⟨hs hz, (hc z hz).mpr hp⟩, hi z⟩
    · rintro (hz | ⟨w, hw', rfl⟩)
      · exact hz.1
      · exact hs hw'.1
  have hd : Disjoint W (f '' W) := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨w, hw', rfl⟩
    exact (hc w hw'.1).mp hz.2 hw'.2
  calc
    V.ncard = (W ∪ f '' W).ncard := congrArg Set.ncard he
    _ = W.ncard + W.ncard := by
      rw [Set.ncard_union_eq hd hw (hw.image f), Set.ncard_image_of_injective _ hi.injective]
    _ = _ := (two_mul W.ncard).symm

/-- Vertices on the anti-diagonal strictly above the first diagonal. -/
def axisVertices (n : ℕ) : Set (ℝ × ℝ) :=
  {z ∈ vertices n | z.1 < z.2 ∧ z.1 + z.2 = n}

/-- Count one representative for each orbit on the two axes. -/
theorem v_mod_axis {n : ℕ} (hn : 3 ≤ n) :
    v n % 4 = (2 + 2 * (axisVertices n).ncard) % 4 := by
  let D := {z ∈ vertices n | z.1 = z.2}
  let O := {z ∈ vertices n | z.1 ≠ z.2}
  let U := {z ∈ O | z.1 < z.2}
  have hf := vertices_finite n
  have hd : D.Finite := hf.subset (fun _ h => h.1)
  have ho : O.Finite := hf.subset (fun _ h => h.1)
  have hu : U.Finite := ho.subset (fun _ h => h.1)
  have hcard : D.ncard = 2 := by
    rw [show D = _ from diagonal hn, Set.ncard_pair]
    intro h
    have hx : (1 : ℝ) = n - 1 := congrArg Prod.fst h
    have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hoct : O.ncard = 2 * U.ncard := by
    apply split_count ho (fun z => z.1 < z.2) Prod.swap (fun _ => rfl)
    · exact fun _ h => ⟨swap_vertex n h.1, Ne.symm h.2⟩
    · intro z hz
      change z.2 < z.1 ↔ ¬ z.1 < z.2
      exact ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (le_of_not_gt h) hz.2.symm⟩
  let R := {z ∈ U | z.1 + z.2 ≠ n}
  have hr : R.Finite := hu.subset (fun _ h => h.1)
  have ha : (axisVertices n).Finite := hf.subset (fun _ h => h.1)
  have huct : R.ncard = 2 * {z ∈ R | z.1 + z.2 < n}.ncard := by
    apply split_count hr (fun z => z.1 + z.2 < n) (reflect n) (reflect_inv n)
    · intro z hz
      have h : (reflect n z).1 < (reflect n z).2 := sub_lt_sub_left hz.1.2 _
      refine ⟨⟨⟨reflect_vertex n hz.1.1.1, h.ne⟩, h⟩, ?_⟩
      change (n : ℝ) - z.2 + (n - z.1) ≠ n
      intro hh
      exact hz.2 (by linarith)
    · intro z hz
      change (n : ℝ) - z.2 + (n - z.1) < n ↔ ¬ z.1 + z.2 < n
      rw [not_lt]
      constructor
      · intro h
        linarith
      · intro h
        have hlt := lt_of_le_of_ne h hz.2.symm
        linarith
  have hU : U = axisVertices n ∪ R := by
    ext z
    constructor
    · intro h
      rcases eq_or_ne (z.1 + z.2) (n : ℝ) with h' | h'
      · exact Or.inl ⟨h.1.1, h.2, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (h | h)
      · exact ⟨⟨h.1, h.2.1.ne⟩, h.2.1⟩
      · exact h.1
  have hdis : Disjoint (axisVertices n) R := Set.disjoint_left.mpr
    (fun _ h h' => h'.2 h.2.2)
  have hdj : Disjoint D O := Set.disjoint_left.mpr (fun _ h h' => h'.2 h.2)
  have he : vertices n = D ∪ O := by
    ext z
    change z ∈ vertices n ↔ (z ∈ vertices n ∧ z.1 = z.2) ∨ (z ∈ vertices n ∧ z.1 ≠ z.2)
    exact ⟨fun h => (eq_or_ne z.1 z.2).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  unfold v
  rw [he, Set.ncard_union_eq hdj hd ho, hcard, hoct, hU, Set.ncard_union_eq hdis ha hr, huct]
  omega

/-- Excluding a square root of minus one forces two diagonal vertices
and a multiple of four other vertices. -/
theorem vertex_mod_four {n : ℕ} (hn : 3 ≤ n) (hno : ¬ ∃ x : ℕ, n ∣ x * x + 1) :
    v n % 4 = 2 := by
  have h : axisVertices n = ∅ := Set.eq_empty_of_forall_notMem
    (fun _ hz => avoid_axis hno hz.1 hz.2.2)
  rw [v_mod_axis hn, h, Set.ncard_empty]


end ModularHulls

/-!
# An elementary sieve for moduli admitting a square root of −1

For an odd modulus m, every reduced residue class contains a number congruent
to 3 modulo 4 in the first four blocks of length m. Such a number must have a
prime divisor p congruent to 3 modulo 4 with p not dividing m. Counting these
multiples gives a lower bound on the sum of the reciprocals of the new primes.
Adding them to the sieve strictly decreases the surviving proportion.

No prime number theorem, estimates for exponential sums, or Dirichlet theorem
on primes in arithmetic progressions are required.
-/


open Finset Filter

namespace ModularHulls

namespace Sieve

/-- Each integer congruent to 3 modulo 4 has a prime factor in the same class. -/
private theorem factor_three (n : ℕ) (h : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨n, hp, h, dvd_refl n⟩
    have hex : ∃ a b : ℕ, a < n ∧ b < n ∧ a * b = n := by
      by_contra hn
      exact hp (Nat.prime_iff_not_exists_mul_eq.mpr ⟨by omega, hn⟩)
    obtain ⟨a, b, ha, hb, he⟩ := hex
    have hd : a % 4 = 3 ∨ b % 4 = 3 := by
      rw [← he, Nat.mul_mod] at h
      have hor : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      rcases hor with hr | hr | hr | hr
      · rw [hr, zero_mul] at h
        omega
      · rw [hr, one_mul] at h
        omega
      · rw [hr] at h
        omega
      · exact Or.inl hr
    rcases hd with h1 | h2
    · obtain ⟨p, hpp, h3, hd⟩ := ih a ha h1
      exact ⟨p, hpp, h3, he ▸ dvd_mul_of_dvd_left hd b⟩
    · obtain ⟨p, hpp, h3, hd⟩ := ih b hb h2
      exact ⟨p, hpp, h3, he ▸ dvd_mul_of_dvd_right hd a⟩

/-- Choose the representative congruent to 3 modulo 4. -/
private theorem lift_three {m a : ℕ} (hm : m.Coprime 2) (ha : a < m) :
    ∃ i : ℕ, a + i * m < 4 * m ∧ (a + i * m) % 4 = 3 := by
  have hm' := Nat.odd_iff.mp (Nat.coprime_two_right.mp hm)
  suffices ∃ i : ℕ, i < 4 ∧ (a + i * m) % 4 = 3 by
    obtain ⟨i, hi, h⟩ := this
    have := Nat.mul_le_mul_right m (show i ≤ 3 by omega)
    exact ⟨i, by omega, h⟩
  rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h | h
  · refine ⟨3 - a % 4, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mul_mod, h, Nat.mul_one]
    omega
  · refine ⟨(a + 1) % 4, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mul_mod, h]
    omega

private def fresh (m : ℕ) : Finset ℕ :=
  (range (4 * m)).filter (fun p => p.Prime ∧ p % 4 = 3 ∧ ¬p ∣ m)

private theorem fresh_spec {m p : ℕ} (hp : p ∈ fresh m) :
    p.Prime ∧ p % 4 = 3 ∧ ¬p ∣ m :=
  (mem_filter.mp hp).2

/-- Count multiples in 1,...,4m, then reduce them modulo m to cover the units. -/
private theorem cover_units (m : ℕ) (hm : m.Coprime 2) :
    m.totient ≤ ∑ p ∈ fresh m, (4 * m) / p := by
  let block (p : ℕ) := ((Ioc 0 (4 * m)).filter (fun k => p ∣ k)).image (fun k => k % m)
  have hsub : (range m).filter (fun a => m.Coprime a) ⊆ (fresh m).biUnion block := by
    intro a ha
    obtain ⟨ha₀, hc⟩ := mem_filter.mp ha
    have ha' := mem_range.mp ha₀
    obtain ⟨i, hi, hi'⟩ := lift_three hm ha'
    obtain ⟨p, hp, hp', hd⟩ := factor_three _ hi'
    have hy : 0 < a + i * m := by omega
    have hcop : m.Coprime (a + i * m) := (Nat.coprime_add_mul_right_right _ _ _).mpr hc
    have hnd : ¬p ∣ m := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hd hcop
    have hpm : p ∈ fresh m := mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd hy hd).trans_lt hi), hp, hp', hnd⟩
    exact mem_biUnion.mpr ⟨p, hpm, mem_image.mpr ⟨a + i * m,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy, hi.le⟩, hd⟩,
      by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha']⟩⟩
  rw [Nat.totient_eq_card_coprime]
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro p _
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  exact card_image_le

/-- The moduli used for sieving are odd and coprime to every integer of interest. -/
private def Good (m : ℕ) : Prop :=
  m.Coprime 2 ∧ ∀ n x : ℕ, n ∣ x * x + 1 → m.Coprime n

private theorem Good.pos {m : ℕ} (hg : Good m) : 0 < m := by
  have := Nat.odd_iff.mp (Nat.coprime_two_right.mp hg.1)
  omega

private theorem extend {m : ℕ} (hg : Good m) :
    Good ((∏ p ∈ fresh m, p) * m) := by
  constructor
  · refine Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_prod_left_iff.mpr ?_, hg.1⟩
    intro p hp
    have h := (fresh_spec hp).2.1
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  · intro n x hx
    refine Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_prod_left_iff.mpr ?_, hg.2 n x hx⟩
    intro p hp
    obtain ⟨hpp, h3, _⟩ := fresh_spec hp
    have : Fact p.Prime := ⟨hpp⟩
    refine hpp.coprime_iff_not_dvd.mpr fun hpn => ?_
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_trans hpn hx)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hz
    have hs : (x : ZMod p) ^ 2 = -1 := by
      rw [pow_two]
      exact eq_neg_of_add_eq_zero_left hz
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs h3

private noncomputable def ratio (m : ℕ) : ℝ := (m.totient : ℝ) / m

private theorem reciprocal_lower {m : ℕ} (hg : Good m) :
    ratio m ≤ 4 * ∑ p ∈ fresh m, (1 : ℝ) / p := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hg.pos
  apply (div_le_iff₀ hpos).mpr
  calc
    (m.totient : ℝ) ≤ ((∑ p ∈ fresh m, (4 * m) / p : ℕ) : ℝ) := by
      exact_mod_cast cover_units m hg.1
    _ ≤ ∑ p ∈ fresh m, (((4 * m : ℕ) : ℝ) / p) := by
      rw [Nat.cast_sum]
      exact sum_le_sum (fun _ _ => Nat.cast_div_le)
    _ = _ := by
      push_cast
      rw [mul_sum, sum_mul]
      exact sum_congr rfl (fun p _ => by ring)

private theorem ratio_step (m : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬p ∣ m) :
    ratio ((∏ p ∈ s, p) * m) * (1 + ∑ p ∈ s, (1 : ℝ) / p) ≤ ratio m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hpp, hpm⟩ := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime ∧ ¬q ∣ m := fun q hq => hs q (mem_insert_of_mem hq)
    let A := (∏ q ∈ s, q) * m
    have hc : p.Coprime A := by
      refine Nat.coprime_mul_iff_right.mpr
        ⟨Nat.coprime_prod_right_iff.mpr ?_, hpp.coprime_iff_not_dvd.mpr hpm⟩
      intro q hq
      exact (Nat.coprime_primes hpp (hs' q hq).1).mpr (fun h => hp (h ▸ hq))
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
    have hr : ratio (p * A) = ratio A * (((p : ℝ) - 1) / p) := by
      unfold ratio
      rw [Nat.totient_mul hc, Nat.totient_prime hpp, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hpp.one_le, Nat.cast_one]
      ring
    rw [prod_insert hp, sum_insert hp, mul_assoc, hr, mul_assoc]
    apply le_trans _ (ih hs')
    have hr0 : 0 ≤ ratio A := by unfold ratio; positivity
    apply mul_le_mul_of_nonneg_left _ hr0
    have hs0 : 0 ≤ ∑ q ∈ s, (1 : ℝ) / q := by positivity
    field_simp
    nlinarith

/-- No positive lower bound on the proportions of surviving residue classes
can persist. Otherwise every extension would reduce the ratio by a fixed amount. -/
private theorem small_ratio (ε : ℝ) (he : 0 < ε) :
    ∃ m, Good m ∧ ratio m < ε := by
  by_contra h
  have low : ∀ m, Good m → ε ≤ ratio m :=
    fun m hm => le_of_not_gt (fun hl => h ⟨m, hm, hl⟩)
  have iterate (k : ℕ) : ∃ m, Good m ∧ ratio m + (k : ℝ) * (ε^2 / 4) ≤ 1 := by
    induction k with
    | zero =>
      refine ⟨1, ⟨by decide, fun _ _ _ => Nat.coprime_one_left _⟩, ?_⟩
      simp [ratio]
    | succ k ih =>
      obtain ⟨m, hg, hbound⟩ := ih
      refine ⟨_, extend hg, ?_⟩
      have step := ratio_step m (fresh m) (fun p hp =>
        ⟨(fresh_spec hp).1, (fresh_spec hp).2.2⟩)
      have lb : ε / 4 ≤ ∑ p ∈ fresh m, (1 : ℝ) / p := by
        linarith [low m hg, reciprocal_lower hg]
      have hprod := mul_le_mul (low _ (extend hg)) lb (by positivity)
        (he.le.trans (low _ (extend hg)))
      rw [Nat.cast_succ]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ε^2 / 4))
  obtain ⟨m, hg, hbound⟩ := iterate k
  have := (div_lt_iff₀ (by positivity : 0 < ε^2 / 4)).mp hk
  linarith [low m hg]

private theorem range_bound (bad : ℕ → Prop) [DecidablePred bad]
    (cover : ∀ n, bad n → ∃ x : ℕ, n ∣ x * x + 1)
    {m N : ℕ} (hg : Good m) (hN : m ≤ N) :
    (((range N).filter bad).card : ℝ) / N ≤ 2 * ratio m := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast hg.pos
  have hn : 0 < (N : ℝ) := by exact_mod_cast hg.pos.trans_le hN
  have hsub : (range N).filter bad ⊆ (Ico 0 (0 + N)).filter (fun a => m.Coprime a) := by
    intro n hn'
    obtain ⟨hmem, hb⟩ := mem_filter.mp hn'
    obtain ⟨x, hx⟩ := cover n hb
    exact mem_filter.mpr ⟨by simpa only [Nat.zero_add, range_eq_Ico] using hmem,
      hg.2 n x hx⟩
  have hcard := (card_le_card hsub).trans (Nat.Ico_filter_coprime_le 0 N hg.pos.ne')
  have hdiv : (1 : ℝ) ≤ N / (m : ℝ) := by
    apply (le_div_iff₀ hm).mpr
    rw [one_mul]
    exact_mod_cast hN
  apply (div_le_iff₀ hn).mpr
  calc
    (((range N).filter bad).card : ℝ) ≤ ((m.totient * (N / m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    _ ≤ (m.totient : ℝ) * (N / (m : ℝ) + N / (m : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le hdiv) (by positivity)
    _ = _ := by unfold ratio; ring

end Sieve

open Sieve

/-- Any family of divisors of values of x² + 1 has natural density zero. -/
theorem density_zero (bad : ℕ → Prop) [DecidablePred bad]
    (cover : ∀ n, bad n → ∃ x : ℕ, n ∣ x * x + 1) :
    Tendsto (fun N : ℕ => (((range N).filter bad).card : ℝ) / N) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact Eventually.of_forall fun N => ha.trans_le (by positivity)
  · obtain ⟨m, hg, hm⟩ := small_ratio (b / 2) (by positivity)
    exact eventually_atTop.2 ⟨m, fun N hN =>
      (range_bound bad cover hg hN).trans_lt (by linarith)⟩

end ModularHulls

/-!
Khan, Shparlinski and Yankov, "On the Convex Closure of the Graph of
Modular Inversions", arXiv:0711.4100, Conjecture 18. The variable n starts
at 2 as in the paper. Counts are over the half-open interval [0, N).
-/

namespace ModularHulls
open Filter Finset

/-- A modulus where the proposed congruence modulo four fails. -/
def exception (n : ℕ) : Prop :=
  2 ≤ n ∧ v n % 4 ≠ (2 * (tau (n - 1) - 1)) % 4

noncomputable instance : DecidablePred exception :=
  fun n => Classical.propDecidable (exception n)

/-- The geometric and arithmetic possibilities have a common necessary condition. -/
theorem exception_dvd (n : ℕ) (h : exception n) : ∃ x : ℕ, n ∣ x * x + 1 := by
  obtain ⟨hn, hne⟩ := h
  by_cases h2 : n = 2
  · subst n
    exact ⟨1, by decide⟩
  have hn' : 3 ≤ n := by omega
  by_contra hno
  have hsq : ¬ ∃ x : ℕ, n = x * x + 1 := by
    rintro ⟨x, hx⟩
    exact hno ⟨x, hx ▸ dvd_rfl⟩
  exact hne ((vertex_mod_four hn' hno).trans (rhs_two hn' hsq).symm)

/-- The exceptional set has natural density zero, unconditionally. -/
theorem conjecture18 :
    Tendsto (fun N : ℕ => (((range N).filter exception).card : ℝ) / N)
      atTop (nhds 0) :=
  density_zero exception exception_dvd


end ModularHulls

/-!
A finite certificate for the unique maximizer of b-a at n = 294002.
The proof uses ordinary kernel reduction, without a native evaluation axiom.
It makes no assumptions about hulls or asymptotic estimates.
-/

namespace ModularHulls

private def checkPair (x j : Nat) : Bool :=
  let m := 294002 * j - 1
  decide (0 < x ∧ 0 < j ∧ m % x = 0 ∧ x + m / x ≤ 3910 →
    x = 1955 ∧ m / x = 1955)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem table :
    (List.range 1956).all (fun x => (List.range 27).all (checkPair x)) = true := by
  decide +kernel

private theorem ordered {x y : Nat} (hx : 0 < x) (hle : x ≤ y)
    (hs : x + y ≤ 3910) (hd : 294002 ∣ x * y + 1) :
    x = 1955 ∧ y = 1955 := by
  obtain ⟨j, hj⟩ := hd
  have hprod := Nat.mul_le_mul (show x ≤ 1955 by omega) (show y ≤ 3910 by omega)
  have h1 := List.all_eq_true.mp table x (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (by omega))
  unfold checkPair at h2
  dsimp only at h2
  have he : 294002 * j - 1 = x * y := by omega
  have hdiv := Nat.div_eq_of_eq_mul_right hx he
  have hmod : (294002 * j - 1) % x = 0 := by
    rw [he]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
  have out := (of_decide_eq_true h2) ⟨hx, by omega, hmod, by omega⟩
  omega

theorem short_pair {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (hs : x + y ≤ 3910) (hd : 294002 ∣ x * y + 1) :
    x = 1955 ∧ y = 1955 := by
  rcases Nat.le_total x y with h | h
  · exact ordered hx h hs hd
  · rw [Nat.mul_comm] at hd
    exact (ordered hy h (by omega) hd).symm

theorem unique_maximizer :
    1955 * 292047 % 294002 = 1 ∧ 292047 - 1955 = 290092 ∧
    ∀ a b : Nat, 0 < a → b < 294002 → a * b % 294002 = 1 →
      290092 ≤ b - a → a = 1955 ∧ b = 292047 := by
  refine ⟨by decide, by decide, ?_⟩
  intro a b ha hb hab hbig
  have hq := Nat.mod_add_div (a * b) 294002
  rw [hab] at hq
  have e : a * (294002 - b) + 1 = a * 294002 - 294002 * (a * b / 294002) := by
    have hle := Nat.mul_le_mul_left a (Nat.le_of_lt hb)
    rw [Nat.mul_sub]
    omega
  have hd : 294002 ∣ a * (294002 - b) + 1 := by
    rw [e]
    exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
  have hp := short_pair ha (show 0 < 294002 - b by omega) (by omega) hd
  omega

theorem not_shifted_square (t : Nat) : t * t ≠ 294001 := by
  by_cases h : t ≤ 542
  · have := Nat.mul_self_le_mul_self h
    omega
  · have := Nat.mul_self_le_mul_self (show 543 ≤ t by omega)
    omega


end ModularHulls

/-!
# An exceptional modulus and the shifted-square family

A unique maximizer of the difference of coordinates is a vertex. When
it lies on the anti-diagonal this determines the residue of the vertex
count modulo four. Here we apply this both to the numerical certificate
and to the elementary family of shifted squares.
-/


namespace ModularHulls

open Set

private def cap (p : ℝ × ℝ) := {x : ℝ × ℝ | x.2 - x.1 < p.2 - p.1 ∨ x = p}

private theorem cap_le {p x : ℝ × ℝ} (hx : x ∈ cap p) :
    x.2 - x.1 ≤ p.2 - p.1 := by
  rcases hx with h | rfl
  · exact h.le
  · exact le_rfl

private theorem cap_convex (p : ℝ × ℝ) : Convex ℝ (cap p) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with h | ha
  · have hb1 : b = 1 := by linarith
    simpa [← h, hb1] using hy
  rcases hb.eq_or_lt with h | hb
  · have ha1 : a = 1 := by linarith
    simpa [← h, ha1] using hx
  have hscaled : (a + b) * (p.2 - p.1) = p.2 - p.1 := by rw [hab, one_mul]
  have hy' := cap_le hy
  rcases hx with hx | hx
  · left
    change a * x.2 + b * y.2 - (a * x.1 + b * y.1) < p.2 - p.1
    linarith only [hscaled, mul_lt_mul_of_pos_left hx ha, mul_le_mul_of_nonneg_left hy' hb.le]
  · subst x
    rcases hy with hy | hy
    · left
      change a * p.2 + b * y.2 - (a * p.1 + b * y.1) < p.2 - p.1
      linarith only [hscaled, mul_lt_mul_of_pos_left hy hb]
    · right
      rw [hy, ← add_smul, hab, one_smul]

private theorem cap_vertex {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ G n)
    (hc : convexHull ℝ (G n) ⊆ cap p) : p ∈ vertices n := by
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ hp, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, he⟩
  rcases hc hx with hx' | hx'
  · have he1 : a*x.1 + b*y.1 = p.1 := congrArg Prod.fst he
    have he2 : a*x.2 + b*y.2 = p.2 := congrArg Prod.snd he
    have hscaled : (a + b) * (p.2 - p.1) = p.2 - p.1 := by rw [hab, one_mul]
    exfalso
    linarith only [hscaled, he1, he2, mul_lt_mul_of_pos_left hx' ha,
      mul_le_mul_of_nonneg_left (cap_le (hc hy)) hb.le]
  · exact hx'

private theorem below_tip {n : ℕ} {p z : ℝ × ℝ} (hp : p ∈ vertices n) (hup : p.1 < p.2)
    (hs : p.1 + p.2 = n) (hz : z ∈ axisVertices n) (hle : z.2 - z.1 < p.2 - p.1) : False := by
  obtain ⟨hzv, hzu, hzs⟩ := hz
  have hden := sub_pos.mpr hup
  have hl : p.1 < z.1 := by linarith
  have hh : z.1 < p.2 := by linarith
  have hseg : z ∈ openSegment ℝ p p.swap := by
    refine ⟨(p.2 - z.1)/(p.2 - p.1), (z.1 - p.1)/(p.2 - p.1),
      div_pos (sub_pos.mpr hh) hden, div_pos (sub_pos.mpr hl) hden, ?_, ?_⟩
    · field_simp
      ring
    · apply Prod.ext
      · change (p.2-z.1)/(p.2-p.1)*p.1 + (z.1-p.1)/(p.2-p.1)*p.2 = z.1
        field_simp
        ring
      · change (p.2-z.1)/(p.2-p.1)*p.2 + (z.1-p.1)/(p.2-p.1)*p.1 = z.2
        rw [show z.2 = p.1+p.2-z.1 by linarith]
        field_simp
        ring
  exact hl.ne (congrArg Prod.fst (hzv.2 hp.1 (swap_vertex n hp).1 hseg))

/-- A unique maximizing point above the diagonal on the other axis
forces the number of vertices to be divisible by four. -/
theorem axis_maximizer {n p q : ℕ} (hn : 3 ≤ n) (hpos : 0 < p) (hup : p < q)
    (hs : p + q = n) (hpoint : p * q % n = 1)
    (hmax : ∀ a b : ℕ, 0 < a → b < n → a * b % n = 1 →
      q - p ≤ b - a → a = p ∧ b = q) : v n % 4 = 0 := by
  let P : ℝ × ℝ := ((p : ℝ), (q : ℝ))
  have hp : P ∈ G n := ⟨p, q, hpos, by omega, by omega, by omega, hpoint, rfl⟩
  have hu : P.1 < P.2 := by
    change (p : ℝ) < q
    exact_mod_cast hup
  have he : P.1 + P.2 = n := by
    change (p : ℝ) + q = n
    exact_mod_cast hs
  have hc : convexHull ℝ (G n) ⊆ cap P := by
    refine convexHull_min ?_ (cap_convex P)
    rintro _ ⟨a, b, ha, _, _, hb, hab, rfl⟩
    by_cases h : q - p ≤ b - a
    · obtain ⟨rfl, rfl⟩ := hmax a b ha hb hab h
      exact Or.inr rfl
    · left
      change (b : ℝ) - a < (q : ℝ) - p
      have hsum : (b : ℝ) + p < (q : ℝ) + a := by
        exact_mod_cast (show b + p < q + a by omega)
      linarith
  have hv := cap_vertex hp hc
  have hsingle : axisVertices n = {P} := by
    ext z
    constructor
    · intro hz
      rcases hc hz.1.1 with h | h
      · exact (below_tip hv hu he hz h).elim
      · exact h
    · rintro rfl
      exact ⟨hv, hu, he⟩
  rw [v_mod_axis hn, hsingle, Set.ncard_singleton]

/-- The certificate proves that the hull at 294002 has a multiple of four vertices. -/
theorem vertex_example : v 294002 % 4 = 0 :=
  axis_maximizer (p := 1955) (q := 292047) (by decide) (by decide) (by decide)
    (by decide) unique_maximizer.1 unique_maximizer.2.2

private theorem equal_factors {a b s : ℕ} (hmul : s*s ≤ a*b)
    (hsum : a+b ≤ 2*s) : a = b := by
  have hsq := Nat.mul_self_le_mul_self hsum
  have hsq' : ((a : ℤ) + b) * (a + b) ≤ (2 * (s : ℤ)) * (2 * s) := by
    exact_mod_cast hsq
  have hmul' : (s : ℤ) * s ≤ (a : ℤ) * b := by exact_mod_cast hmul
  by_contra hne
  have hd : (a : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  linarith only [hsq', hmul', sq_pos_of_ne_zero hd]

/-- Every modulus one greater than a square, from 3 onwards, gives
a multiple of four vertices. -/
theorem vertex_shifted_square {n s : ℕ} (hn : 3 ≤ n) (hs : n = s * s + 1) :
    v n % 4 = 0 := by
  have hs2 : 2 ≤ s := by
    by_contra h
    have h1 := Nat.mul_self_le_mul_self (show s ≤ 1 by omega)
    omega
  have hup : s < n - s := by
    have ha := Nat.mul_le_mul_right s hs2
    omega
  have hc : s * (n - s) = (s - 1) * n + 1 := by
    rw [Nat.mul_sub, Nat.sub_mul, one_mul]
    have h := Nat.le_mul_of_pos_left n (show 0 < s by omega)
    omega
  refine axis_maximizer (p := s) (q := n-s) hn (by omega) hup (by omega) ?_ ?_
  · rw [hc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · intro a b ha hb hab hg
    have hq := Nat.mod_add_div (a * b) n
    rw [hab] at hq
    have e : a * (n - b) + 1 = a * n - n * (a * b / n) := by
      have hle := Nat.mul_le_mul_left a (Nat.le_of_lt hb)
      rw [Nat.mul_sub]
      omega
    have hd : n ∣ a * (n - b) + 1 := by
      rw [e]
      exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
    have hmul : s*s ≤ a*(n-b) := by
      have := Nat.le_of_dvd (Nat.succ_pos _) hd
      omega
    have hsum : a + (n - b) ≤ 2*s := by omega
    have harr : a = n-b := equal_factors hmul hsum
    have has : a = s := by
      rw [← harr] at hmul
      have hsa : s ≤ a := le_of_not_gt (fun h => (Nat.mul_self_lt_mul_self h).not_ge hmul)
      omega
    omega


end ModularHulls

/-!
# A vertex congruence for modular inversions

The unconditional limit is ModularHulls.conjecture18 in Formal.Conjecture.
This file adds the shifted-square theorem and an explicit exception.
-/

namespace ModularHulls

/-- A positive square has an odd number of divisors. -/
theorem odd_tau_of_square {m : ℕ} (hm : m ≠ 0) (hs : IsSquare m) : Odd (tau m) := by
  unfold tau
  rw [Nat.card_divisors hm]
  apply Nat.coprime_two_left.mp
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have he := Nat.isSquare_iff_even_factorization.mp hs p (Nat.prime_of_mem_primeFactors hp)
  apply Nat.coprime_two_left.mpr
  rw [Nat.odd_iff]
  rw [even_iff_two_dvd] at he
  omega

/-- Shifted squares from 3 onwards obey the conjecture, with both residues zero. -/
theorem shifted_square {n s : ℕ} (hn : 3 ≤ n) (hs : n = s * s + 1) :
    v n % 4 = 0 ∧ 2 * (tau (n - 1) - 1) % 4 = 0 := by
  refine ⟨vertex_shifted_square hn hs, ?_⟩
  have ho := Nat.odd_iff.mp (odd_tau_of_square (m := n - 1) (by omega) ⟨s, by omega⟩)
  omega

/-- The congruence fails at 294002. This is compatible with natural density zero. -/
theorem explicit_exception : exception 294002 := by
  have hsq : ¬ ∃ x : ℕ, 294002 = x * x + 1 := by
    rintro ⟨x, hx⟩
    exact not_shifted_square x (by omega)
  refine ⟨by decide, ?_⟩
  rw [vertex_example, rhs_two (by decide) hsq]
  decide


end ModularHulls

#print axioms ModularHulls.conjecture18
#print axioms ModularHulls.shifted_square
#print axioms ModularHulls.explicit_exception
