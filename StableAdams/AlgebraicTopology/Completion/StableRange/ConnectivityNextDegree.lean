module

public import StableAdams.AlgebraicTopology.Completion.StableRange.MinimalKernelNextDegree
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.EilenbergSubcomplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The kernel of the algebra map of a `c`-connected simplicial `ℚ`-module is `(c+2)`-acyclic

Continues `StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange`, which proved, over the prime field,
that for `H_k(N G) = 0` (`k ≤ c`) the kernel `kerS G` of the linear form `eps G : V (U G) ⟶ G` of
the algebra map `a = aMap G : A_R (U G) ⟶ U G` has `H_k(N (kerS G)) = 0` for `k ≤ c + 1`.

**Coefficients.** The next degree needs characteristic zero: the hypothesis
`hR : ∀ c : R, ∃ q : ℚ, (q : R) = c` alone admits `R = ZMod 2`, for which the statement below is
false (`G = K(𝔽₂, 2)`, `c = 1`: `H₃(K(ℤ/2, 2); 𝔽₂) ≠ 0`). We therefore assume `[CharZero R]` in
addition, i.e. `R ≅ ℚ`; the instances are `R = ℚ` and `R = Qu = ULift ℚ`.

Main results (namespace `StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange`):

* `subsingleton_kerS_homology_plus_two_of_minimal`: for `G_j = 0` (`j ≤ c`, `c ≥ 1`),
  `H_{c+2}(N (kerS G)) = 0`;
* **`kerS_vanishing_plus_two`**: for `H_k(N G) = 0` (`k ≤ c`, `c ≥ 1`), `H_k(N (kerS G)) = 0`
  for every `k ≤ c + 2`;
* `charZero_Qu`: `Qu = ULift ℚ` has characteristic zero.

Route: the Eilenberg-subcomplex transfer reduces to minimal `G`; there `kerS_alt_boundary` shows
every alternating `(c+2)`-cycle of `kerS G` is a boundary, using the Eilenberg–Zilber acyclicity of
the cross term of `R[U G × U G]` and the presentation of the kernel of `mapDomain (+)` on the cross
term by symmetry and cocycle relations in characteristic zero.
Alternating homology is compared with Moore homology by the Dold–Kan inclusion
`inclusionOfMooreComplex` (a quasi-isomorphism).
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two

/-! ### Alternating versus Moore homology -/

section Alt

variable {R : Type u} [CommRing R] (X : SimplicialObject (ModuleCat.{u} R))

/-- Alternating homology vanishes in degree `n + 1` if every alternating cycle bounds. -/
lemma subsingleton_alt_homology_succ (n : ℕ)
    (h : ∀ x : X _⦋n + 1⦌,
      (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj X).d (n + 1) n).hom x = 0 →
        ∃ y : X _⦋n + 2⦌,
          (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj X).d (n + 2) (n + 1)).hom y = x) :
    Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj X).homology (n + 1)) := by
  set K := (alternatingFaceMapComplex (ModuleCat.{u} R)).obj X
  have hz0 : (K.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom 0 = 0 := map_zero _
  have key : ∀ a : K.homology (n + 1), a = cls K (n + 1) 0 hz0 := by
    intro a
    obtain ⟨x, hx, rfl⟩ := cls_surjective K (n + 1) a
    obtain ⟨y, hy⟩ := h x ((d_next_eq_zero_iff K (n + 1) (k := n) (by simp) x).1 hx)
    exact (cls_eq_cls_iff K (n + 1) (i := n + 2) (by simp) x 0 hx hz0).2
      ⟨y, hy.trans (sub_zero x).symm⟩
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- Moore homology vanishes where alternating homology does (Dold–Kan inclusion). -/
lemma subsingleton_moore_homology_of_alt (k : ℕ)
    (h : Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj X).homology k)) :
    Subsingleton ((moore X).homology k) := by
  have hI : IsIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app X) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := X)).quasiIso_hom.quasiIsoAt k)
  exact ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).app X) k)).1).subsingleton

end Alt

/-! ### Characteristic zero: the degree `c + 2` -/

section CharZero

variable {R : Type u} [Field R] [CharZero R] (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
include hR

/-- **Minimal case, degree `c + 2`.** If `G_j = 0` for `j ≤ c` with `c ≥ 1`, the kernel `kerS G` of
the linear algebra map has `H_{c+2}(N (kerS G)) = 0` (characteristic zero). -/
theorem subsingleton_kerS_homology_plus_two_of_minimal {G : SimplicialObject (ModuleCat.{u} R)}
    {c : ℕ} (hc : 1 ≤ c) (hmin : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) :
    Subsingleton ((moore (kerS G)).homology (c + 2)) :=
  subsingleton_moore_homology_of_alt _ _
    (subsingleton_alt_homology_succ _ (c + 1) fun x hx => kerS_alt_boundary hR hc hmin x hx)

/-- The minimal case through degree `c + 2`. -/
theorem subsingleton_kerS_homology_le_plus_two_of_minimal
    {G : SimplicialObject (ModuleCat.{u} R)} {c : ℕ} (hc : 1 ≤ c)
    (hmin : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) :
    ∀ k ≤ c + 2, Subsingleton ((moore (kerS G)).homology k) := by
  intro k hk
  rcases Nat.lt_or_ge (c + 1) k with h | h
  · obtain rfl : k = c + 2 := by omega
    exact subsingleton_kerS_homology_plus_two_of_minimal hR hc hmin
  · exact subsingleton_kerS_homology_of_minimal hR hmin k h

/-- **The kernel of the algebra map of a `c`-connected simplicial module over `ℚ` is acyclic
through degree `c + 2`** (`c ≥ 1`, characteristic zero): if `H_k(N G) = 0` for `k ≤ c`, then
`H_k(N (kerS G)) = 0` for every `k ≤ c + 2`. -/
theorem kerS_vanishing_plus_two {G : SimplicialObject (ModuleCat.{u} R)} {c : ℕ} (hc : 1 ≤ c)
    (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k)) :
    ∀ k ≤ c + 2, Subsingleton ((moore (kerS G)).homology k) := by
  have hmin : ∀ j ≤ c, ∀ x : (eil G c) _⦋j⦌, x = 0 := fun _ hj x => eil_trivial G c hj x
  have hK' : ∀ k < c + 3, Subsingleton ((moore (kerS (eil G c))).homology k) := fun k hk =>
    subsingleton_kerS_homology_le_plus_two_of_minimal hR hc hmin k (by omega)
  have h' := (isMooreConnected_eps_iff (eil G c) (c + 3)).2 hK'
  have h := isMooreConnected_eps_of_quasiIso (eilι G c) (quasiIso_eilι hG) _ h'
  exact fun k hk => (isMooreConnected_eps_iff G (c + 3)).1 h k (by omega)

end CharZero

/-! ### The rational instances -/

section Rational

instance charZero_Qu : CharZero Qu.{u} :=
  ⟨fun a b h => by
    have := congrArg ULift.down h
    simpa using this⟩

end Rational

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange
