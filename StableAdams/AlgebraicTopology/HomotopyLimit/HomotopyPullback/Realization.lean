module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.HomotopyFiberCriterion
public import StableAdams.Topology.Category.CGWH.LoopSpace
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Pullback
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.KanFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.DerivedFiber
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization detects homotopy cartesian squares

For a strict square of simplicial sets, viewed as a map of vertical arrows
`(p : X → B) ⟶ (q : X' → B')` over `f : B → B'` (`w : p ≫ f = α ≫ q`), the following are
equivalent (`isHomotopyCartesian_iff_realized`):

* the square is homotopy cartesian in the convention `ProperModelDerivedPullback.sSetFact` (the comparison
  `X → B ×_{B'} X'^f` to the selected Kan replacement `X' → X'^f → B'` is a weak equivalence);
* the realized square is homotopy cartesian in the ordinary sense of `RestrictedEndRoofComparison.IsOrdHomotopyCartesian`
  (the comparison `|X| → |B| ×_{|B'|} M_{|q|}` to the compact-open mapping-path model is a weak
  homotopy equivalence).

Kification does not change weak homotopy equivalences (`isWeakHomotopyEquivalence_kC_iff`), so the
second condition can equally be tested on the kification `k|X| → k(|B| ×_{|B'|} M_{|q|})` of that
comparison (the project's CGWH convention, `KSpace` of the compact-open model).

Proof: `φ₂ ∘ c_ord = φ₁ ∘ κ ∘ |c|`, where `κ : |B ×_{B'} X'^f| → |B| ×_{|B'|} |X'^f|` is the
compact-test homeomorphism of realized pullbacks (`Serre.QuillenPullback.isCTHomeo_pbMap`),
`φ₁` is the base change of the constant-path inclusion `|X'^f| → M_{|r|}` and `φ₂` that of
`M_{|q|} → M_{|r|}` induced by `|j|`; both are base changes of weak equivalences between Serre
fibrations over `|B'|` (theorem `Serre.isSerre_toTop_of_fibration` and the endpoint
fibration), hence weak (`RestrictedEndRoofComparison.isWeakHomotopyEquivalence_pbMap`).
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial
open scoped unitInterval Topology
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison

section MappingPathMap

variable {X : Type*} {Y : Type*} {B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B]

/-- The map `M_q → M_r` over `B` induced by `u : X → Y` with `r ∘ u = q`, `(x, γ) ↦ (u x, γ)`. -/
def mpMap (q : C(X, B)) (r : C(Y, B)) (u : C(X, Y)) (h : r.comp u = q) :
    C(mappingPath q, mappingPath r) :=
  ⟨fun z => ⟨(u z.1.1, z.1.2), z.2.trans (congrArg (fun φ : C(X, B) => φ z.1.1) h).symm⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    exact u.continuous.comp (by fun_prop)⟩

lemma endpointMap_comp_mpMap (q : C(X, B)) (r : C(Y, B)) (u : C(X, Y)) (h : r.comp u = q) :
    (endpointMap r).comp (mpMap q r u h) = endpointMap q := rfl

lemma endpointMap_comp_const (q : C(X, B)) : (endpointMap q).comp (mappingPathConst q) = q := rfl

/-- If `u` is a weak homotopy equivalence, so is the induced map of mapping-path spaces. -/
theorem isWeakHomotopyEquivalence_mpMap (q : C(X, B)) (r : C(Y, B)) (u : C(X, Y))
    (h : r.comp u = q) (hu : IsWeakHomotopyEquivalence u) :
    IsWeakHomotopyEquivalence (mpMap q r u h) := by
  have e : (mpMap q r u h).comp (mappingPathConst q) = (mappingPathConst r).comp u := by
    ext x
    · rfl
    · exact (congrArg (fun φ : C(X, B) => φ x) h).symm
  have h2 : IsWeakHomotopyEquivalence ((mpMap q r u h).comp (mappingPathConst q)) := by
    rw [e]; exact (isWeakHomotopyEquivalence_mappingPathConst r).comp hu
  exact (IsWeakHomotopyEquivalence.comp_iff_right
    (isWeakHomotopyEquivalence_mappingPathConst q)).1 h2

end MappingPathMap

/-! ### Kification does not change weak homotopy equivalences -/

section Kify

variable {A A' : Type u} [TopologicalSpace A] [TopologicalSpace A']

/-- The identity `k A → A`. -/
def ofK (A : Type u) [TopologicalSpace A] : C(KSpace A, A) := ⟨id, continuous_ofKSpace A⟩

/-- The identity `k A → A` is a weak homotopy equivalence (a compact-test homeomorphism). -/
theorem isWeakHomotopyEquivalence_ofK (A : Type u) [TopologicalSpace A] :
    IsWeakHomotopyEquivalence (ofK A) := by
  have hb : Function.Bijective (ofK A) := Function.bijective_id
  have h : IsCTHomeo (ofK A) := by
    refine ⟨continuous_ofKSpace A, hb, fun T _ _ _ g hg => ?_⟩
    have e : Function.surjInv hb.2 ∘ g = g := by
      funext t
      exact Function.surjInv_eq hb.2 (g t)
    rw [e]
    exact continuous_toKSpace_compHaus (Y := A) (CompHaus.of T) ⟨g, hg⟩
  exact h.isWeakHomotopyEquivalence

/-- The kification `k g : k A → k A'` of a map. -/
def kC (g : C(A, A')) : C(KSpace A, KSpace A') := ⟨ProperModelDerivedPullback.kMap1 g, ProperModelDerivedPullback.continuous_kMap1 g⟩

/-- **A map is a weak homotopy equivalence iff its kification is.** -/
theorem isWeakHomotopyEquivalence_kC_iff (g : C(A, A')) :
    IsWeakHomotopyEquivalence (kC g) ↔ IsWeakHomotopyEquivalence g := by
  have e : (ofK A').comp (kC g) = g.comp (ofK A) := rfl
  rw [← IsWeakHomotopyEquivalence.comp_iff_left (isWeakHomotopyEquivalence_ofK A'), e,
    IsWeakHomotopyEquivalence.comp_iff_right (isWeakHomotopyEquivalence_ofK A)]

end Kify

/-! ### The realized comparison -/

section Realized

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback Serre.QuillenPullback

attribute [local instance] KanQuillen.modelCategory

/-- The realization of a map of simplicial sets as a continuous map. -/
abbrev rz {X Y : SSet.{u}} (g : X ⟶ Y) : C(|X|, |Y|) := (SSet.toTop.map g).hom

lemma rz_comp_apply {X Y Z : SSet.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) (x : |X|) :
    rz h (rz g x) = rz (g ≫ h) x := Serre.toTop_map_comp_apply g h x

lemma rz_comp {X Y Z : SSet.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) : (rz h).comp (rz g) = rz (g ≫ h) := by
  ext x; exact rz_comp_apply g h x

variable {X X' B B' : SSet.{u}} (p : X ⟶ B) (q : X' ⟶ B') (α : X ⟶ X') (f : B ⟶ B')
  (w : p ≫ f = α ≫ q)

include w in
/-- The realized square commutes. -/
lemma rz_w : (rz q).comp (rz α) = (rz f).comp (rz p) := by
  rw [rz_comp, rz_comp, w]

lemma isSerreFibration_rz_fibRepP {Y Z : SSet.{u}} (g : Y ⟶ Z) :
    IsSerreFibration (rz (fibRepP sSetFact g)) := by
  have := PuncturedCellRetraction.fibration_fibRepP g
  exact (isSerre_iff _).1 (Serre.isSerre_toTop_of_fibration _)

/-- The realized pullback comparison `|B ×_{B'} X'^f| → |B| ×_{|B'|} |X'^f|`. -/
def realPbComparison {Y Z W : SSet.{u}} (a : Y ⟶ W) (b : Z ⟶ W) :
    C(|pullback a b|, pb (rz a) (rz b)) :=
  ⟨Serre.QuillenPullback.pbMap (pullback.fst a b) (pullback.snd a b) pullback.condition,
    (isCTHomeo_pbMap (IsPullback.of_hasPullback a b)).continuous⟩

theorem isWeakHomotopyEquivalence_realPbComparison {Y Z W : SSet.{u}} (a : Y ⟶ W) (b : Z ⟶ W) :
    IsWeakHomotopyEquivalence (realPbComparison a b) :=
  (isCTHomeo_pbMap (IsPullback.of_hasPullback a b)).isWeakHomotopyEquivalence

/-- **Realization detects homotopy cartesian squares**: a strict simplicial square is homotopy
cartesian (convention `ProperModelDerivedPullback.sSetFact`) iff its realization is homotopy cartesian with the
ordinary compact-open mapping-path model. -/
theorem isHomotopyCartesian_iff_realized :
    IsHomotopyCartesian sSetFact f q p α w ↔
      IsOrdHomotopyCartesian (rz p) (rz q) (rz α) (rz f) (rz_w p q α f w) := by
  set j := fibRepI sSetFact q
  set r := fibRepP sSetFact q
  have hjr : j ≫ r = q := fibRep_fac sSetFact q
  have hjr' : (rz r).comp (rz j) = rz q := by rw [rz_comp, hjr]
  set c := comparison sSetFact f q p α w
  have hr := isSerreFibration_rz_fibRepP q
  let φ₁ := pbMap (rz f) (mappingPathConst (rz r)) (endpointMap_comp_const (rz r))
  let φ₂ := pbMap (rz f) (mpMap (rz q) (rz r) (rz j) hjr')
    (endpointMap_comp_mpMap (rz q) (rz r) (rz j) hjr')
  have hφ₁ : IsWeakHomotopyEquivalence φ₁ :=
    isWeakHomotopyEquivalence_pbMap _ hr (isSerreFibration_endpointMap _) _ _
      (isWeakHomotopyEquivalence_mappingPathConst _)
  have hφ₂ : IsWeakHomotopyEquivalence φ₂ :=
    isWeakHomotopyEquivalence_pbMap _ (isSerreFibration_endpointMap _)
      (isSerreFibration_endpointMap _) _ _
      (isWeakHomotopyEquivalence_mpMap _ _ _ _ (PuncturedCellRetraction.isWeakEquivalence_fibRepI q))
  have hκ := isWeakHomotopyEquivalence_realPbComparison f r
  have key : φ₂.comp (ordComparison (rz p) (rz q) (rz α) (rz f) (rz_w p q α f w)) =
      (φ₁.comp (realPbComparison f r)).comp (rz c) := by
    have h1 : ∀ x, rz (pullback.fst f r) (rz c x) = rz p x := fun x => by
      rw [rz_comp_apply, comparison_fst]
    have h2 : ∀ x, rz (pullback.snd f r) (rz c x) = rz j (rz α x) := fun x => by
      rw [rz_comp_apply, comparison_snd, rz_comp_apply]
    ext x
    · exact (h1 x).symm
    · exact (h2 x).symm
    · show rz q (rz α x) = rz r (rz (pullback.snd f r) (rz c x))
      rw [h2, rz_comp_apply, rz_comp_apply, hjr]
      exact (rz_comp_apply α q x).symm
  rw [sSetIsHomotopyCartesian_iff, IsOrdHomotopyCartesian]
  change IsWeakHomotopyEquivalence (rz c) ↔ _
  constructor
  · intro h
    have : IsWeakHomotopyEquivalence (φ₂.comp (ordComparison (rz p) (rz q) (rz α) (rz f)
        (rz_w p q α f w))) := by
      rw [key]; exact (hφ₁.comp hκ).comp h
    exact hφ₂.of_comp_left this
  · intro h
    have : IsWeakHomotopyEquivalence ((φ₁.comp (realPbComparison f r)).comp (rz c)) := by
      rw [← key]; exact hφ₂.comp h
    exact (hφ₁.comp hκ).of_comp_left this

end Realized

end StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
