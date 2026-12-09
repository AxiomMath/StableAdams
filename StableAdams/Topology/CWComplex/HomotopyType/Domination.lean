module

public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RealizedHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spaces dominated by CW complexes

Let `A` be an arbitrary topological space (no
Hausdorff or compact generation hypothesis, possibly empty) together with continuous maps
`a : A → C`, `q : C → A`, where `C` is a CW complex in a Hausdorff space, and an ordinary homotopy
`q ∘ a ≃ 1_A`. Then the natural singular counit `j_A : |Sing A| → A` is the forward map of a
homotopy equivalence; in particular `A` has Hausdorff CW homotopy type.

* `counitHomotopyEquivCW`: for a Hausdorff CW complex `C`, the counit `j_C : |Sing C| → C` is the
  forward map of a homotopy equivalence (Whitehead applied to `counitMap`).
* `domInv`: the explicit inverse `r = |Sing q| ∘ k ∘ a : A → |Sing A|`, where `k` is the homotopy
  inverse of `j_C`.
* `counit_comp_domInv_homotopic`, `domInv_comp_counit_homotopic`: the two homotopies
  `j_A r ≃ 1_A` and `r j_A ≃ 1_{|Sing A|}`.
* `cw_domination_actual_cw_type`: the theorem stated above.
-/

open CategoryTheory Set Topology
open scoped unitInterval

universe u

namespace StableAdams.ArithmeticFractureSquare.CWDomination

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SingularCounitTriad StableAdams.ArithmeticFractureSquare.SingRealHomotopy

/-- The singular counit `j_T : |Sing T| → T`. -/
noncomputable abbrev counit (T : TopCat.{u}) : C(SSet.toTop.obj (TopCat.toSSet.obj T), T) :=
  (sSetTopAdj.counit.app T).hom

/-- The realized singular map `|Sing f| : |Sing X| → |Sing Y|`. -/
noncomputable abbrev realSing {X Y : TopCat.{u}} (f : X ⟶ Y) :
    C(SSet.toTop.obj (TopCat.toSSet.obj X), SSet.toTop.obj (TopCat.toSSet.obj Y)) :=
  (SSet.toTop.map (TopCat.toSSet.map f)).hom

/-- Naturality of the counit: `j_Y ∘ |Sing f| = f ∘ j_X`. -/
theorem counit_comp_realSing {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (counit Y).comp (realSing f) = f.hom.comp (counit X) :=
  congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality f)

theorem realSing_comp {X Y W : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ W) :
    realSing (f ≫ g) = (realSing g).comp (realSing f) := by
  simp [realSing]

theorem realSing_id (X : TopCat.{u}) : realSing (𝟙 X) = ContinuousMap.id _ := by
  simp [realSing]

section CW

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] {C : Set Z} [CWComplex C]

/-- **The counit of a Hausdorff CW complex is a homotopy equivalence**, with forward map the literal
counit `j_C : |Sing C| → C`. -/
theorem exists_counitHomotopyEquivCW :
    ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥C))) ↥C,
      e.toFun = counit (TopCat.of ↥C) := by
  obtain ⟨e₀, he₀⟩ := whitehead_cw (counitMap (TopCat.of ↥C))
    (isCubicalWeakEquivalence_counitMap (TopCat.of ↥C))
  refine ⟨(Homeomorph.Set.univ _).symm.toHomotopyEquiv.trans e₀, ?_⟩
  simp only [ContinuousMap.HomotopyEquiv.trans, Homeomorph.toHomotopyEquiv, he₀]
  rfl

/-- A chosen homotopy equivalence `|Sing C| ≃ C` with forward map the counit. -/
noncomputable def counitHomotopyEquivCW :
    ContinuousMap.HomotopyEquiv (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥C))) ↥C :=
  (exists_counitHomotopyEquivCW (C := C)).choose

theorem counitHomotopyEquivCW_toFun :
    (counitHomotopyEquivCW (C := C)).toFun = counit (TopCat.of ↥C) :=
  (exists_counitHomotopyEquivCW (C := C)).choose_spec

variable (A : TopCat.{u}) (a : C(A, C)) (q : C(C, A))

/-- The homotopy inverse `k : C → |Sing C|` of the counit `j_C`. -/
noncomputable def cwInv : C(↥C, SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of ↥C))) :=
  (counitHomotopyEquivCW (C := C)).invFun

theorem counit_comp_cwInv_homotopic :
    ((counit (TopCat.of ↥C)).comp (cwInv (C := C))).Homotopic (ContinuousMap.id ↥C) := by
  have h := (counitHomotopyEquivCW (C := C)).right_inv
  rwa [counitHomotopyEquivCW_toFun] at h

theorem cwInv_comp_counit_homotopic :
    ((cwInv (C := C)).comp (counit (TopCat.of ↥C))).Homotopic (ContinuousMap.id _) := by
  have h := (counitHomotopyEquivCW (C := C)).left_inv
  rwa [counitHomotopyEquivCW_toFun] at h

/-- The explicit inverse `r = |Sing q| ∘ k ∘ a : A → |Sing A|`. -/
noncomputable def domInv : C(A, SSet.toTop.obj (TopCat.toSSet.obj A)) :=
  (realSing (TopCat.ofHom q : TopCat.of ↥C ⟶ A)).comp ((cwInv (C := C)).comp a)

/-- `j_A ∘ r = q ∘ j_C ∘ k ∘ a ≃ q ∘ a ≃ 1_A`. -/
theorem counit_comp_domInv_homotopic (hqa : ContinuousMap.Homotopy (q.comp a) (ContinuousMap.id A)) :
    ((counit A).comp (domInv A a q)).Homotopic (ContinuousMap.id A) := by
  have e1 : (counit A).comp (domInv A a q) =
      q.comp (((counit (TopCat.of ↥C)).comp (cwInv (C := C))).comp a) := by
    rw [domInv, ← ContinuousMap.comp_assoc,
      counit_comp_realSing (TopCat.ofHom q : TopCat.of ↥C ⟶ A)]
    rfl
  rw [e1]
  refine ContinuousMap.Homotopic.trans ?_ ⟨hqa⟩
  exact (ContinuousMap.Homotopic.refl q).comp
    ((counit_comp_cwInv_homotopic (C := C)).comp (ContinuousMap.Homotopic.refl a))

/-- `r ∘ j_A = |Sing q| ∘ k ∘ j_C ∘ |Sing a| ≃ |Sing q| ∘ |Sing a| = |Sing (q a)| ≃ 1`, the last
homotopy being the realization `realHomotopy` of the given homotopy `q a ≃ 1_A`. -/
theorem domInv_comp_counit_homotopic
    (hqa : ContinuousMap.Homotopy (q.comp a) (ContinuousMap.id A)) :
    ((domInv A a q).comp (counit A)).Homotopic (ContinuousMap.id _) := by
  let fa : A ⟶ TopCat.of ↥C := TopCat.ofHom a
  let fq : TopCat.of ↥C ⟶ A := TopCat.ofHom q
  have e1 : (domInv A a q).comp (counit A) =
      (realSing fq).comp (((cwInv (C := C)).comp (counit (TopCat.of ↥C))).comp (realSing fa)) := by
    have hn := counit_comp_realSing fa
    change (realSing fq).comp (((cwInv (C := C)).comp a).comp (counit A)) = _
    rw [ContinuousMap.comp_assoc (cwInv (C := C)) a (counit A)]
    change _ = (realSing fq).comp ((cwInv (C := C)).comp ((counit (TopCat.of ↥C)).comp (realSing fa)))
    rw [hn]
    rfl
  have H : ContinuousMap.Homotopy (fa ≫ fq).hom (𝟙 A : A ⟶ A).hom := hqa
  have hR : ContinuousMap.Homotopy (realSing (fa ≫ fq)) (realSing (𝟙 A)) := realHomotopy H
  have h2 : ((realSing fq).comp (realSing fa)).Homotopic (ContinuousMap.id _) := by
    rw [← realSing_comp, ← realSing_id]
    exact ⟨hR⟩
  rw [e1]
  refine ContinuousMap.Homotopic.trans ?_ h2
  exact (ContinuousMap.Homotopic.refl _).comp
    ((cwInv_comp_counit_homotopic (C := C)).comp (ContinuousMap.Homotopic.refl _))

/-- The homotopy equivalence `|Sing A| ≃ A` whose forward map is the counit. -/
noncomputable def counitHomotopyEquiv
    (hqa : ContinuousMap.Homotopy (q.comp a) (ContinuousMap.id A)) :
    ContinuousMap.HomotopyEquiv (SSet.toTop.obj (TopCat.toSSet.obj A)) A where
  toFun := counit A
  invFun := domInv A a q
  left_inv := domInv_comp_counit_homotopic A a q hqa
  right_inv := counit_comp_domInv_homotopic A a q hqa

/-- If an arbitrary space `A` is dominated by a
Hausdorff CW complex `C` (maps `a : A → C`, `q : C → A` with an ordinary homotopy `q a ≃ 1_A`),
then the literal singular counit `|Sing A| → A` is the forward map of a homotopy equivalence, and
`A` has Hausdorff CW homotopy type. No Hausdorff, compact generation or nonemptiness hypothesis is
made on `A`. -/
theorem cw_domination_actual_cw_type
    (hqa : ContinuousMap.Homotopy (q.comp a) (ContinuousMap.id A)) :
    (∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (TopCat.toSSet.obj A)) A,
      e.toFun = (sSetTopAdj.counit.app A).hom) ∧ StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType A := by
  refine ⟨⟨counitHomotopyEquiv A a q hqa, rfl⟩, ?_⟩
  exact ⟨SSet.toTop.obj (TopCat.toSSet.obj A), inferInstance, inferInstance, Set.univ,
    inferInstance, ⟨(counitHomotopyEquiv A a q hqa).symm.trans
      (Homeomorph.Set.univ _).symm.toHomotopyEquiv⟩⟩

end CW

end StableAdams.ArithmeticFractureSquare.CWDomination
