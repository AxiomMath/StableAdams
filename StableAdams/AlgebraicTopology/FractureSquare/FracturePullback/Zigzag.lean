module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.AlgebraicTopology.FractureSquare.Naturality
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.ModPCompletionMap
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
public import StableAdams.Topology.CWComplex.HomotopyType.Attachment
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.ModPCompletionSquare
public import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The functorial fracture zigzag

For a pointed space `X`, with `P X = FracPullback (kappaC p X)` the fracture pullback
`|Sing X|_ℚ ×^h_{(X^∧_p)_ℚ} X^∧_p` of the actual completion `X^∧_p = |completion p (Sing X)|`:

* `counitPt X : |Sing X| → X`, the counit as a pointed map (`counit_base`), a weak equivalence;
* the functors `singPtFunctor` (`X ↦ |Sing X|`) and `pbFunctor p` (`X ↦ P X`, by
  `fracPullbackMap` of the strictly natural completion square `kappaC_natural`) on pointed spaces,
  with the natural maps `counit2 X : |Sing|Sing X|| → X` and `thetaPt p X : |Sing X| → P X`
  (`counit2_natural`, `thetaPt_natural`);
* **the zigzag** of natural transformations
  `L_(p) X ←zzA— L_(p)|Sing|Sing X|| —zzC→ L_(p)|Sing P X| ←zzD— |Sing P X| —zzE→ P X`,
  where `L_(p)` is the actual localization functor `lFunctor (SP p)`;
* **`zigzag_weq`**: for simply connected Hausdorff CW `X` with finitely generated `π_{k+2}`, every
  leg is a cubical weak equivalence. Algebraic inputs: localization of `π_*`-isomorphisms
  (`weq_lsHom`), the unit of a space with `ℤ_(p)`-local homotopy (`weq_etaHom`,
  `bijective_tmul_one`), and the fracture homotopy computation for leg `zzC`;
* `SerreFGContract`: the Serre finite-generation proposition.
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

/-! ### The counit as a pointed map -/

lemma realPt_eq_unit (K : SSet.{u}) [SSet.KanComplex K] (x : K _⦋0⦌) :
    realPt K x = TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app K).app _ x) := by
  rw [← StableAdams.GammaSpaceHomotopyTheory.Models.theta_unit K]
  rfl

lemma counit_base (X : PtSp.{u}) :
    (sSetTopAdj.counit.app (TopCat.of X.carrier)).hom (XR X).base = X.base := by
  change (sSetTopAdj.counit.app (TopCat.of X.carrier)).hom (realPt (singX X) (sx₀ X)) = X.base
  rw [realPt_eq_unit]
  have h := congrArg (fun φ => φ.app _ (sx₀ X))
    (sSetTopAdj.right_triangle_components (TopCat.of X.carrier))
  change TopCat.toSSetObj₀Equiv ((TopCat.toSSet.map (sSetTopAdj.counit.app (TopCat.of X.carrier))).app _
    ((sSetTopAdj.unit.app (singX X)).app _ (sx₀ X))) = X.base
  simp only [NatTrans.comp_app] at h
  erw [h]
  simp

/-- **The counit** `|Sing X| → X` as a pointed map. -/
def counitPt (X : PtSp.{u}) : PtHom (XR X) X :=
  ⟨(sSetTopAdj.counit.app (TopCat.of X.carrier)).hom, counit_base X⟩

theorem isCubicalWeakEquivalence_counitPt (X : PtSp.{u}) :
    IsCubicalWeakEquivalence (counitPt X).toFun :=
  StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit _

/-! ### The functors -/

lemma singMapPt_id (X : PtSp.{u}) : singMapPt (PtHom.id X) = PtHom.id (XR X) := by
  apply PtHom.ext
  change (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id X.carrier)))).hom = _
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

lemma singMapPt_comp {X Y Z : PtSp.{u}} (g : PtHom Y Z) (f : PtHom X Y) :
    singMapPt (PtHom.comp g f) = PtHom.comp (singMapPt g) (singMapPt f) := by
  apply PtHom.ext
  change (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom (g.toFun.comp f.toFun)))).hom =
    (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom g.toFun))).hom.comp
      (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom f.toFun))).hom
  rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- **`X ↦ |Sing X|`** as a functor on pointed spaces. -/
def singPtFunctor : PtCat.{u} ⥤ PtCat.{u} where
  obj X := PtCat.of (XR X)
  map f := singMapPt f
  map_id X := singMapPt_id X
  map_comp f g := singMapPt_comp g f

variable (p : ℕ) [hp : Fact p.Prime]

/-- The fracture pullback `|Sing X|_ℚ ×^h |completion p (Sing X)|_ℚ |completion p (Sing X)|` of the
actual completion, based at `θ`. -/
def pbObj (X : PtSp.{u}) : PtSp.{u} :=
  ⟨FracPullback (kappaC p X), theta (kappaC p X) (XR X).base⟩

/-- `θ : |Sing X| → P X` as a pointed map. -/
def thetaPt (X : PtSp.{u}) : PtHom (XR X) (pbObj p X) := ⟨theta (kappaC p X), rfl⟩

/-- The induced map of fracture pullbacks. -/
def fpbMap {X Y : PtSp.{u}} (f : PtHom X Y) : PtHom (pbObj p X) (pbObj p Y) :=
  ⟨fracPullbackMap (singMapPt f) (compMapPt p f) (kappaC_natural p f), by
    have := DFunLike.congr_fun (fracPullbackMap_theta (singMapPt f) (compMapPt p f)
      (kappaC_natural p f)) (XR X).base
    exact this.trans (congrArg (theta (kappaC p Y)) (singMapPt f).map_base)⟩

lemma compMapPt_id (X : PtSp.{u}) : compMapPt p (PtHom.id X) = PtHom.id (XC p X) := by
  apply PtHom.ext
  change (SSet.toTop.map ((Totalization.completionFunctor p).map
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id X.carrier))))).hom = _
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

lemma compMapPt_comp {X Y Z : PtSp.{u}} (g : PtHom Y Z) (f : PtHom X Y) :
    compMapPt p (PtHom.comp g f) = PtHom.comp (compMapPt p g) (compMapPt p f) := by
  apply PtHom.ext
  change (SSet.toTop.map ((Totalization.completionFunctor p).map
      (TopCat.toSSet.map (TopCat.ofHom (g.toFun.comp f.toFun))))).hom =
    (SSet.toTop.map ((Totalization.completionFunctor p).map
      (TopCat.toSSet.map (TopCat.ofHom g.toFun)))).hom.comp
      (SSet.toTop.map ((Totalization.completionFunctor p).map
        (TopCat.toSSet.map (TopCat.ofHom f.toFun)))).hom
  rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  rfl

lemma fpbMap_id (X : PtSp.{u}) : fpbMap p (PtHom.id X) = PtHom.id (pbObj p X) := by
  apply PtHom.ext
  refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
  · change (compMapPt p (PtHom.id X)).toFun z.1.1 = z.1.1
    rw [compMapPt_id]
    rfl
  · change lsMap.{u} SQ (singMapPt (PtHom.id X)) z.1.2.1.1 = z.1.2.1.1
    rw [singMapPt_id, lsMap_id]
    rfl
  · change (lsMap.{u} SQ (compMapPt p (PtHom.id X))).comp z.1.2.1.2 = z.1.2.1.2
    rw [compMapPt_id, lsMap_id]
    rfl

lemma fpbMap_comp {X Y Z : PtSp.{u}} (g : PtHom Y Z) (f : PtHom X Y) :
    fpbMap p (PtHom.comp g f) = PtHom.comp (fpbMap p g) (fpbMap p f) := by
  apply PtHom.ext
  refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
  · change (compMapPt p (PtHom.comp g f)).toFun z.1.1 =
      (compMapPt p g).toFun ((compMapPt p f).toFun z.1.1)
    rw [compMapPt_comp]
    rfl
  · change lsMap.{u} SQ (singMapPt (PtHom.comp g f)) z.1.2.1.1 =
      lsMap.{u} SQ (singMapPt g) (lsMap.{u} SQ (singMapPt f) z.1.2.1.1)
    rw [singMapPt_comp, lsMap_comp]
    rfl
  · change (lsMap.{u} SQ (compMapPt p (PtHom.comp g f))).comp z.1.2.1.2 =
      (lsMap.{u} SQ (compMapPt p g)).comp ((lsMap.{u} SQ (compMapPt p f)).comp z.1.2.1.2)
    rw [compMapPt_comp, lsMap_comp]
    rfl

/-- **`X ↦ P X`**, the fracture pullback of the actual completion, as a functor. -/
def pbFunctor : PtCat.{u} ⥤ PtCat.{u} where
  obj X := PtCat.of (pbObj p X)
  map f := fpbMap p f
  map_id X := fpbMap_id p X
  map_comp f g := fpbMap_comp p g f

/-! ### The zigzag `X_(p) ← L|Sing|Sing X|| → L|Sing P X| ← |Sing P X| → P X` -/

/-- The double counit `|Sing |Sing X|| → X`. -/
def counit2 (X : PtSp.{u}) : PtHom (XR (XR X)) X := PtHom.comp (counitPt X) (counitPt (XR X))

omit hp in
lemma counit2_natural {X Y : PtSp.{u}} (f : PtHom X Y) :
    PtHom.comp (counit2 Y) (singMapPt (singMapPt f)) = PtHom.comp f (counit2 X) := by
  apply PtHom.ext
  change (counitPt Y).toFun.comp ((counitPt (XR Y)).toFun.comp (singMapPt (singMapPt f)).toFun) =
    f.toFun.comp ((counitPt X).toFun.comp (counitPt (XR X)).toFun)
  have h1 := counit_natural (singMapPt f)
  have h2 := counit_natural f
  change (counitPt (XR Y)).toFun.comp (singMapPt (singMapPt f)).toFun =
    (singMapPt f).toFun.comp (counitPt (XR X)).toFun at h1
  change (counitPt Y).toFun.comp (singMapPt f).toFun = f.toFun.comp (counitPt X).toFun at h2
  rw [h1, ← ContinuousMap.comp_assoc, h2, ContinuousMap.comp_assoc]

lemma thetaPt_natural {X Y : PtSp.{u}} (f : PtHom X Y) :
    PtHom.comp (thetaPt p Y) (singMapPt f) = PtHom.comp (fpbMap p f) (thetaPt p X) :=
  PtHom.ext (fracPullbackMap_theta (singMapPt f) (compMapPt p f) (kappaC_natural p f)).symm

lemma zzA_nat {X Y : PtSp.{u}} (f : PtHom X Y) :
    (lsMap.{u} (SP p) (counit2 Y)).comp (lsMap.{u} (SP p) (singMapPt (singMapPt f))) =
      (lsMap.{u} (SP p) f).comp (lsMap.{u} (SP p) (counit2 X)) := by
  rw [← lsMap_comp, ← lsMap_comp, counit2_natural]

lemma zzC_nat {X Y : PtSp.{u}} (f : PtHom X Y) :
    (lsMap.{u} (SP p) (singMapPt (thetaPt p Y))).comp
        (lsMap.{u} (SP p) (singMapPt (singMapPt f))) =
      (lsMap.{u} (SP p) (singMapPt (fpbMap p f))).comp
        (lsMap.{u} (SP p) (singMapPt (thetaPt p X))) := by
  rw [← lsMap_comp, ← lsMap_comp, ← singMapPt_comp, ← singMapPt_comp, thetaPt_natural]

/-- **Leg (a)**: `L_(p)|Sing |Sing X|| → L_(p) X`, `L_(p)` of the double counit. -/
def zzA : singPtFunctor.{u} ⋙ singPtFunctor.{u} ⋙ lFunctor.{u} (SP p) ⟶ lFunctor.{u} (SP p) where
  app X := lsHom.{u} (SP p) (counit2 X)
  naturality _ _ f := PtCat.hom_ext (zzA_nat p f)

/-- **Leg (c)**: `L_(p)|Sing θ| : L_(p)|Sing |Sing X|| → L_(p)|Sing P X|`. -/
def zzC : singPtFunctor.{u} ⋙ singPtFunctor.{u} ⋙ lFunctor.{u} (SP p) ⟶
    pbFunctor.{u} p ⋙ singPtFunctor.{u} ⋙ lFunctor.{u} (SP p) where
  app X := lsHom.{u} (SP p) (singMapPt (thetaPt p X))
  naturality _ _ f := PtCat.hom_ext (zzC_nat p f)

/-- **Leg (d)**: the localization unit `η : |Sing P X| → L_(p)|Sing P X|`. -/
def zzD : pbFunctor.{u} p ⋙ singPtFunctor.{u} ⟶ pbFunctor.{u} p ⋙ singPtFunctor.{u} ⋙ lFunctor.{u} (SP p) where
  app X := etaHom.{u} (SP p) (XR (pbObj p X))
  naturality _ _ f := PtCat.hom_ext (lsMap_comp_eta.{u} (SP p) (singMapPt (fpbMap p f))).symm

/-- **Leg (e)**: the counit `|Sing P X| → P X`. -/
def zzE : pbFunctor.{u} p ⋙ singPtFunctor.{u} ⟶ pbFunctor.{u} p where
  app X := counitPt (pbObj p X)
  naturality _ _ f := PtCat.hom_ext (counit_natural (fpbMap p f))

/-! ### Weak equivalences from homotopy groups -/

section WeqTools

omit hp in
/-- A map of simply connected spaces bijective on every `π_{k+2}` at the base point is a weak
equivalence. -/
theorem weq_of_piMap {A B : PtSp.{u}} [SimplyConnectedSpace A.carrier]
    [SimplyConnectedSpace B.carrier] (f : PtHom A B) (h : ∀ k, Function.Bijective (piMap f k)) :
    IsCubicalWeakEquivalence f.toFun :=
  isCubicalWeakEquivalence_of_simplyConnected f.toFun A.base fun k =>
    bijective_sffc01_of_bijective_map f.toFun f.map_base
      (show Function.Bijective (Additive.toMul ∘ piMap f k ∘ Additive.ofMul) from
        Additive.toMul.bijective.comp ((h k).comp Additive.ofMul.bijective))

omit hp in
lemma bijective_sffc01_transport {N A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (g : C(A, B)) (a : A) {b : B} (hb : g a = b)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) g (rfl : g a = g a))) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) g hb) := by
  subst hb
  exact h

omit hp in
/-- A weak equivalence is bijective on `π_{k+2}` at the base point. -/
theorem piMap_bijective_of_weq {A B : PtSp.{u}} (f : PtHom A B)
    (h : IsCubicalWeakEquivalence f.toFun) (k : ℕ) : Function.Bijective (piMap f k) := by
  have h1 := bijective_sffc01_transport f.toFun A.base f.map_base (h.2.2 (k + 2) A.base)
  have h2 : (piMap f k : _ → _) = Additive.ofMul ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f.toFun f.map_base ∘
      Additive.toMul := by
    funext a
    exact congrArg Additive.ofMul (SimplyConnectedRComparison.map_eq_sffc01 _ _ _)
  rw [h2]
  exact Additive.ofMul.bijective.comp (h1.comp Additive.toMul.bijective)

omit hp in
lemma piMap_comp_apply {A B C : PtSp.{u}} (g : PtHom B C) (f : PtHom A B) (k : ℕ) (a) :
    piMap (PtHom.comp g f) k a = piMap g k (piMap f k a) := by
  apply Additive.toMul.injective
  rw [toMul_piMap, toMul_piMap, toMul_piMap, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
  rfl

end WeqTools

/-! ### `ℤ_(p)`-local groups -/

section LocalAlg

variable {B B' : Type*} [AddCommGroup B] [AddCommGroup B']

lemma isLocal_of_addEquiv (e : B ≃+ B') (h : LocalizationCalculus.IsLocal (SP p) B) :
    LocalizationCalculus.IsLocal (SP p) B' := by
  intro s hs
  have : (fun z : B' => s • z) = e ∘ (fun x => s • x) ∘ e.symm := by
    funext z
    simp [map_zsmul]
  rw [this]
  exact e.bijective.comp ((h s hs).comp e.symm.bijective)

lemma isLocal_tensorPL : LocalizationCalculus.IsLocal (SP p) (B ⊗[ℤ] PLocal.R p) :=
  fun _ hs => zsmul_bijective_tensor p hs

/-- **For an `S`-local group, `b ↦ b ⊗ 1 : B → B ⊗ ℤ_(p)` is bijective.** -/
theorem bijective_tmul_one (h : LocalizationCalculus.IsLocal (SP p) B) :
    Function.Bijective (fun b : B => b ⊗ₜ[ℤ] (1 : PLocal.R p)) := by
  obtain ⟨_⟩ := NilpotentLocalization.nonempty_module_of_isLocal (SP p) (eP p) h
  let μ : B ⊗[ℤ] PLocal.R p →+ B :=
    TensorProduct.liftAddHom (smulAddHom (PLocal.R p) B).flip fun n b r => by
      change r • (n • b) = (n • r) • b
      rw [smul_comm, smul_assoc]
  have hμ : ∀ b : B, μ (b ⊗ₜ 1) = b := fun b => one_smul _ b
  refine ⟨fun a b hab => (hμ a).symm.trans ((congrArg μ hab).trans (hμ b)), fun x => ⟨μ x, ?_⟩⟩
  have := ext_of_isLocal p (isLocal_tensorPL p (B := B))
    ((TensorProduct.mk ℤ B (PLocal.R p)).flip 1 |>.toAddMonoidHom.comp μ) (AddMonoidHom.id _)
    fun b => by
      change μ (b ⊗ₜ 1) ⊗ₜ 1 = b ⊗ₜ 1
      rw [hμ]
  exact DFunLike.congr_fun this x

end LocalAlg

/-! ### The legs are weak equivalences -/

section Legs

omit hp in
lemma isClosedHEP_XR (Z : PtSp.{u}) : IsClosedHEP.{u} ({(XR Z).base} : Set (XR Z).carrier) := by
  have : T2Space (XR Z).carrier := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space (singX Z)
  let _ : Topology.CWComplex (Set.univ : Set (XR Z).carrier) :=
    StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex (singX Z)
  exact CWCat.isClosedHEP_singleton_univ _

omit hp in
lemma hasPointedCWType_XR (Z : PtSp.{u}) : HasPointedCWType (XR Z).carrier (XR Z).base := by
  have : T2Space (XR Z).carrier := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space (singX Z)
  exact CWCat.hasPointedCWType_of_cw (StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex (singX Z)) _

lemma etaPi_eq (Z : PtSp.{u}) [SimplyConnectedSpace Z.carrier]
    (hZ : IsClosedHEP.{u} ({Z.base} : Set Z.carrier)) (hZc : HasPointedCWType Z.carrier Z.base)
    (k : ℕ) : (etaPi.{u} (SP p) Z k : _ → _) =
      NilpotentLocalization.piTensorEquiv (SP p) (eP p) Z hZ hZc k ∘ fun b => b ⊗ₜ 1 :=
  funext fun b => (NilpotentLocalization.piTensor_tmul_one (SP p) (eP p) Z k b).symm

/-- **The localization unit of a space with `ℤ_(p)`-local higher homotopy is a weak
equivalence.** -/
theorem weq_etaHom (Z : PtSp.{u}) [SimplyConnectedSpace Z.carrier]
    (hZ : IsClosedHEP.{u} ({Z.base} : Set Z.carrier)) (hZc : HasPointedCWType Z.carrier Z.base)
    (hloc : ∀ k, LocalizationCalculus.IsLocal (SP p) (Additive (π_ (k + 2) Z.carrier Z.base))) :
    IsCubicalWeakEquivalence (etaHom.{u} (SP p) Z).toFun := by
  have : SimplyConnectedSpace (lsPt.{u} (SP p) Z).carrier :=
    (NilpotentLocalization.localization_values (SP p) Z hZ hZc).1
  refine weq_of_piMap (etaHom.{u} (SP p) Z) fun k => ?_
  change Function.Bijective (etaPi.{u} (SP p) Z k)
  rw [etaPi_eq p Z hZ hZc k]
  exact (NilpotentLocalization.piTensorEquiv (SP p) (eP p) Z hZ hZc k).bijective.comp
    (bijective_tmul_one p (hloc k))

/-- **Localization preserves `π_*`-isomorphisms** of simply connected well-pointed CW-type
spaces. -/
theorem weq_lsHom {A B : PtSp.{u}} [SimplyConnectedSpace A.carrier] [SimplyConnectedSpace B.carrier]
    (hA : IsClosedHEP.{u} ({A.base} : Set A.carrier)) (hAc : HasPointedCWType A.carrier A.base)
    (hB : IsClosedHEP.{u} ({B.base} : Set B.carrier)) (hBc : HasPointedCWType B.carrier B.base)
    (f : PtHom A B) (h : ∀ k, Function.Bijective (piMap f k)) :
    IsCubicalWeakEquivalence (lsHom.{u} (SP p) f).toFun := by
  have : SimplyConnectedSpace (lsPt.{u} (SP p) A).carrier :=
    (NilpotentLocalization.localization_values (SP p) A hA hAc).1
  have : SimplyConnectedSpace (lsPt.{u} (SP p) B).carrier :=
    (NilpotentLocalization.localization_values (SP p) B hB hBc).1
  refine weq_of_piMap (lsHom.{u} (SP p) f) fun k => ?_
  change Function.Bijective (lsPi (S := SP p) f k)
  let φA := NilpotentLocalization.piTensorEquiv (SP p) (eP p) A hA hAc k
  let φB := NilpotentLocalization.piTensorEquiv (SP p) (eP p) B hB hBc k
  let e := LinearEquiv.ofBijective (piMap f k) (h k)
  have hnat := NilpotentLocalization.piTensor_natural (SP p) (eP p) f k
  have hfun : (lsPi (S := SP p) f k : _ → _) = φB ∘ e.rTensor (PLocal.R p) ∘ φA.symm := by
    funext b
    have := DFunLike.congr_fun hnat (φA.symm b)
    change lsPi (S := SP p) f k (φA (φA.symm b)) = _ at this
    rw [LinearEquiv.apply_symm_apply] at this
    exact this
  rw [hfun]
  exact φB.bijective.comp ((e.rTensor (PLocal.R p)).bijective.comp φA.symm.bijective)

end Legs

/-! ### The zigzag at a space of finite type -/

section Zigzag

variable (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
  (hfg : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base)))

omit hp in
lemma counitPt_square {Y Z : PtSp.{u}} (g : PtHom Y Z) :
    PtHom.comp (counitPt Z) (singMapPt g) = PtHom.comp g (counitPt Y) :=
  PtHom.ext (counit_natural g)

include hfg in
lemma simplyConnected_pbObj : SimplyConnectedSpace (pbObj p X).carrier := by
  have := fracture_completion p X hfg
  exact this.2.1

include hfg in
lemma isLocal_pbObj (k : ℕ) :
    LocalizationCalculus.IsLocal (SP p) (Additive (π_ (k + 2) (pbObj p X).carrier (pbObj p X).base)) :=
  (fracture_completion p X hfg).2.2.2.2.1 k

include hfg in
/-- `π_{k+2}(|Sing P X|)` is `ℤ_(p)`-local. -/
lemma isLocal_XR_pbObj (k : ℕ) :
    LocalizationCalculus.IsLocal (SP p)
      (Additive (π_ (k + 2) (XR (pbObj p X)).carrier (XR (pbObj p X)).base)) :=
  isLocal_of_addEquiv p (AddEquiv.ofBijective (piMap (counitPt (pbObj p X)) k).toAddMonoidHom
    (piMap_bijective_of_weq _ (isCubicalWeakEquivalence_counitPt _) k)).symm
    (isLocal_pbObj p X hfg k)

include hfg in
/-- **Leg (c) is a weak equivalence.** -/
theorem weq_zzC : IsCubicalWeakEquivalence (lsHom.{u} (SP p) (singMapPt (thetaPt p X))).toFun := by
  let Y := XR X
  let P := pbObj p X
  let θ := thetaPt p X
  let g := singMapPt θ
  have := simplyConnected_XR X
  have : SimplyConnectedSpace (XR Y).carrier := simplyConnected_XR Y
  have := simplyConnected_pbObj p X hfg
  have : SimplyConnectedSpace (XR P).carrier := simplyConnected_XR P
  have hW := isClosedHEP_XR Y
  have hWc := hasPointedCWType_XR Y
  have hV := isClosedHEP_XR P
  have hVc := hasPointedCWType_XR P
  have : SimplyConnectedSpace (lsPt.{u} (SP p) (XR Y)).carrier :=
    (NilpotentLocalization.localization_values (SP p) (XR Y) hW hWc).1
  have : SimplyConnectedSpace (lsPt.{u} (SP p) (XR P)).carrier :=
    (NilpotentLocalization.localization_values (SP p) (XR P) hV hVc).1
  refine weq_of_piMap (lsHom.{u} (SP p) g) fun k => ?_
  change Function.Bijective (lsPi (S := SP p) g k)
  obtain ⟨ψ, hψ⟩ := (fracture_completion p X hfg).2.2.2.1 k
  let eY : Additive (π_ (k + 2) (XR Y).carrier (XR Y).base) ≃ₗ[ℤ]
      Additive (π_ (k + 2) Y.carrier Y.base) :=
    LinearEquiv.ofBijective (piMap (counitPt Y) k)
      (piMap_bijective_of_weq _ (isCubicalWeakEquivalence_counitPt _) k)
  let eQ : Additive (π_ (k + 2) (XR P).carrier (XR P).base) ≃ₗ[ℤ]
      Additive (π_ (k + 2) P.carrier P.base) :=
    LinearEquiv.ofBijective (piMap (counitPt P) k)
      (piMap_bijective_of_weq _ (isCubicalWeakEquivalence_counitPt _) k)
  let ψ' : Additive (π_ (k + 2) (XR Y).carrier (XR Y).base) ⊗[ℤ] PLocal.R p ≃+
      Additive (π_ (k + 2) (XR P).carrier (XR P).base) :=
    ((eY.rTensor (PLocal.R p)).toAddEquiv.trans ψ).trans eQ.symm.toAddEquiv
  have hψ' : ∀ a, ψ' (a ⊗ₜ 1) = piMap g k a := by
    intro a
    apply eQ.injective
    refine (eQ.apply_symm_apply (ψ (eY a ⊗ₜ 1))).trans ?_
    rw [hψ]
    change _ = piMap (counitPt P) k (piMap g k a)
    rw [← piMap_comp_apply, counitPt_square, piMap_comp_apply]
    apply Additive.toMul.injective
    exact (toMul_piMap θ k _).symm
  let φW := NilpotentLocalization.piTensorEquiv (SP p) (eP p) (XR Y) hW hWc k
  have hlocL : LocalizationCalculus.IsLocal (SP p)
      (Additive (π_ (k + 2) (LS.{u} (SP p) (XR P)) (lsBase.{u} (SP p) (XR P)))) :=
    isLocal_of_addEquiv p (NilpotentLocalization.piTensorEquiv (SP p) (eP p) (XR P) hV hVc k).toAddEquiv
      (isLocal_tensorPL p)
  have hcomp : (lsPi (S := SP p) g k).toAddMonoidHom.comp φW.toAddMonoidHom =
      (etaPi.{u} (SP p) (XR P) k).toAddMonoidHom.comp ψ'.toAddMonoidHom := by
    refine ext_of_isLocal p hlocL _ _ fun a => ?_
    change lsPi (S := SP p) g k (NilpotentLocalization.piTensor (SP p) (eP p) (XR Y) k (a ⊗ₜ 1)) =
      etaPi.{u} (SP p) (XR P) k (ψ' (a ⊗ₜ 1))
    rw [NilpotentLocalization.piTensor_tmul_one, lsPi_etaPi, hψ']
  have hη : Function.Bijective (etaPi.{u} (SP p) (XR P) k) := by
    rw [etaPi_eq p (XR P) hV hVc k]
    exact (NilpotentLocalization.piTensorEquiv (SP p) (eP p) (XR P) hV hVc k).bijective.comp
      (bijective_tmul_one p (isLocal_XR_pbObj p X hfg k))
  have hfun : (lsPi (S := SP p) g k : _ → _) = etaPi.{u} (SP p) (XR P) k ∘ ψ' ∘ φW.symm := by
    funext b
    have := DFunLike.congr_fun hcomp (φW.symm b)
    change lsPi (S := SP p) g k (φW (φW.symm b)) = _ at this
    rw [LinearEquiv.apply_symm_apply] at this
    exact this
  rw [hfun]
  exact hη.comp (ψ'.bijective.comp φW.symm.bijective)

end Zigzag

lemma zzA_app (X : PtSp.{u}) : (zzA p).app X = lsHom.{u} (SP p) (counit2 X) := rfl
lemma zzC_app (X : PtSp.{u}) : (zzC p).app X = lsHom.{u} (SP p) (singMapPt (thetaPt p X)) := rfl
lemma zzD_app (X : PtSp.{u}) : (zzD p).app X = etaHom.{u} (SP p) (XR (pbObj p X)) := rfl
lemma zzE_app (X : PtSp.{u}) : (zzE p).app X = counitPt (pbObj p X) := rfl

section Final

variable (X : PtSp.{u}) [SimplyConnectedSpace X.carrier] [T2Space X.carrier]
  [Topology.CWComplex (Set.univ : Set X.carrier)]
  (hfg : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base)))

omit hp [SimplyConnectedSpace X.carrier] [T2Space X.carrier]
  [Topology.CWComplex (Set.univ : Set X.carrier)] in
lemma piMap_counit2_bijective (k : ℕ) : Function.Bijective (piMap (counit2 X) k) := by
  have : (piMap (counit2 X) k : _ → _) = piMap (counitPt X) k ∘ piMap (counitPt (XR X)) k :=
    funext fun a => piMap_comp_apply _ _ k a
  rw [this]
  exact (piMap_bijective_of_weq _ (isCubicalWeakEquivalence_counitPt _) k).comp
    (piMap_bijective_of_weq _ (isCubicalWeakEquivalence_counitPt _) k)

/-- **Leg (a) is a weak equivalence.** -/
theorem weq_zzA : IsCubicalWeakEquivalence (lsHom.{u} (SP p) (counit2 X)).toFun := by
  have := simplyConnected_XR X
  have : SimplyConnectedSpace (XR (XR X)).carrier := simplyConnected_XR (XR X)
  exact weq_lsHom p (isClosedHEP_XR (XR X)) (hasPointedCWType_XR (XR X))
    (CWCat.isClosedHEP_singleton_univ _) (CWCat.hasPointedCWType_of_cw inferInstance _)
    (counit2 X) (piMap_counit2_bijective X)

omit [T2Space X.carrier] [Topology.CWComplex (Set.univ : Set X.carrier)] in
include hfg in
/-- **Leg (d) is a weak equivalence.** -/
theorem weq_zzD : IsCubicalWeakEquivalence (etaHom.{u} (SP p) (XR (pbObj p X))).toFun := by
  have := simplyConnected_pbObj p X hfg
  have : SimplyConnectedSpace (XR (pbObj p X)).carrier := simplyConnected_XR (pbObj p X)
  exact weq_etaHom p (XR (pbObj p X)) (isClosedHEP_XR _) (hasPointedCWType_XR _)
    (isLocal_XR_pbObj p X hfg)

include hfg in
/-- **The strictly functorial zigzag of weak equivalences**
`X_(p) ← L_(p)|Sing |Sing X|| → L_(p)|Sing P X| ← |Sing P X| → P X`, where
`P X = |Sing X|_ℚ ×^h_{(X^∧_p)_ℚ} X^∧_p` is the fracture pullback of the actual completion
`X^∧_p = |completion p (Sing X)|`. Each leg is a component of a natural transformation between
functors on pointed spaces (`zzA`, `zzC`, `zzD`, `zzE`; see `zzA_app` etc.). -/
theorem zigzag_weq :
    IsCubicalWeakEquivalence (lsHom.{u} (SP p) (counit2 X)).toFun ∧
      IsCubicalWeakEquivalence (lsHom.{u} (SP p) (singMapPt (thetaPt p X))).toFun ∧
      IsCubicalWeakEquivalence (etaHom.{u} (SP p) (XR (pbObj p X))).toFun ∧
      IsCubicalWeakEquivalence (counitPt (pbObj p X)).toFun :=
  ⟨weq_zzA p X, weq_zzC p X hfg, weq_zzD p X hfg, isCubicalWeakEquivalence_counitPt _⟩

end Final

/-! ### The Serre finite-generation proposition -/

/-- **The Serre finite-generation contract**, verbatim the proposition
`StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.FiniteHomotopyOfFiniteIntegralHomology`
(proved as `finiteHomotopyOfFiniteIntegralHomology`). -/
def SerreFGContract : Prop :=
  ∀ (X : StableAdams.ArithmeticFractureSquare.SphereDegree.PtSp.{u})
    [SimplyConnectedSpace X.carrier] [T2Space X.carrier]
    [Topology.CWComplex (Set.univ : Set X.carrier)],
    (∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of X.carrier) n)) →
    ∀ k : ℕ, Module.Finite ℤ
      (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base))

end StableAdams.ArithmeticFractureSquare.ModP
