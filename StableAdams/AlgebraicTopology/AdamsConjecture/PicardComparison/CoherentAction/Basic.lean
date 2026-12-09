module

public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ComparisonMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex
public import StableAdams.AlgebraicTopology.SimplicialNerve.UniverseLift
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.OperatorBarMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

/-- The constant raw action object for the positive rank. -/
abbrev nativeMayRawRankActionObject (m : ℕ) : NativeCofSpectrum :=
  asCofSpectrum (PtTop.sing (commonRealPointed X m))

private abbrev raw (m : ℕ) : ULiftEnr NativeCofSpectrum := nativeMayRawRankActionObject X m

private abbrev labelTop (m : ℕ) := TopCat.of (SM X (m + 1))

private abbrev labelSing (m q : ℕ) (g : C(simplexParameter q, SM X (m + 1))) :=
  ((labelTop X m).toSSetObjEquivSet (op ⦋q⦌)).symm g

private abbrev LabelMap (m : ℕ) :=
  TopCat.toSSet.obj (labelTop X m) ⟶ (raw X m ⟶[SSet.{1}] raw X m)

/-- The pointwise laws of the labelled spectrum families needed to
assemble a chain in the diagonal nerve. -/
structure NativeMayRawRankLabelLaws (m : ℕ) (label : LabelMap X m) : Prop where
  map_one (q : ℕ) :
    label.app (op ⦋q⦌) (labelSing X m q (ContinuousMap.const _ 1)) = lid q (raw X m)
  map_mul (q : ℕ) (a b c : C(simplexParameter q, SM X (m + 1)))
      (w : ∀ z, c z = a z * b z) :
    label.app (op ⦋q⦌) (labelSing X m q c) =
      lcomp q (label.app (op ⦋q⦌) (labelSing X m q a)) (label.app (op ⦋q⦌) (labelSing X m q b))

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
/-- The actual monoid label of an interval of a singular rank simplex. -/
def nativeMayRankIntervalLabel {k q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌)
    {i j : Fin (q + 1)} (f : i ⟶ j) : C(simplexParameter q, SM X k) :=
  ⟨fun t => (show PUnit.{2} × SM X k from
      KArrowCat.arr (selfEqRankParamChain X k s t) i j (leOfHom f)).2,
    continuous_snd.comp (continuous_kspace_val.comp
      ((KArrowCat.continuous_arr ((j : ℕ) - i) i j (leOfHom f)
        (Nat.add_sub_cancel' (leOfHom f)).symm).comp (selfEqRankParamChain X k s).continuous))⟩

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
private theorem intervalLabel_id {k q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌) (i : Fin (q + 1)) :
    nativeMayRankIntervalLabel X s (𝟙 i) = ContinuousMap.const _ 1 := by
  ext t
  let F := selfEqRankParamChain X k s t
  exact congrArg (fun f : F.obj i ⟶ F.obj i =>
    (show PUnit.{2} × SM X k from f.val).2) (F.map_id i)

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
private theorem intervalLabel_comp {k q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌)
    {i j l : Fin (q + 1)} (f : i ⟶ j) (g : j ⟶ l) (t : simplexParameter q) :
    nativeMayRankIntervalLabel X s (f ≫ g) t =
      nativeMayRankIntervalLabel X s f t * nativeMayRankIntervalLabel X s g t := by
  change (show PUnit.{2} × SM X k from ((selfEqRankParamChain X k s t).map (f ≫ g)).val).2 = _
  let F := selfEqRankParamChain X k s t
  exact congrArg (fun v : F.obj i ⟶ F.obj l =>
    (show PUnit.{2} × SM X k from v.val).2) (F.map_comp f g)

private abbrev simplexParameterMap {q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) :
    C(simplexParameter r, simplexParameter q) :=
  ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
theorem nativeMayRankIntervalLabel_restriction {k q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (selfEqRankSing X k) _⦋q⦌) {i j : Fin (r + 1)} (f : i ⟶ j) :
    nativeMayRankIntervalLabel X ((selfEqRankSing X k).map θ.op s) f =
      (nativeMayRankIntervalLabel X s
        (homOfLE (θ.toOrderHom.monotone (leOfHom f)))).comp (simplexParameterMap θ) :=
  ContinuousMap.ext fun t => by
    change (show PUnit.{2} × SM X k from KArrowCat.arr
      (selfEqRankParamChain X k ((selfEqRankSing X k).map θ.op s) t) i j (leOfHom f)).2 = _
    rw [show selfEqRankParamChain X k ((selfEqRankSing X k).map θ.op s) t =
        (selfEqRankMonoidAction X k).actionCat.levelMap θ
          (selfEqRankParamChain X k s (simplexParameterMap θ t)) from
      congrArg ((selfEqRankMonoidAction X k).actionCat.levelMap θ)
        (TopCat.toSSetObjEquivSet_naturality_apply θ s t)]
    rfl

variable {X} {m : ℕ} {label : LabelMap X m} (laws : NativeMayRawRankLabelLaws X m label)

/-- The diagonal chain at a singular simplex, with the actual labelled
family on every interval. -/
def nativeMayRawRankLabelChain {q : ℕ} (s : (selfEqRankSing X (m + 1)) _⦋q⦌) :
    ComposableArrows (Lvl (ULiftEnr NativeCofSpectrum) q) q where
  obj _ := ⟨raw X m⟩
  map f := label.app (op ⦋q⦌) (labelSing X m q (nativeMayRankIntervalLabel X s f))
  map_id i := by
    change _ = lid q (raw X m)
    rw [intervalLabel_id]
    exact laws.map_one q
  map_comp f g := laws.map_mul q _ _ _ (intervalLabel_comp X s f g)

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
private theorem singLabel_restriction {q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (g : C(simplexParameter q, SM X (m + 1))) :
    labelSing X m r (g.comp (simplexParameterMap θ)) =
      (TopCat.toSSet.obj (labelTop X m)).map θ.op (labelSing X m q g) := by
  apply ((labelTop X m).toSSetObjEquivSet (op ⦋r⦌)).injective
  ext t
  exact ((congrArg (fun f : C(simplexParameter q, SM X (m + 1)) => f (simplexParameterMap θ t))
      (Equiv.apply_symm_apply ((labelTop X m).toSSetObjEquivSet (op ⦋q⦌)) g)).symm).trans
    (TopCat.toSSetObjEquivSet_naturality_apply θ (labelSing X m q g) t).symm

/-- Applying the raw labels gives a map to the actual diagonal enriched nerve. -/
def nativeMayRawRankActionDiagonal : selfEqRankSing X (m + 1) ⟶ D (ULiftEnr NativeCofSpectrum) where
  app U := ↾fun s => nativeMayRawRankLabelChain laws (q := U.unop.len) s
  naturality {U V} θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨⟨q⟩⟩ := U
    obtain ⟨⟨r⟩⟩ := V
    change nativeMayRawRankLabelChain laws ((selfEqRankSing X (m + 1)).map θ s) =
      FreeChain.pullChain θ.unop (nativeMayRawRankLabelChain laws s)
    refine Functor.hext (fun _ => rfl) fun i j f => ?_
    apply heq_of_eq
    let g := nativeMayRankIntervalLabel X s (homOfLE (θ.unop.toOrderHom.monotone (leOfHom f)))
    change label.app (op ⦋r⦌)
        (labelSing X m r (nativeMayRankIntervalLabel X ((selfEqRankSing X (m + 1)).map θ s) f)) =
      (raw X m ⟶[SSet.{1}] raw X m).map θ (label.app (op ⦋q⦌) (labelSing X m q g))
    exact (congrArg (fun b => label.app (op ⦋r⦌) (labelSing X m r b))
        (nativeMayRankIntervalLabel_restriction X θ.unop s f)).trans
      ((congrArg (label.app (op ⦋r⦌)) (singLabel_restriction θ.unop g)).trans
        (NatTrans.naturality_apply label θ (labelSing X m q g)))

/-- The pure action endpoint is the diagonal of the actual labelled chains
followed by the coherent comparison and the universe identification. -/
def nativeMayRawRankActionOfLabel : selfEqRankSing X (m + 1) ⟶ hcNerve.{0, 1} NativeCofSpectrum :=
  nativeMayRawRankActionDiagonal laws ≫ FreeChain.eta ≫ (CoherentNerveUniverseLift.ulNerveIso.{0, 1} NativeCofSpectrum).hom

theorem nativeMayRawRankActionOfLabel_app {q : ℕ} (s : (selfEqRankSing X (m + 1)) _⦋q⦌) :
    (nativeMayRawRankActionOfLabel laws).app (op ⦋q⦌) s =
      CoherentNerveUniverseLift.lowerF (FreeChain.eta.app (op ⦋q⦌) (nativeMayRawRankLabelChain laws s)) := rfl

theorem nativeMayRawRankActionOfLabel_obj {q : ℕ} (s : (selfEqRankSing X (m + 1)) _⦋q⦌) (t : T.{0} q) :
    ((nativeMayRawRankActionOfLabel laws).app (op ⦋q⦌) s).obj t =
      nativeMayRawRankActionObject X m := rfl

set_option maxHeartbeats 1000000 in
/-- The pure action endpoint for the actual unreplaced suspension
families of the geometric May labels. -/
def nativeMayRawRankAction (m : ℕ)
    (laws : NativeMayRawRankLabelLaws X m (nativePositiveEnrichedSingMap X m)) :
    selfEqRankSing X (m + 1) ⟶ hcNerve.{0, 1} NativeCofSpectrum :=
  nativeMayRawRankActionOfLabel laws

end StableAdams.EvenPicardSpectrum.MayRectification
