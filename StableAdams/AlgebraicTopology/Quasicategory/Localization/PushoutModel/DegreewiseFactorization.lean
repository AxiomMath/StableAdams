module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.StrictComparison
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.Naturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JClassCoherentNerve
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The factorization `κ_S = σ_M ∘ γ_M` through a degreewise localization of `𝔖 N C`

For `X : Cat.{u, u}`, `W` multiplicative, `A = 𝔖 N C` (`RigS (nerve X)`) and any degreewise
marking `M` of `A` containing the edge letters `⟨w⟩` of the marked simplices (`hM`) and carried
by `σ_C`'s adjunct `𝔖 N C ⥤ R_• C` into `R_• W` (`hσ`):

* `kappaM M hM : K_W ⟶ N_hc S(A, M)`: on `N C` the unit followed by `N_hc ℓ_M`, on each `J` the
  strict inverse of `ℓ_0⟨w⟩` in `S(A, M)_0`; `gammaM` its strict adjunct `𝔖K_W ⥤ S(A, M)`;
* `sigmaM M hσ = S(σ) : S(A, M) ⥤ S(C, W)` (`SMap`);
* **`gammaM_sigmaM`**: `γ_M ⋙ σ_M` is exactly the strict adjunct of `κ_S`;
* generic: `nTC_natural` (naturality of `N D ⟶ N_hc D` along simplicial functors of
  degreewise localizations, through their ordinary functors `ordS`), `isoFun_comp`.

Nothing here uses the hammock or full-localization universal property.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest
  StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification
  StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat

section Generic
variable {C : Type u} [Category.{u} C] [SimplicialCategory C] {M : DegMarking C}
  {C' : Type u} [Category.{u} C'] [SimplicialCategory C'] {M' : DegMarking C'}

lemma homEquiv'_SCM {a b : SCatM M} (f : a ⟶ b) :
    SimplicialCategory.homEquiv' a b f = f := by
  change (Lop M (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).map f = f
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from SimplexCategory.const_eq_id]
  exact Lop_id_map _ 0 f

lemma unitHomEquiv_symm_comp {K L : SSet.{u}} (v : K _⦋0⦌) (g : K ⟶ L) :
    (SSet.unitHomEquiv K).symm v ≫ g = (SSet.unitHomEquiv L).symm (g.app _ v) := by
  ext n x
  change g.app n (K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v) =
    L.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (g.app _ v)
  exact ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) v

lemma eHomEquiv_eq {D : Type u} [Category.{u} D] [SimplicialCategory D] {a b : D} (f : a ⟶ b) :
    eHomEquiv SSet.{u} f = (SSet.unitHomEquiv _).symm (homEquiv' a b f) := by
  change _ = (SSet.unitHomEquiv _).symm ((SSet.unitHomEquiv _) (eHomEquiv SSet.{u} f))
  rw [Equiv.symm_apply_apply]

/-- The ordinary functor `S(C,U) ⥤ S(C',U')` of a simplicial functor (degree `0`). -/
def ordS (G : EnrichedFunctor SSet.{u} (SCatM M) (SCatM M')) : SCatM M ⥤ SCatM M' where
  obj := G.obj
  map {a b} f := ((G.map a b).app (op ⦋0⦌) f : _)
  map_id a := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id a) (op ⦋0⦌)) PUnit.unit
    exact this
  map_comp {a b c} f g := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp a b c) (op ⦋0⦌))
      (show ((SimplicialCategory.sHom a b) ⊗ (SimplicialCategory.sHom b c)).obj (op ⦋0⦌) from (f, g))
    exact this

/-- **Naturality of `N C ⟶ N_hc C` along simplicial functors of degreewise localizations.** -/
theorem nTC_natural (G : EnrichedFunctor SSet.{u} (SCatM M) (SCatM M')) :
    MappingComplexComponents.nerveToCoherent (SCatM M) ≫ nhcMap G =
      nerveMap (ordS G) ≫ MappingComplexComponents.nerveToCoherent (SCatM M') := by
  ext K x
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  by_cases h : i.as ≤ j.as
  · change (MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain x) i j ≫ G.map _ _) ≫ 𝟙 _ =
      MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain ((nerveMap (ordS G)).app K x)) i j
    rw [Category.comp_id, MappingComplexComponents.chainMap_of_le _ h, MappingComplexComponents.chainMap_of_le _ h, Category.assoc, eHomEquiv_eq,
      eHomEquiv_eq, unitHomEquiv_symm_comp]
    congr 2
    rw [homEquiv'_SCM, homEquiv'_SCM]
    rfl
  · exact MappingComplexComponents.hom_ext_of_not_le h _ _

end Generic

section Edge
variable {X : Cat.{u, u}} {W : MorphismProperty X}

abbrev eE (w : WIdx X W) : (SimplicialNerve (RigS (nerve X))) _⦋1⦌ := (eta (nerve X)).app (op ⦋1⦌) w.1
abbrev ea (w : WIdx X W) : RigS (nerve X) := (eE w).obj StandardLocalizationComparison.CohNerve.t0
abbrev eb (w : WIdx X W) : RigS (nerve X) := (eE w).obj StandardLocalizationComparison.CohNerve.t1

def eW (w : WIdx X W) : (toDeg 0 (ea w) : Deg (RigS (nerve X)) 0) ⟶ toDeg 0 (eb w) :=
  ((eE w).map StandardLocalizationComparison.CohNerve.t0 StandardLocalizationComparison.CohNerve.t1).app (op ⦋0⦌) StandardLocalizationComparison.CohNerve.p01

variable [W.IsMultiplicative]

omit [W.IsMultiplicative] in
lemma sigmaAdj_eW (w : WIdx X W) :
    HEq ((degFun (AdjunctDwyerKanEquivalence.sigmaAdj X) 0).map (eW w)) (StandardLocalizationComparison.StdLocEq.sv X (w.1 : ComposableArrows X 1).hom) := by
  have := fmap_heq_of_eq (iota_comp_ext (sigma X) w.1) StandardLocalizationComparison.CohNerve.t0 StandardLocalizationComparison.CohNerve.t1
    (m := op ⦋0⦌) StandardLocalizationComparison.CohNerve.p01
  refine this.trans ?_
  have e : (w.1 : ComposableArrows X 1) = ComposableArrows.mk₁ (w.1 : ComposableArrows X 1).hom :=
    (ComposableArrows.mk₁_hom _).symm
  have h1 := congr_arg_heq (fun F : ComposableArrows X 1 =>
    (((sigma X).app (op ⦋1⦌) F).map StandardLocalizationComparison.CohNerve.t0 StandardLocalizationComparison.CohNerve.t1).app (op ⦋0⦌)
      StandardLocalizationComparison.CohNerve.p01) e
  refine h1.trans ?_
  have h2 : ∀ {a b : X} (f : a ⟶ b), (((sigma X).app (op ⦋1⦌) (ComposableArrows.mk₁ f)).map
      StandardLocalizationComparison.CohNerve.t0 StandardLocalizationComparison.CohNerve.t1).app (op ⦋0⦌) StandardLocalizationComparison.CohNerve.p01 =
        StandardLocalizationComparison.StdLocEq.sv X f := fun f => rfl
  exact heq_of_eq (h2 _)

end Edge

section MarkU
variable {X : Cat.{u, u}} {W : MorphismProperty X} [W.IsMultiplicative]

omit [W.IsMultiplicative] in
lemma sigmaAdj_eW' (w : WIdx X W) :
    (degFun (AdjunctDwyerKanEquivalence.sigmaAdj X) 0).map (eW w) = StandardLocalizationComparison.StdLocEq.sv X (w.1 : ComposableArrows X 1).hom :=
  eq_of_heq (sigmaAdj_eW w)

end MarkU

section Kappa
variable {X : Cat.{u, u}} {W : MorphismProperty X} (M : DegMarking (RigS (nerve X)))
  (hM : ∀ w : WIdx X W, M.U 0 (eW w))

/-- `ℓ_0⟨w⟩` in `S(𝔖NC, M)_0`. -/
abbrev lvM (w : WIdx X W) : toS M (ea w) ⟶ toS M (eb w) := (M.U 0).Q.map (eW w)

include hM in
/-- **`ℓ_0⟨w⟩` as an isomorphism** of the ordinary category of `S(𝔖NC, M)`. -/
def wIsoM (w : WIdx X W) : toS M (ea w) ≅ toS M (eb w) :=
  haveI hI : IsIso ((M.U 0).Q.map (eW w)) := MorphismProperty.Q_inverts (M.U 0) _ (hM w)
  { hom := lvM M w
    inv := @inv (M.U 0).Localization _ _ _ ((M.U 0).Q.map (eW w)) hI
    hom_inv_id := @IsIso.hom_inv_id _ _ _ _ _ hI
    inv_hom_id := @IsIso.inv_hom_id _ _ _ _ _ hI }

include hM in
/-- The strict extension over `J`. -/
def jM (w : WIdx X W) : J.{u} ⟶ SimplicialNerve (SCatM M) :=
  jNerve (isoFun (wIsoM M hM w) : 𝒥.{u} ⥤ SCatM M) ≫ MappingComplexComponents.nerveToCoherent (SCatM M)

include hM in
lemma jM_ΔJ (w : WIdx X W) : ΔJ ≫ jM M hM w = wE w ≫ eta (nerve X) ≫ nhcMap (lFun M) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, jM, comp_app, ConcreteCategory.comp_apply,
    jNerve_ΔJ]
  have hw : SSet.yonedaEquiv (wE w) = w.1 := by simp only [wE, Equiv.apply_symm_apply]
  rw [hw]
  refine StandardLocalizationComparison.CohNerve.nhc1_ext _ _ ?_ StandardLocalizationComparison.CohNerve.p01 (heq_of_eq ?_)
  · funext i
    obtain ⟨⟨i, hi⟩⟩ := i
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · refine (StandardLocalizationComparison.CohNerve.nTC_vertex _).trans ?_
    exact homEquiv'_SCM _

include hM in
/-- **`κ_M : K_W ⟶ N_hc S(𝔖NC, M)`.** -/
def kappaM : KW X W ⟶ SimplicialNerve (SCatM M) :=
  descKW (eta (nerve X) ≫ nhcMap (lFun M)) (fun w => jM M hM w) (fun w => (jM_ΔJ M hM w).symm)

include hM in
/-- **`γ_M : 𝔖K_W ⥤ S(𝔖NC, M)`**, the strict adjunct of `κ_M`. -/
def gammaM : EnrichedFunctor SSet.{u} (RigS (KW X W)) (SCatM M) := AdjunctDwyerKanEquivalence.extS (kappaM M hM)

end Kappa

section IsoFunNat
variable {C D : Type u} [Category.{u} C] [Category.{u} D] {a b : C} (e : a ≅ b) (F : C ⥤ D)

lemma isoFun_comp : isoFun e ⋙ F = isoFun (F.mapIso e) := by
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j _ => ?_
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i <;> fin_cases j <;> simp [isoFun, isoM, isoO] <;>
      first | rfl | exact (Category.id_comp _).symm

lemma jNerve_comp (G : 𝒥.{u} ⥤ C) : jNerve G ≫ nerveMap F = jNerve (G ⋙ F) := rfl

end IsoFunNat

section Sigma
variable {X : Cat.{u, u}} {W : MorphismProperty X} [W.IsMultiplicative]
  (M : DegMarking (RigS (nerve X))) (hM : ∀ w : WIdx X W, M.U 0 (eW w))
  (hσ : MarkF M (markR X W) (AdjunctDwyerKanEquivalence.sigmaAdj X))

/-- **`σ_M : S(𝔖NC, M) ⥤ S(C, W)`**, induced by `σ_C`'s adjunct. -/
def sigmaM : EnrichedFunctor SSet.{u} (SCatM M) (SC X W) := SMap (AdjunctDwyerKanEquivalence.sigmaAdj X) hσ

lemma sigmaM_wIso (w : WIdx X W) : (ordS (sigmaM M hσ)).mapIso (wIsoM M hM w) = wIso w := by
  ext
  change (Ln ((AdjunctDwyerKanEquivalence.sigmaAdj X).comp SSet.{u} (lFun (markR X W))) (inverts_Fl _ hσ) 0).map
    ((M.U 0).Q.map (eW w)) = (wIso w).hom
  rw [Ln_map_Q]
  change ((markR X W).U 0).Q.map ((degFun (AdjunctDwyerKanEquivalence.sigmaAdj X) 0).map (eW w)) = _
  rw [sigmaAdj_eW']
  rfl

theorem kappaM_sigmaM : kappaM M hM ≫ nhcMap (sigmaM M hσ) = kappaS X W := by
  apply KW_hom_ext
  · calc kIn X W ≫ kappaM M hM ≫ nhcMap (sigmaM M hσ)
        = (eta (nerve X) ≫ nhcMap (lFun M)) ≫ nhcMap (sigmaM M hσ) := by
          rw [← Category.assoc, kappaM, kIn_descKW]
      _ = eta (nerve X) ≫ nhcMap ((lFun M).comp SSet.{u} (sigmaM M hσ)) := by
          rw [nhcMap_comp]; rfl
      _ = eta (nerve X) ≫ nhcMap ((AdjunctDwyerKanEquivalence.sigmaAdj X).comp SSet.{u} (lFun (markR X W))) := by
          rw [sigmaM, SMap_l]
      _ = (eta (nerve X) ≫ nhcMap (AdjunctDwyerKanEquivalence.sigmaAdj X)) ≫ nhcMap (lFun (markR X W)) := by
          rw [nhcMap_comp]; rfl
      _ = kIn X W ≫ kappaS X W := by
          rw [kappaS_kIn]
          exact congrArg (· ≫ nhcMap (lFun (markR X W))) (AdjunctDwyerKanEquivalence.eta_hcF_extS (sigma X))
  · intro w
    rw [← Category.assoc, kappaM, jIn_descKW, kappaS_jIn, jM, Category.assoc, nTC_natural,
      ← Category.assoc, jNerve_comp, isoFun_comp, sigmaM_wIso]
    rfl

/-- **`γ_M ⋙ σ_M` is the strict adjunct of `κ_S`.** -/
theorem gammaM_sigmaM :
    (gammaM M hM).comp SSet.{u} (sigmaM M hσ) = AdjunctDwyerKanEquivalence.extS (kappaS X W) := by
  apply eqS_of_eta
  rw [AdjunctDwyerKanEquivalence.eta_hcF_extS, ← kappaM_sigmaM M hM hσ]
  change eta (KW X W) ≫ nhcMap ((gammaM M hM).comp SSet.{u} (sigmaM M hσ)) = _
  rw [nhcMap_comp]
  exact congrArg (· ≫ nhcMap (sigmaM M hσ)) (AdjunctDwyerKanEquivalence.eta_hcF_extS (kappaM M hM))

end Sigma

end StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
