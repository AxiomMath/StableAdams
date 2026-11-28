module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.FreePair
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.Naturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transport of degreewise localizations along isomorphisms; total markings

Generic, for simplicial categories `C, C'` (`Type u`, `Category.{u}`) and simplicial sets:

* **`isIso_map_of_inv`**, `weak_map_of_inv`: a simplicial functor with a two-sided inverse is a
  homwise isomorphism;
* `SMap_congr`, **`SMap_weak_of_inv`**: `S(F)` is a homwise weak equivalence when `F` has a
  two-sided inverse carrying the markings back;

* `rigS_comp`, `rigS_id`: functoriality of `𝔖` on the Mathlib simplicial categories;
* `AllMarked`, `markL_id_all`, `markF_all`: total markings, e.g. `markL (𝟙 K)`;
* **`markF_sq`**: for a commutative square `i ≫ g = f ≫ i₂` of monomorphisms bijective on
  vertices, `𝔖 g` carries `markL i` into `markL i₂`.
-/

open CategoryTheory Limits Simplicial Opposite SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TotalMarkingReduction

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

section Inverse

variable {O P : Type*} [EnrichedCategory SSet.{u} O] [EnrichedCategory SSet.{u} P]

lemma map_cast_heq (F : EnrichedFunctor SSet.{u} O P) {a b a' b' : O} (ha : a' = a)
    (hb : b' = b) {m : SimplexCategoryᵒᵖ} (x : (EnrichedCategory.Hom (V := SSet.{u}) a' b').obj m) :
    HEq ((F.map a b).app m (cast (by subst ha hb; rfl) x)) ((F.map a' b').app m x) := by
  subst ha hb; rfl

/-- **A simplicial functor with a two-sided inverse is a homwise isomorphism.** -/
theorem isIso_map_of_inv (F : EnrichedFunctor SSet.{u} O P) (G : EnrichedFunctor SSet.{u} P O)
    (hFG : F.comp SSet.{u} G = EnrichedFunctor.id SSet.{u} O)
    (hGF : G.comp SSet.{u} F = EnrichedFunctor.id SSet.{u} P) (a b : O) : IsIso (F.map a b) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  have hobj : ∀ c : O, G.obj (F.obj c) = c := fun c => by
    have := congrArg (fun H : EnrichedFunctor SSet.{u} O O => H.obj c) hFG
    exact this
  constructor
  · intro x y hxy
    have h1 := fmap_heq_of_eq hFG a b x
    have h2 := fmap_heq_of_eq hFG a b y
    have h3 : ((F.comp SSet.{u} G).map a b).app m x = ((F.comp SSet.{u} G).map a b).app m y := by
      change (G.map _ _).app m ((F.map a b).app m x) = (G.map _ _).app m ((F.map a b).app m y)
      rw [hxy]
    rw [h3] at h1
    exact eq_of_heq (h1.symm.trans h2)
  · intro z
    let x0 := (G.map (F.obj a) (F.obj b)).app m z
    let x : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj m :=
      cast (by rw [hobj a, hobj b]) x0
    refine ⟨x, eq_of_heq ?_⟩
    refine (map_cast_heq F (hobj a) (hobj b) x0).trans ?_
    exact fmap_heq_of_eq hGF (F.obj a) (F.obj b) z

theorem weak_map_of_inv (F : EnrichedFunctor SSet.{u} O P) (G : EnrichedFunctor SSet.{u} P O)
    (hFG : F.comp SSet.{u} G = EnrichedFunctor.id SSet.{u} O)
    (hGF : G.comp SSet.{u} F = EnrichedFunctor.id SSet.{u} P) (a b : O) :
    SSetW.IsWeakEquivalence (F.map a b) :=
  haveI := isIso_map_of_inv F G hFG hGF a b
  SSetW.isWeakEquivalence_of_isIso _

end Inverse

section SMapInv

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] {M : DegMarking C}
  {C' : Type u} [Category.{u} C'] [SimplicialCategory C'] {M' : DegMarking C'}

lemma SMap_congr {F F' : EnrichedFunctor SSet.{u} C C'} (h : F = F') (hF : MarkF M M' F)
    (hF' : MarkF M M' F') : SMap F hF = SMap F' hF' := by
  subst h; rfl

/-- **`S(F)` is a homwise weak equivalence when `F` has an inverse carrying the markings back.** -/
theorem SMap_weak_of_inv (F : EnrichedFunctor SSet.{u} C C') (G : EnrichedFunctor SSet.{u} C' C)
    (hF : MarkF M M' F) (hG : MarkF M' M G)
    (hFG : F.comp SSet.{u} G = EnrichedFunctor.id SSet.{u} C)
    (hGF : G.comp SSet.{u} F = EnrichedFunctor.id SSet.{u} C') (a b : SCatM M) :
    SSetW.IsWeakEquivalence ((SMap F hF).map a b) := by
  refine weak_map_of_inv (SMap F hF) (SMap G hG) ?_ ?_ a b
  · rw [← SMap_comp, SMap_congr hFG _ markF_id, SMap_id]
  · rw [← SMap_comp, SMap_congr hGF _ markF_id, SMap_id]

end SMapInv

section Rig

variable {K K' K'' : SSet.{u}}

/-- A simplicial functor of `Rig`'s read on the Mathlib simplicial categories. -/
def toRS (F : EnrichedFunctor SSet.{u} (Rig K) (Rig K')) :
    EnrichedFunctor SSet.{u} (RigS K) (RigS K') where
  obj X := ForgetEnrichment.of _ (F.obj (ForgetEnrichment.to _ X))
  map X Y := F.map (ForgetEnrichment.to _ X) (ForgetEnrichment.to _ Y)
  map_id _ := F.map_id _
  map_comp _ _ _ := F.map_comp _ _ _

lemma rigS_comp (g : K ⟶ K') (g' : K' ⟶ K'') :
    rigS (g ≫ g') = (rigS g).comp SSet.{u} (rigS g') := by
  change toRS (rigMap (g ≫ g')) = _
  rw [rigMap_comp]
  rfl

lemma rigS_id (K : SSet.{u}) : rigS (𝟙 K) = EnrichedFunctor.id SSet.{u} (RigS K) := by
  change toRS (rigMap (𝟙 K)) = _
  rw [rigMap_id]
  rfl

lemma rigS_inv (e : K ≅ K') : (rigS e.hom).comp SSet.{u} (rigS e.inv) =
    EnrichedFunctor.id SSet.{u} (RigS K) := by
  rw [← rigS_comp, e.hom_inv_id, rigS_id]

lemma rigS_inv' (e : K ≅ K') : (rigS e.inv).comp SSet.{u} (rigS e.hom) =
    EnrichedFunctor.id SSet.{u} (RigS K') := by
  rw [← rigS_comp, e.inv_hom_id, rigS_id]

end Rig

section Total

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- A degreewise marking containing every arrow. -/
def AllMarked (M : DegMarking C) : Prop := ∀ (q : ℕ) {x y : Deg C q} (f : x ⟶ y), M.U q f

lemma markF_all {C' : Type u} [Category.{u} C'] [SimplicialCategory C'] (M : DegMarking C)
    {M' : DegMarking C'} (hM' : AllMarked M') (F : EnrichedFunctor SSet.{u} C C') :
    MarkF M M' F := fun q _ _ _ _ => hM' q _

lemma idK_surj (K : SSet.{u}) : Function.Surjective (NatTrans.app (𝟙 K) (op ⦋0⦌)) := fun v => ⟨v, rfl⟩

/-- **The total marking `markL (𝟙 K)`.** -/
abbrev tot (K : SSet.{u}) : DegMarking (RigS K) := markL (𝟙 K) (idK_surj K)

lemma markL_id_all (K : SSet.{u}) : AllMarked (tot K) := fun _ _ _ _ b _ => ⟨b.τ, rfl⟩

/-- A marking `markL i` is total as soon as `i` is surjective in every degree. -/
lemma markL_all_of_surj {K L : SSet.{u}} (i : L ⟶ K) [Mono i]
    (hs : Function.Surjective (i.app (op ⦋0⦌)))
    (hall : ∀ n : ℕ, Function.Surjective (i.app (op ⦋n⦌))) : AllMarked (markL i hs) :=
  fun _ _ _ _ b _ => hall _ b.τ

end Total

section Square

variable {L K L₂ K₂ : SSet.{u}} (i : L ⟶ K) [Mono i] (hs : Function.Surjective (i.app (op ⦋0⦌)))
  (f : L ⟶ L₂) (i₂ : L₂ ⟶ K₂) [Mono i₂] (hs₂ : Function.Surjective (i₂.app (op ⦋0⦌)))
  (g : K ⟶ K₂)

/-- **`𝔖 g` carries `𝔖 L` into `𝔖 L₂` for a commutative square `i ≫ g = f ≫ i₂`.** -/
theorem markF_sq (hsq : i ≫ g = f ≫ i₂) : MarkF (markL i hs) (markL i₂ hs₂) (rigS g) := by
  intro q x y φ hφ
  obtain ⟨x0⟩ := x
  obtain ⟨y0⟩ := y
  obtain ⟨x', rfl⟩ := hs x0
  obtain ⟨y', rfl⟩ := hs y0
  obtain ⟨w, hw⟩ := markLq_lift (i := i) (q := q)
    (φ : mkO K q (i.app _ x') ⟶ mkO K q (i.app _ y')) hφ
  change markLq i₂ q (((rigMap g).map _ _).app (op ⦋q⦌) φ)
  rw [← hw]
  have e1 := eq_of_heq (fmap_heq_of_eq (rigMap_comp i g) (Rig.mk x') (Rig.mk y')
    (m := op ⦋q⦌) w)
  have e2 := eq_of_heq (fmap_heq_of_eq (rigMap_comp f i₂) (Rig.mk x') (Rig.mk y')
    (m := op ⦋q⦌) w)
  change markLq i₂ q
    ((((rigMap i).comp SSet.{u} (rigMap g)).map (Rig.mk x') (Rig.mk y')).app (op ⦋q⦌) w)
  rw [← e1]
  have e3 : HEq (((rigMap (i ≫ g)).map (Rig.mk x') (Rig.mk y')).app (op ⦋q⦌) w)
      (((rigMap (f ≫ i₂)).map (Rig.mk x') (Rig.mk y')).app (op ⦋q⦌) w) :=
    fmap_heq_of_eq (congrArg rigMap hsq) _ _ w
  have hx : (i ≫ g).app _ x' = (f ≫ i₂).app _ x' := congrArg (fun h => h.app _ x') hsq
  have hy : (i ≫ g).app _ y' = (f ≫ i₂).app _ y' := congrArg (fun h => h.app _ y') hsq
  have key : ∀ b ∈ nfl (((rigMap (f ≫ i₂)).map (Rig.mk x') (Rig.mk y')).app (op ⦋q⦌) w :
      mkO K₂ q ((f ≫ i₂).app _ x') ⟶ mkO K₂ q ((f ≫ i₂).app _ y')), InL i₂ b := by
    rw [e2]
    exact markLq_rigMap (i := i₂) (q := q) _ _ _
  intro b hb
  refine key b ?_
  have e4 := nfl_heq hx hy _ _ e3
  exact e4 ▸ hb

end Square

end StableAdams.GammaSpaceHomotopyTheory.TotalMarkingReduction
