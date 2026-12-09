module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.OpenRestriction
public import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EtaleLocalHomeomorph
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.Pointed
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPoints
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Zariski-local gluing of Riemann existence

Let `Z : Over Spec ℂ` be locally of finite type and let `O i` (`i : ι`) be opens covering `Z` with
`RiemannExistenceAffine (opOver Z (O i))` for each `i`. Fix a finite surjective covering
`f : E → Pt Z`.

* `GIdx O`: the affine opens contained in some `O i`, preordered by inclusion. They form a basis
  (`isBasis_gIdx`), hence a locally directed open cover `gCover O`;
* `algAt`: for `U : GIdx O`, the restriction to `U` of a chosen algebraization over `O i` (`restrictAlg`); `gTrans`: the transitions (`exists_trans`, unique by `isTrans_unique`);
* `gData`: the relative gluing datum (Mathlib `Scheme.Cover.RelativeGluingData`) with functor
  `U ↦ (algAt U).V` and natural transformation `(algAt U).g`. It is equifibered by the cartesian
  transition squares;
* `gTotal`, `gMap : gTotal ⟶ Z`: the glued cover. Finiteness, étaleness and scheme surjectivity hold
  locally on the target (`isPullback_natTrans_ι_toBase`);
* `gPt : Pt gTotal → E`, chartwise `(algAt U).e`. It is well defined by the transitions
  (`gChart_agree`), continuous, bijective and over `Pt Z`, giving `gHomeo`;
* **`riemannExistenceAffine_of_opens`**: Riemann existence for the opens of a cover implies it for `Z`;
* **`riemannExistenceAffine_of_openImmersions`**: the contract form, for open immersions
  `j i : W i ⟶ Z` from affine `W i` that jointly cover `Z`.

The local Riemann-existence inputs are explicit hypotheses. Empty `Z` and empty covers are covered,
as are disconnected and nonreduced `Z`; no constant rank is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

section glue

variable {Z : Over SpecC} {ι : Type} (O : ι → Z.left.Opens)

/-- The affine opens contained in some `O i`. -/
def GIdx : Type := {U : Z.left.Opens // IsAffineOpen U ∧ ∃ i, U ≤ O i}

instance : Preorder (GIdx O) := Subtype.preorder _

variable {O} (hcover : ∀ z : Z.left, ∃ i, z ∈ O i)

include hcover in
lemma exists_gIdx {W : Z.left.Opens} {z : Z.left} (hz : z ∈ W) :
    ∃ U : GIdx O, z ∈ U.1 ∧ U.1 ≤ W := by
  obtain ⟨i, hi⟩ := hcover z
  obtain ⟨V, hV, hzV, hVW⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.left.isBasis_affineOpens) (show z ∈ W ⊓ O i from ⟨hz, hi⟩)
  exact ⟨⟨V, hV, i, hVW.trans inf_le_right⟩, hzV, hVW.trans inf_le_left⟩

include hcover in
/-- **The locally directed cover by affine opens inside the `O i`.** -/
def gCover : Z.left.OpenCover where
  I₀ := GIdx O
  X U := U.1
  f U := U.1.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    obtain ⟨U, hU, -⟩ := exists_gIdx hcover (show x ∈ (⊤ : Z.left.Opens) from trivial)
    exact ⟨U, by simpa using hU⟩

instance : Preorder (gCover hcover).I₀ := inferInstanceAs (Preorder (GIdx O))

include hcover in
lemma isBasis_gIdx :
    TopologicalSpace.Opens.IsBasis (Set.range fun U => ((gCover hcover).f U).opensRange) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro W z hz
  obtain ⟨U, hzU, hUW⟩ := exists_gIdx hcover hz
  exact ⟨U.1, ⟨U, by simp [gCover]⟩, hzU, hUW⟩

instance gCover.locallyDirected : (gCover hcover).LocallyDirected :=
  .ofIsBasisOpensRange (by intros; simp [gCover]; rfl) (isBasis_gIdx hcover)

lemma gCover_trans {U U' : GIdx O} (h : U ≤ U') :
    (gCover hcover).trans (homOfLE h) = Z.left.homOfLE (show U.1 ≤ U'.1 from h) := rfl

variable [LocallyOfFiniteType Z.hom] {E : TopCat.{0}} (f : E ⟶ ptFunctor.obj Z)
  (hcov : IsCoveringMap f) (hsurj : Function.Surjective f) (hfin : ∀ z, (f ⁻¹' {z}).Finite)
  (hRE : ∀ i, RiemannExistenceAffine (opOver Z (O i)))

/-- The chosen algebraization over `O i`. -/
def algO (i : ι) : Alg f (O i) :=
  Classical.choice (nonempty_alg_of_riemannExistence f hcov hsurj hfin _ (hRE i))

/-- **The algebraization over `U`**, restricted from some `O i`. -/
def algAt (U : GIdx O) : Alg f U.1 :=
  restrictAlg f hcov U.2.2.choose_spec (algO f hcov hsurj hfin hRE U.2.2.choose)

lemma exists_gTrans {U U' : GIdx O} (h : U ≤ U') :
    ∃ τ : (algAt f hcov hsurj hfin hRE U).V ⟶ (algAt f hcov hsurj hfin hRE U').V,
      IsTrans f (show U.1 ≤ U'.1 from h) _ _ τ ∧
      IsPullback τ.left (algAt f hcov hsurj hfin hRE U).g.left
        (algAt f hcov hsurj hfin hRE U').g.left (opLE Z (show U.1 ≤ U'.1 from h)).left :=
  exists_trans f hcov U.2.1 h _ _

/-- **The transitions.** -/
def gTrans {U U' : GIdx O} (h : U ≤ U') :
    (algAt f hcov hsurj hfin hRE U).V ⟶ (algAt f hcov hsurj hfin hRE U').V :=
  (exists_gTrans f hcov hsurj hfin hRE h).choose

lemma gTrans_isTrans {U U' : GIdx O} (h : U ≤ U') :
    IsTrans f (show U.1 ≤ U'.1 from h) _ _ (gTrans f hcov hsurj hfin hRE h) :=
  (exists_gTrans f hcov hsurj hfin hRE h).choose_spec.1

lemma gTrans_isPullback {U U' : GIdx O} (h : U ≤ U') :
    IsPullback (gTrans f hcov hsurj hfin hRE h).left (algAt f hcov hsurj hfin hRE U).g.left
      (algAt f hcov hsurj hfin hRE U').g.left (opLE Z (show U.1 ≤ U'.1 from h)).left :=
  (exists_gTrans f hcov hsurj hfin hRE h).choose_spec.2

lemma gTrans_id (U : GIdx O) : gTrans f hcov hsurj hfin hRE (le_refl U) = 𝟙 _ :=
  isTrans_unique f (gTrans_isTrans f hcov hsurj hfin hRE _) (isTrans_id f _ _)

lemma gTrans_comp {U U' U'' : GIdx O} (h : U ≤ U') (h' : U' ≤ U'') :
    gTrans f hcov hsurj hfin hRE (h.trans h') =
      gTrans f hcov hsurj hfin hRE h ≫ gTrans f hcov hsurj hfin hRE h' :=
  isTrans_unique f (gTrans_isTrans f hcov hsurj hfin hRE _)
    (isTrans_comp f (gTrans_isTrans f hcov hsurj hfin hRE h) (gTrans_isTrans f hcov hsurj hfin hRE h'))

/-- The functor of the gluing datum. -/
def gFunctor : (gCover hcover).I₀ ⥤ Scheme.{0} where
  obj U := (algAt f hcov hsurj hfin hRE U).V.left
  map {_ _} h := (gTrans f hcov hsurj hfin hRE (leOfHom h)).left
  map_id U := congrArg Over.Hom.left (gTrans_id f hcov hsurj hfin hRE U)
  map_comp {_ _ _} h h' :=
    congrArg Over.Hom.left (gTrans_comp f hcov hsurj hfin hRE (leOfHom h) (leOfHom h'))

/-- **The relative gluing datum.** -/
def gData : (gCover hcover).RelativeGluingData where
  functor := gFunctor hcover f hcov hsurj hfin hRE
  natTrans :=
    { app U := (algAt f hcov hsurj hfin hRE U).g.left
      naturality {_ _} h :=
        congrArg Over.Hom.left (gTrans_isTrans f hcov hsurj hfin hRE (leOfHom h)).1 }
  equifibered {_ _} h := gTrans_isPullback f hcov hsurj hfin hRE (leOfHom h)

/-- **The glued scheme** and its map to `Z`. -/
abbrev gScheme : Scheme.{0} := (gData hcover f hcov hsurj hfin hRE).glued

/-- The glued cover over `Spec ℂ`. -/
abbrev gTotal : Over SpecC := Over.mk ((gData hcover f hcov hsurj hfin hRE).toBase ≫ Z.hom)

/-- Its map to `Z`. -/
def gMap : gTotal hcover f hcov hsurj hfin hRE ⟶ Z :=
  Over.homMk (gData hcover f hcov hsurj hfin hRE).toBase rfl

lemma gMap_prop (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    (hP : ∀ U, P (algAt f hcov hsurj hfin hRE U).g.left) :
    P (gMap hcover f hcov hsurj hfin hRE).left := by
  refine IsZariskiLocalAtTarget.of_openCover (gCover hcover) fun U => ?_
  have h := ((gData hcover f hcov hsurj hfin hRE).isPullback_natTrans_ι_toBase U).flip
  change P (pullback.snd (gData hcover f hcov hsurj hfin hRE).toBase ((gCover hcover).f U))
  have := (P.cancel_left_of_respectsIso h.isoPullback.inv
    ((gData hcover f hcov hsurj hfin hRE).natTrans.app U)).2 (hP U)
  rwa [h.isoPullback_inv_snd] at this

set_option backward.isDefEq.respectTransparency false in
instance : IsFinite (gMap hcover f hcov hsurj hfin hRE).left :=
  gMap_prop hcover f hcov hsurj hfin hRE @IsFinite fun _ => inferInstance

set_option backward.isDefEq.respectTransparency false in
instance : Etale (gMap hcover f hcov hsurj hfin hRE).left :=
  gMap_prop hcover f hcov hsurj hfin hRE @Etale fun _ => inferInstance

instance : Surjective (gMap hcover f hcov hsurj hfin hRE).left :=
  gMap_prop hcover f hcov hsurj hfin hRE @Surjective fun _ => inferInstance

end glue

section points

variable {Z : Over SpecC} {ι : Type} {O : ι → Z.left.Opens} (hcover : ∀ z : Z.left, ∃ i, z ∈ O i)
  [LocallyOfFiniteType Z.hom] {E : TopCat.{0}} (f : E ⟶ ptFunctor.obj Z)
  (hcov : IsCoveringMap f) (hsurj : Function.Surjective f) (hfin : ∀ z, (f ⁻¹' {z}).Finite)
  (hRE : ∀ i, RiemannExistenceAffine (opOver Z (O i)))

local notation "D" => gData hcover f hcov hsurj hfin hRE
local notation "A" => algAt f hcov hsurj hfin hRE

lemma ι_toBase' (U : GIdx O) :
    colimit.ι (D).functor U ≫ (D).toBase = (A U).g.left ≫ U.1.ι :=
  (D).ι_toBase U

/-- The chart `(algAt U).V ⟶ gTotal`. -/
def gChart (U : GIdx O) : (A U).V ⟶ gTotal hcover f hcov hsurj hfin hRE :=
  Over.homMk (colimit.ι (D).functor U) (by
    change colimit.ι (D).functor U ≫ (D).toBase ≫ Z.hom = (A U).V.hom
    rw [← Category.assoc, ι_toBase']
    exact (Category.assoc _ _ _).trans (Over.w (A U).g))

lemma gChart_gMap (U : GIdx O) :
    gChart hcover f hcov hsurj hfin hRE U ≫ gMap hcover f hcov hsurj hfin hRE =
      (A U).g ≫ opIncl Z U.1 := by
  ext1
  exact ι_toBase' hcover f hcov hsurj hfin hRE U

instance isOpenImmersion_ι (U : GIdx O) : IsOpenImmersion (colimit.ι (D).functor U) := by
  have h := (D).cover.map_prop U
  exact h

instance (U : GIdx O) : IsOpenImmersion (gChart hcover f hcov hsurj hfin hRE U).left :=
  isOpenImmersion_ι hcover f hcov hsurj hfin hRE U

lemma gTrans_gChart {U U' : GIdx O} (h : U ≤ U') :
    gTrans f hcov hsurj hfin hRE h ≫ gChart hcover f hcov hsurj hfin hRE U' =
      gChart hcover f hcov hsurj hfin hRE U := by
  ext1
  exact colimit.w (D).functor (homOfLE h : (show (gCover hcover).I₀ from U) ⟶ U')

lemma gChart_injective (U : GIdx O) :
    Function.Injective (ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U)) := fun _ _ h =>
  Subtype.ext ((cancel_mono _).1 (congrArg Subtype.val h))

lemma isOpenEmbedding_gChart (U : GIdx O) :
    IsOpenEmbedding (ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U)) :=
  (isLocalHomeomorph_ptFunctor_map _).isOpenEmbedding_of_injective (gChart_injective hcover f hcov hsurj hfin hRE U)

lemma gMap_pt_mem (U : GIdx O) (w : ptFunctor.obj (A U).V) :
    (ptFunctor.map (gMap hcover f hcov hsurj hfin hRE)
      (ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U) w)).1 default ∈ U.1 := by
  change (ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U ≫ gMap hcover f hcov hsurj hfin hRE) w).1 default ∈ U.1
  rw [gChart_gMap, Functor.map_comp]
  exact (inclHomeo Z U.1 _).2

lemma exists_gChart (U : GIdx O) (x : ptFunctor.obj (gTotal hcover f hcov hsurj hfin hRE))
    (hx : (ptFunctor.map (gMap hcover f hcov hsurj hfin hRE) x).1 default ∈ U.1) :
    ∃ w, ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U) w = x := by
  have hmem : x.1 default ∈ Set.range (colimit.ι (D).functor U) := by
    rw [← (D).preimage_toBase_eq_range_ι U]
    change (D).toBase (x.1 default) ∈ Set.range U.1.ι
    rw [Scheme.Opens.range_ι]
    exact hx
  have hr : Set.range x.1 ⊆ Set.range (colimit.ι (D).functor U) := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p default]
    exact hmem
  let l := IsOpenImmersion.lift (colimit.ι (D).functor U) x.1 hr
  have hl : l ≫ colimit.ι (D).functor U = x.1 := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨l, ?_⟩, Subtype.ext hl⟩
  have := Over.w (gChart hcover f hcov hsurj hfin hRE U)
  change l ≫ (A U).V.hom = 𝟙 _
  rw [← this]
  change l ≫ colimit.ι (D).functor U ≫ _ = _
  rw [← Category.assoc, hl]
  exact x.2

omit [LocallyOfFiniteType Z.hom] in
include hcover in
lemma exists_gIdx_of (z : Z.left) : ∃ U : GIdx O, z ∈ U.1 := by
  obtain ⟨U, hU, -⟩ := exists_gIdx hcover (show z ∈ (⊤ : Z.left.Opens) from trivial)
  exact ⟨U, hU⟩

include hcover in
lemma gChart_agree {U U' : GIdx O} (w : ptFunctor.obj (A U).V) (w' : ptFunctor.obj (A U').V)
    (h : ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U) w =
      ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U') w') :
    ((A U).e w).1 = ((A U').e w').1 := by
  let x := ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U) w
  have hzU := gMap_pt_mem hcover f hcov hsurj hfin hRE U w
  have hzU' := gMap_pt_mem hcover f hcov hsurj hfin hRE U' w'
  rw [← h] at hzU'
  obtain ⟨U'', hz'', hle''⟩ := exists_gIdx hcover (show _ ∈ U.1 ⊓ U'.1 from ⟨hzU, hzU'⟩)
  obtain ⟨w'', hw''⟩ := exists_gChart hcover f hcov hsurj hfin hRE U'' x hz''
  have key : ∀ (V : GIdx O) (hV : U''.1 ≤ V.1) (v : ptFunctor.obj (A V).V),
      ptFunctor.map (gChart hcover f hcov hsurj hfin hRE V) v = x →
      ((A V).e v).1 = ((A U'').e w'').1 := by
    intro V hV v hv
    have hτ : ptFunctor.map (gTrans f hcov hsurj hfin hRE (show U'' ≤ V from hV)) w'' = v := by
      apply gChart_injective hcover f hcov hsurj hfin hRE V
      change ptFunctor.map (gTrans f hcov hsurj hfin hRE (show U'' ≤ V from hV) ≫
        gChart hcover f hcov hsurj hfin hRE V) w'' = _
      rw [gTrans_gChart, hw'', hv]
    rw [← hτ]
    exact (gTrans_isTrans f hcov hsurj hfin hRE (show U'' ≤ V from hV)).2 w''
  rw [key U (hle''.trans inf_le_left) w rfl, key U' (hle''.trans inf_le_right) w' h.symm]

/-- The chosen chart of a point of the glued cover. -/
def gIdxOf (x : ptFunctor.obj (gTotal hcover f hcov hsurj hfin hRE)) : GIdx O :=
  (exists_gIdx_of hcover ((ptFunctor.map (gMap hcover f hcov hsurj hfin hRE) x).1 default)).choose

/-- **The glued point map** `Pt (glued) → E`. -/
def gPt (x : ptFunctor.obj (gTotal hcover f hcov hsurj hfin hRE)) : E :=
  ((A (gIdxOf hcover f hcov hsurj hfin hRE x)).e
    (exists_gChart hcover f hcov hsurj hfin hRE _ x
      (exists_gIdx_of hcover _).choose_spec).choose).1

lemma gPt_gChart (U : GIdx O) (w : ptFunctor.obj (A U).V) :
    gPt hcover f hcov hsurj hfin hRE (ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U) w) =
      ((A U).e w).1 := by
  unfold gPt
  exact gChart_agree hcover f hcov hsurj hfin hRE _ w ((exists_gChart hcover f hcov hsurj hfin hRE _ _
    (exists_gIdx_of hcover _).choose_spec).choose_spec)

lemma f_gPt (x : ptFunctor.obj (gTotal hcover f hcov hsurj hfin hRE)) :
    f (gPt hcover f hcov hsurj hfin hRE x) = ptFunctor.map (gMap hcover f hcov hsurj hfin hRE) x := by
  obtain ⟨U, hU⟩ := exists_gIdx_of hcover ((ptFunctor.map (gMap hcover f hcov hsurj hfin hRE) x).1 default)
  obtain ⟨w, rfl⟩ := exists_gChart hcover f hcov hsurj hfin hRE U x hU
  rw [gPt_gChart, ← incl_fU, (A U).comm]
  change _ = ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U ≫ gMap hcover f hcov hsurj hfin hRE) w
  rw [gChart_gMap, Functor.map_comp]
  rfl

lemma continuous_gPt : Continuous (gPt hcover f hcov hsurj hfin hRE) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU⟩ := exists_gIdx_of hcover ((ptFunctor.map (gMap hcover f hcov hsurj hfin hRE) x).1 default)
  obtain ⟨w, rfl⟩ := exists_gChart hcover f hcov hsurj hfin hRE U x hU
  rw [← (isOpenEmbedding_gChart hcover f hcov hsurj hfin hRE U).continuousAt_iff]
  have : gPt hcover f hcov hsurj hfin hRE ∘ ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U) =
      fun w => ((A U).e w).1 := funext (gPt_gChart hcover f hcov hsurj hfin hRE U)
  rw [this]
  exact (continuous_subtype_val.comp (A U).e.continuous).continuousAt

lemma bijective_gPt : Function.Bijective (gPt hcover f hcov hsurj hfin hRE) := by
  constructor
  · intro x x' hxx'
    have hb : ptFunctor.map (gMap hcover f hcov hsurj hfin hRE) x =
        ptFunctor.map (gMap hcover f hcov hsurj hfin hRE) x' := by
      rw [← f_gPt, ← f_gPt, hxx']
    obtain ⟨U, hU⟩ := exists_gIdx_of hcover ((ptFunctor.map (gMap hcover f hcov hsurj hfin hRE) x).1 default)
    have hU' := hU
    rw [hb] at hU'
    obtain ⟨w, rfl⟩ := exists_gChart hcover f hcov hsurj hfin hRE U x hU
    obtain ⟨w', rfl⟩ := exists_gChart hcover f hcov hsurj hfin hRE U x' hU'
    rw [gPt_gChart, gPt_gChart] at hxx'
    rw [(A U).e.injective (Subtype.val_injective hxx')]
  · intro e
    obtain ⟨U, hU⟩ := exists_gIdx_of hcover ((f e).1 default)
    let e' : EU f U.1 := ⟨e, hU⟩
    refine ⟨ptFunctor.map (gChart hcover f hcov hsurj hfin hRE U) ((A U).e.symm e'), ?_⟩
    rw [gPt_gChart, Homeomorph.apply_symm_apply]

/-- **The glued homeomorphism** `Pt (glued) ≃ₜ E`. -/
def gHomeo : ptFunctor.obj (gTotal hcover f hcov hsurj hfin hRE) ≃ₜ E :=
  homeoOfOver (isLocalHomeomorph_ptFunctor_map (gMap hcover f hcov hsurj hfin hRE))
    hcov.isLocalHomeomorph (gPt hcover f hcov hsurj hfin hRE) (continuous_gPt hcover f hcov hsurj hfin hRE)
    (bijective_gPt hcover f hcov hsurj hfin hRE) (f_gPt hcover f hcov hsurj hfin hRE)

end points

/-- **Zariski-local gluing of Riemann existence** over opens of `Z`. -/
theorem riemannExistenceAffine_of_opens {Z : Over SpecC} [LocallyOfFiniteType Z.hom] {ι : Type}
    (O : ι → Z.left.Opens) (hcover : ∀ z : Z.left, ∃ i, z ∈ O i)
    (hRE : ∀ i, RiemannExistenceAffine (opOver Z (O i))) : RiemannExistenceAffine Z := by
  intro E f hcov hsurj hfin
  refine ⟨gTotal hcover f hcov hsurj hfin hRE, gMap hcover f hcov hsurj hfin hRE, inferInstance,
    inferInstance, inferInstance, gHomeo hcover f hcov hsurj hfin hRE, fun w => ?_⟩
  exact f_gPt hcover f hcov hsurj hfin hRE w

/-- **Zariski-local gluing of Riemann existence**, contract form: open immersions from affine
schemes jointly covering `Z`, each satisfying Riemann existence. -/
theorem riemannExistenceAffine_of_openImmersions (Z : Over SpecC) [IsAffine Z.left]
    [LocallyOfFiniteType Z.hom] (ι : Type) [Finite ι] (W : ι → Over SpecC) (j : ∀ i, W i ⟶ Z)
    (hj : ∀ i, IsOpenImmersion (j i).left) (_hW : ∀ i, IsAffine (W i).left)
    (hcov : ∀ z : Z.left, ∃ i, ∃ w : (W i).left, (j i).left w = z)
    (hRE : ∀ i, RiemannExistenceAffine (W i)) : RiemannExistenceAffine Z := by
  refine riemannExistenceAffine_of_opens (fun i => (j i).left.opensRange) (fun z => ?_) fun i => ?_
  · obtain ⟨i, w, hw⟩ := hcov z
    exact ⟨i, w, hw⟩
  · have := hj i
    let e : W i ≅ opOver Z (j i).left.opensRange :=
      Over.isoMk (j i).left.isoOpensRange (by
        change (j i).left.isoOpensRange.hom ≫ (j i).left.opensRange.ι ≫ Z.hom = (W i).hom
        rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
        exact Over.w (j i))
    exact riemannExistenceAffine_of_iso e.symm (hRE i)

end Artin

end StableAdams.EtaleHomotopyType
