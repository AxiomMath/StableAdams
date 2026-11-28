module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Triangle
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.HammockResolution
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The source map `u_S` inverts `W` as equivalence edges

For a
relative category `(C, W)` (`X : Cat.{u, u}`, `W` multiplicative) and a marked arrow `w : a → b`:

* the vertex of the edge `u_S(w)` of `N_hc Q S(C, W)` is the unit image of `ℓ_0⟨w⟩`, where
  `⟨w⟩ ∈ R_0 W` is the generator of `w` (`sv_eq`, `sv_mark`), which has a strict inverse in
  `S_0 = R_0 C[(R_0 W)⁻¹]`; the unit images of these strict inverses give the two inverse
  triangles (with constant hom edges), so `u_S(w)` is an equivalence edge (`uS_isEquivEdge`);
* `qvH w`: the unit image in `Q H(C, W)` of the forward column `fw w`.

`N_hc Q(-)` is a quasicategory by `StableAdams.SectionedFibrationClassification.CoherentHorn.simplicialNerve_quasicategory`
(locally Kan); equivalence edges are `StableAdams.SectionedFibrationClassification.QCat.IsEquivEdge` (invertible in `h₂`).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocEq

open StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

/-! ### Generic: enriched functors on vertices; `N_hc Q C` is a quasicategory -/

section Generic

variable {C D : Type u} [Category.{u} C] [SimplicialCategory C] [Category.{u} D]
  [SimplicialCategory D] (F : EnrichedFunctor SSet.{u} C D)

lemma ef_vcomp {a b c : C} (v : (sHom a b : SSet.{u}) _⦋0⦌) (v' : (sHom b c : SSet.{u}) _⦋0⦌) :
    (F.map a c).app _ (vcomp v v') = vcomp ((F.map a b).app _ v) ((F.map b c).app _ v') := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a b c) (op ⦋0⦌))
    (show ((sHom a b : SSet.{u}) ⊗ sHom b c).obj (op ⦋0⦌) from (v, v'))
  exact h

lemma ef_vid (a : C) : (F.map a a).app _ (vid a) = vid (F.obj a) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id a) (op ⦋0⦌)) PUnit.unit
  exact h

instance qcat_quasicategory (C : Type u) [Category.{u} C] [SimplicialCategory C] :
    (SimplicialNerve (QCat C)).Quasicategory :=
  StableAdams.SectionedFibrationClassification.CoherentHorn.simplicialNerve_quasicategory (QCat C) (fun a b => kan_hom a b)

instance qcat_kan (C : Type u) [Category.{u} C] [SimplicialCategory C] :
    ∀ a b : QCat C, SSet.KanComplex (sHom a b : SSet.{u}) := fun a b => kan_hom a b

end Generic

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-! ### The vertex of `u_S(w)` -/

/-- The generator of an arrow, read off the coherent source map. -/
def sv {a b : X} (w : a ⟶ b) : HomAt X 1 a b :=
  (((sigma X).app (op ⦋1⦌) (ComposableArrows.mk₁ w : (nerve X) _⦋1⦌)).map t0 t1).app _ p01

lemma sv_eq {a b : X} (w : a ⟶ b) :
    sv X w = brk X (U (MappingComplexComponents.uliftChain (ComposableArrows.mk₁ w)) 0 Fin.elim0 ⟨0⟩ ⟨1⟩
      (Fin.zero_le _)) := by
  change U (MappingComplexComponents.uliftChain (ComposableArrows.mk₁ w)) 1 _ ⟨0⟩ ⟨1⟩ _ = _
  rw [U_succ]
  erw [StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.PathProd.pathProd_step _ _ (show (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩
      from Fin.zero_lt_one) _ ⟨1⟩ ?_]
  · erw [StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.PathProd.pathProd_self]
    exact (homComp_id (X := X) _).trans (congrArg (brk X) (U_congr _ 0 _ _ _ _ _ fun k => k.elim0))
  · refine StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.PathProd.nxt_eq_of (Or.inr rfl) Fin.zero_lt_one le_rfl ?_
    intro t h1 h2
    obtain ⟨⟨t, ht⟩⟩ := t
    change 0 < t at h1
    change t < 1 at h2
    omega

/-- **The generator of a marked arrow is marked.** -/
lemma sv_mark {a b : X} {w : a ⟶ b} (hw : W w) : IsW W (sv X w) := by
  rw [sv_eq]
  exact brk_mark (X := X) (W := W) (show IsW W (U (MappingComplexComponents.uliftChain (ComposableArrows.mk₁ w)) 0 Fin.elim0
    ⟨0⟩ ⟨1⟩ (Fin.zero_le _)) from hw)

/-! ### `u_S` inverts `W` -/

variable {X W}

/-- The vertex `ℓ_0⟨w⟩` of `S(C, W)`, a strict isomorphism of `R_0 C[(R_0 W)⁻¹]` for marked `w`. -/
abbrev lv {a b : X} (w : a ⟶ b) :
    ((markR X W).U 0).Q.obj (toDeg 0 (show RC X from a)) ⟶
      ((markR X W).U 0).Q.obj (toDeg 0 (show RC X from b)) :=
  ((markR X W).U 0).Q.map (sv X w)

instance lv_isIso {a b : X} {w : a ⟶ b} [hw : Fact (W w)] : IsIso (lv (W := W) w) :=
  MorphismProperty.Q_inverts ((markR X W).U 0) (X := toDeg 0 (show RC X from a))
    (Y := toDeg 0 (show RC X from b)) (sv X w) (sv_mark X W hw.out)

/-- The unit vertex of `ℓ_0⟨w⟩` in `Q S(C, W)`. -/
abbrev qv {a b : X} (w : a ⟶ b) :
    (sHom ((unit (SC X W)).obj (toS (markR X W) (show RC X from a)))
      ((unit (SC X W)).obj (toS (markR X W) (show RC X from b))) : SSet.{u}) _⦋0⦌ :=
  ((unit (SC X W)).map (toS (markR X W) (show RC X from a)) (toS (markR X W)
    (show RC X from b))).app (op ⦋0⦌) (lv (W := W) w)

lemma uS_edge {a b : X} (w : a ⟶ b) :
    ((nerve.edgeMk w).map (uS X W)).edge = (E ((homEquiv' _ _).symm (qv (W := W) w))).edge := by
  refine nhc1_ext _ _ ?_ p01 (heq_of_eq ?_)
  · funext i
    obtain ⟨⟨i, hi⟩⟩ := i
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · refine Eq.trans ?_ (nTC_vertex _).symm
    exact (Equiv.apply_symm_apply _ _).symm

/-- **`u_S` inverts `W` as equivalence edges**: for every marked `w`, the edge `u_S(w)` of the
quasicategory `N_hc Q S(C, W)` is an equivalence edge. -/
theorem uS_isEquivEdge {a b : X} (w : a ⟶ b) (hw : W w) :
    StableAdams.SectionedFibrationClassification.QCat.IsEquivEdge ((nerve.edgeMk w).map (uS X W)) := by
  have hI : IsIso (lv (W := W) w) := @lv_isIso _ W _ _ _ w ⟨hw⟩
  refine (StableAdams.SectionedFibrationClassification.QCat.isEquivEdge_congr _ _ (uS_edge w)).2 ?_
  let F := unit (SC X W)
  let a' := toS (markR X W) (show RC X from a)
  let b' := toS (markR X W) (show RC X from b)
  let v' : (sHom (F.obj b') (F.obj a') : SSet.{u}) _⦋0⦌ :=
    (F.map b' a').app (op ⦋0⦌) (show (sHom b' a' : SSet.{u}) _⦋0⦌ from
      @inv _ _ _ _ (lv (W := W) w) hI)
  refine isEquivEdge_of_joined (qv (W := W) w) v' ?_ ?_
  · rw [show vcomp (qv (W := W) w) v' = vid (F.obj a') from (ef_vcomp F _ _).symm.trans
      ((congrArg ((F.map a' a').app (op ⦋0⦌)) (@IsIso.hom_inv_id _ _ _ _ (lv (W := W) w) hI)).trans
        (ef_vid F a'))]
    exact StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve.Joined.refl _
  · rw [show vcomp v' (qv (W := W) w) = vid (F.obj b') from (ef_vcomp F _ _).symm.trans
      ((congrArg ((F.map b' b').app (op ⦋0⦌)) (@IsIso.inv_hom_id _ _ _ _ (lv (W := W) w) hI)).trans
        (ef_vid F b'))]
    exact StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve.Joined.refl _

/-! ### The unit vertex of `fw w` in `Q H(C, W)` -/

/-- The unit vertex of the forward column `fw w` in `Q H(C, W)`. -/
abbrev qvH {a b : X} (w : a ⟶ b) :
    (sHom ((unit (HCat W)).obj (show HCat W from a)) ((unit (HCat W)).obj (show HCat W from b)) :
      SSet.{u}) _⦋0⦌ :=
  ((unit (HCat W)).map (show HCat W from a) (show HCat W from b)).app (op ⦋0⦌) (fw (W := W) w)

end StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocEq
