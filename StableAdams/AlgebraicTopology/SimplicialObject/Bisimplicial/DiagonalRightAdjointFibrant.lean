module

public import StableAdams.AlgebraicTopology.SimplicialSet.BoundaryFaceColimit
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.ModelStructure
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reedy fibrancy of the right adjoint of the diagonal

`D' K : [m] ↦ (Δ[m] ⟹ K)` is the internal-hom form of the right adjoint `D` of the diagonal.
Its matching object at `[m]` is `∂Δ[m] ⟹ K` (`matchingIso`), by `faceCoconeIsColimit` and the
fact that `X ↦ (X ⟹ K)` turns colimits into limits. Hence the relative matching map of `D' p` at
`[m]` is the Leibniz map `(Δ[m] ⟹ E) ⟶ (Δ[m] ⟹ B) ×_{∂Δ[m] ⟹ B} (∂Δ[m] ⟹ E)`, a Kan fibration
for a Kan fibration `p` (`SSet.fibration_pullbackObjObjπ`).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty MonoidalCategory
  HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Diagonal

open ReedyFunctorialFactorization Reedy SimplexReedy SSet Bisimplicial MonoidalClosed SSet.modelCategoryQuillen

/-- The internal-hom form of the right adjoint of the diagonal: `D' K = ([m] ↦ (Δ[m] ⟹ K))`. -/
noncomputable def D' : SSet.{u} ⥤ BisSet.{u} :=
  internalHom.flip ⋙ (Functor.whiskeringLeft _ _ _).obj SSet.stdSimplex.op

lemma D'_obj_obj (K : SSet.{u}) (M : SimplexCategoryᵒᵖ) :
    (D'.obj K).obj M = (ihom (SSet.stdSimplex.obj M.unop)).obj K := rfl

section Matching

variable (m : ℕ) (K : SSet.{u})

/-- `∂Δ[m] ⟹ K` as a limit of the proper faces `Δ[k] ⟹ K`. -/
noncomputable def matchingCone : Cone (faceDiag.{u} m ⋙ internalHom.flip.obj K) :=
  (internalHom.flip.obj K).mapCone (coneOfCoconeLeftOp (faceCocone.{u} m))

noncomputable def matchingConeIsLimit : IsLimit (matchingCone m K) :=
  isLimitOfPreserves (internalHom.flip.obj K)
    (isLimitConeOfCoconeLeftOp _ (faceCoconeIsColimit m))

/-- **The matching object of `D' K` at `[m]` is `∂Δ[m] ⟹ K`.** -/
noncomputable def matchingIso :
    (ihom (∂Δ[m] : SSet.{u})).obj K ≅ matchF reedyOp (D'.obj K) (op ⦋m⦌) :=
  (matchingConeIsLimit m K).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc (attr := simp)]
lemma matchingIso_hom_π (b : Face m) :
    (matchingIso m K).hom ≫ matchπ reedyOp (restr reedyOp (D'.obj K) _) le_rfl b =
      (pre (faceι b)).app K :=
  (matchingConeIsLimit m K).conePointUniqueUpToIso_hom_comp (limit.isLimit _) b

/-- Restriction `(Δ[m] ⟹ K) ⟶ (∂Δ[m] ⟹ K)`, typed on `D' K`. -/
noncomputable def preD' : (D'.obj K).obj (op ⦋m⦌) ⟶ (ihom (∂Δ[m] : SSet.{u})).obj K :=
  (pre (∂Δ[m]).ι).app K

lemma matchMap_D' :
    matchMap reedyOp (D'.obj K) (op ⦋m⦌) = preD' m K ≫ (matchingIso m K).hom := by
  refine matching_hom_ext reedyOp _ le_rfl fun b => ?_
  rw [matchMap_matchπ]
  refine Eq.trans ?_ ((congrArg (fun φ => preD' m K ≫ φ) (matchingIso_hom_π m K b)).symm.trans
    (Category.assoc _ _ _).symm)
  change (pre (SSet.stdSimplex.map b.hom.unop)).app K = (pre (∂Δ[m]).ι).app K ≫ (pre (faceι b)).app K
  rw [← NatTrans.comp_app, ← pre_map, faceι_ι]

variable {m} in
lemma matchFMap_D' {E B : SSet.{u}} (p : E ⟶ B) :
    (matchingIso m E).hom ≫ matchFMap reedyOp (D'.map p) (op ⦋m⦌) =
      (ihom (∂Δ[m] : SSet.{u})).map p ≫ (matchingIso m B).hom := by
  refine matching_hom_ext reedyOp _ le_rfl fun b => ?_
  rw [Category.assoc, matchingMap_matchπ, matchingIso_hom_π_assoc, Category.assoc,
    matchingIso_hom_π]
  exact ((pre (faceι b)).naturality p).symm

lemma matchMap_D'_inv :
    matchMap reedyOp (D'.obj K) (op ⦋m⦌) ≫ (matchingIso m K).inv = preD' m K := by
  rw [matchMap_D', Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {m} in
lemma matchFMap_D'_inv {E B : SSet.{u}} (p : E ⟶ B) :
    matchFMap reedyOp (D'.map p) (op ⦋m⦌) ≫ (matchingIso m B).inv =
      (matchingIso m E).inv ≫ (ihom (∂Δ[m] : SSet.{u})).map p := by
  rw [Iso.eq_inv_comp, ← Category.assoc, matchFMap_D', Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Matching

/-- **The relative matching maps of `D' p` are Kan fibrations** for a Kan fibration `p`. -/
theorem fibration_relMatch_D' {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (x : SimplexCategoryᵒᵖ) :
    Fibration (relMatch reedyOp (D'.map p) x) := by
  induction x using Opposite.rec with | op x => ?_
  obtain ⟨m⟩ := x
  let sq : internalHom.PullbackObjObj (boundary.{u} m).ι p :=
    { pt := pullback (matchMap reedyOp (D'.obj B) (op ⦋m⦌)) (matchFMap reedyOp (D'.map p) (op ⦋m⦌))
      fst := pullback.snd _ _ ≫ (matchingIso m E).inv
      snd := pullback.fst _ _
      isPullback :=
        (IsPullback.of_hasPullback _ _).flip.of_iso (Iso.refl _) (matchingIso m E).symm
          (Iso.refl _) (matchingIso m B).symm (Category.id_comp _).symm
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          (matchFMap_D'_inv p) ((matchMap_D'_inv m B).trans (Category.id_comp _).symm)
      π := relMatch reedyOp (D'.map p) (op ⦋m⦌)
      π_fst := ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (matchingIso m E).inv) (relMatch_snd _ _ _))).trans (matchMap_D'_inv m E)
      π_snd := relMatch_fst reedyOp (D'.map p) (op ⦋m⦌) }
  exact fibration_pullbackObjObjπ sq

/-! ### Comparison of `D` with `D'` -/

/-- The bijection `Hom(Δ[m] × Δ[n], K) ≃ (Δ[m] ⟹ K)_n`. -/
noncomputable def boxEquiv (K : SSet.{u}) (M N : SimplexCategoryᵒᵖ) :
    (box M.unop N.unop ⟶ K) ≃ ((ihom (SSet.stdSimplex.obj M.unop)).obj K).obj N :=
  curryHomEquiv.trans SSet.yonedaEquiv
where
  curryHomEquiv : (box M.unop N.unop ⟶ K) ≃
      (SSet.stdSimplex.obj N.unop ⟶ (ihom (SSet.stdSimplex.obj M.unop)).obj K) :=
    { toFun := curry
      invFun := uncurry
      left_inv := uncurry_curry
      right_inv := curry_uncurry }

lemma boxEquiv_apply (K : SSet.{u}) (M N : SimplexCategoryᵒᵖ) (g : box M.unop N.unop ⟶ K) :
    boxEquiv K M N g = SSet.yonedaEquiv (curry g) := rfl

/-- `D K` and `D' K` agree at the outer level `M`. -/
noncomputable def DIsoApp (K : SSet.{u}) (M : SimplexCategoryᵒᵖ) :
    (D.obj K).obj M ≅ (D'.obj K).obj M :=
  NatIso.ofComponents (fun N => (boxEquiv K M N).toIso) (by
    intro N N' β
    ext (g : box M.unop N.unop ⟶ K)
    change SSet.yonedaEquiv (curry ((SSet.stdSimplex.obj M.unop ◁ SSet.stdSimplex.map β.unop) ≫ g))
      = ((ihom (SSet.stdSimplex.obj M.unop)).obj K).map β (SSet.yonedaEquiv (curry g))
    rw [curry_natural_left]
    exact (SSet.yonedaEquiv_naturality _ _).symm)

/-- `D K ≅ D' K`. -/
noncomputable def DIsoObj (K : SSet.{u}) : D.obj K ≅ D'.obj K :=
  NatIso.ofComponents (DIsoApp K) (by
    intro M M' α
    ext N (g : box M.unop N.unop ⟶ K)
    change SSet.yonedaEquiv (curry ((SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj N.unop) ≫ g))
      = ((pre (SSet.stdSimplex.map α.unop)).app K).app N (SSet.yonedaEquiv (curry g))
    rw [← curry_pre_app]
    rfl)

/-- **The right adjoint `D` of the diagonal is isomorphic to `D'`.** -/
noncomputable def DIso : D.{u} ≅ D' :=
  NatIso.ofComponents DIsoObj (by
    intro K K' h
    ext M N (g : box M.unop N.unop ⟶ K)
    change SSet.yonedaEquiv (curry (g ≫ h)) =
      ((ihom (SSet.stdSimplex.obj M.unop)).map h).app N (SSet.yonedaEquiv (curry g))
    rw [curry_natural_right]
    rfl)

section Reedy

attribute [local instance] KanQuillen.modelCategory reedySSetModelCategory

/-- A bisimplicial set as a Reedy diagram (outer index). -/
abbrev toReedy (A : BisSet.{u}) : ReedyDiagram reedyOp SSet.{u} := A

/-- `D' p` as a map of Reedy diagrams. -/
noncomputable abbrev D'Reedy {E B : SSet.{u}} (p : E ⟶ B) :
    toReedy (D'.obj E) ⟶ toReedy (D'.obj B) :=
  D'.map p

/-- `D p` as a map of Reedy diagrams. -/
abbrev DReedy {E B : SSet.{u}} (p : E ⟶ B) :
    toReedy (D.obj E) ⟶ toReedy (D.obj B) :=
  D.map p

/-- **`D'` sends Kan fibrations to Reedy fibrations.** -/
theorem fibration_D'Reedy {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    Fibration (D'Reedy p) :=
  (reedySSet_fibration_iff'.{0, u} (D'Reedy p)).2 fun x => fibration_relMatch_D' p x

/-- **`D` sends Kan fibrations to Reedy fibrations**. -/
theorem fibration_DReedy {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    Fibration (DReedy p) := by
  have h := fibration_D'Reedy p
  rw [HomotopicalAlgebra.fibration_iff] at h ⊢
  have : (fibrations (ReedyDiagram reedyOp SSet.{u})).RespectsIso := by
    rw [← rlp_eq_of_wfs (trivialCofibrations (ReedyDiagram reedyOp SSet.{u}))
      (fibrations (ReedyDiagram reedyOp SSet.{u}))]
    infer_instance
  exact ((fibrations (ReedyDiagram reedyOp SSet.{u})).arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk (DReedy p)) (g := Arrow.mk (D'Reedy p))
      (DIso.app E) (DIso.app B) (DIso.hom.naturality p).symm)).2 h

end Reedy

end Diagonal

end StableAdams.GammaSpaceHomotopyTheory
