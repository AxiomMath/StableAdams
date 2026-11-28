module

public import StableAdams.Algebra.Homology.EilenbergZilber.Normalized
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Homology.TotalComplex.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The diagonal homology comparison for bisimplicial objects

For a map `f : X ⟶ Y` of bisimplicial objects in an abelian category, if for every inner degree
`q` the outer simplicial map `X_{•,q} ⟶ Y_{•,q}` induces a quasi-isomorphism of alternating face
complexes, then `diag f` induces a quasi-isomorphism of alternating face complexes.

The proof uses the Eilenberg–Zilber homotopy equivalence (Lean Pool) and the row
theorem `HomologicalComplex₂.quasiIso_total_map_of_rows` (Tau Ceti): the shuffle map is natural and
homotopic to the Eilenberg–Zilber equivalence, hence a quasi-isomorphism, and the total map is a
quasi-isomorphism by the row theorem.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

variable {C : Type*} [Category C] [Abelian C]

theorem ezComponent_naturality {X Y : BisimplicialObject C} (f : X ⟶ Y) (p q : ℕ) :
    (f.app (op ⦋p⦌)).app (op ⦋q⦌) ≫ ezComponent Y p q =
      ezComponent X p q ≫ (f.app (op ⦋p + q⦌)).app (op ⦋p + q⦌) := by
  unfold ezComponent
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  congr 1
  have h1 : (f.app (op ⦋p⦌)).app (op ⦋q⦌) ≫ (Y.obj (op ⦋p⦌)).map (shuffleSndHom μ).op =
      (X.obj (op ⦋p⦌)).map (shuffleSndHom μ).op ≫ (f.app (op ⦋p⦌)).app (op ⦋p + q⦌) :=
    ((f.app (op ⦋p⦌)).naturality _).symm
  have h2 : (X.map (shuffleFstHom μ).op).app (op ⦋p + q⦌) ≫ (f.app (op ⦋p + q⦌)).app (op ⦋p + q⦌) =
      (f.app (op ⦋p⦌)).app (op ⦋p + q⦌) ≫ (Y.map (shuffleFstHom μ).op).app (op ⦋p + q⦌) :=
    NatTrans.congr_app (f.naturality _) _
  calc _ = ((f.app (op ⦋p⦌)).app (op ⦋q⦌) ≫ (Y.obj (op ⦋p⦌)).map (shuffleSndHom μ).op) ≫
        (Y.map (shuffleFstHom μ).op).app (op ⦋p + q⦌) := (Category.assoc _ _ _).symm
    _ = (X.obj (op ⦋p⦌)).map (shuffleSndHom μ).op ≫ ((f.app (op ⦋p⦌)).app (op ⦋p + q⦌) ≫
        (Y.map (shuffleFstHom μ).op).app (op ⦋p + q⦌)) := by rw [h1, Category.assoc]
    _ = _ := by rw [← h2, Category.assoc]

theorem shuffleMap_naturality {X Y : BisimplicialObject C} (f : X ⟶ Y) :
    F₁.map f ≫ shuffleMap Y = shuffleMap X ≫ F₂.map f := by
  ext n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hp
  simp only [ComplexShape.π_def] at hp
  subst hp
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  erw [HomologicalComplex₂.ιTotal_map_assoc]
  simp only [shuffleMap, HomologicalComplex₂.ι_totalDesc]
  rw [← Category.assoc]
  erw [ezComponent_naturality f p q, HomologicalComplex₂.ι_totalDesc_assoc]
  rw [Category.assoc]
  congr 1
  all_goals first
    | (erw [eqToHom_refl]; exact (Category.comp_id _).symm)
    | (erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id])
    | (erw [eqToHom_refl, Category.comp_id]; rfl)

/-- The Eilenberg–Zilber equivalence is homotopic to the shuffle map. -/
def eilenbergZilberHomotopyShuffle (X : BisimplicialObject C) :
    Homotopy (eilenbergZilber X).hom (shuffleMap X) := by
  have h1 : Homotopy (retractionN₁ X ≫ inclusionN₁ X) (𝟙 _) := by
    have := (normalizationComparison X).homotopyInvHomId
    rwa [normalizationComparison_inv_eq, normalizationComparison_hom_eq] at this
  have h2 : Homotopy (retractionN₂ X ≫ inclusionN₂ X) (𝟙 _) :=
    (diagonalNormalizationComparison X).homotopyInvHomId
  have e : (eilenbergZilber X).hom =
      (retractionN₁ X ≫ inclusionN₁ X) ≫ shuffleMap X ≫ (retractionN₂ X ≫ inclusionN₂ X) := by
    change (normalizationComparison X).inv ≫ normalizedShuffleMap X ≫
      (diagonalNormalizationComparison X).hom = _
    rw [normalizationComparison_inv_eq]
    simp only [normalizedShuffleMap, Category.assoc]
    rfl
  rw [e]
  exact ((h1.comp (Homotopy.refl _)).trans (Homotopy.ofEq (Category.id_comp _))).trans
    (((Homotopy.refl (shuffleMap X)).comp h2).trans (Homotopy.ofEq (Category.comp_id _)))

instance quasiIso_shuffleMap (X : BisimplicialObject C) : QuasiIso (shuffleMap X) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ← (eilenbergZilberHomotopyShuffle X).homologyMap_eq n]
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance

/-- The outer simplicial object at inner degree `q`: `p ↦ X_{p,q}`. -/
abbrev outerRow (X : BisimplicialObject C) (q : ℕ) : SimplicialObject C :=
  X ⋙ (evaluation _ _).obj (op ⦋q⦌)

/-- The map of outer rows induced by a bisimplicial map. -/
abbrev outerRowMap {X Y : BisimplicialObject C} (f : X ⟶ Y) (q : ℕ) :
    outerRow X q ⟶ outerRow Y q :=
  Functor.whiskerRight f ((evaluation _ _).obj (op ⦋q⦌))

/-- Row `q` of the double complex is the alternating face complex of the outer row. -/
def rowIso (X : BisimplicialObject C) (q : ℕ) :
    ((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (doubleComplex X) ≅
      (alternatingFaceMapComplex C).obj (outerRow X q) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i j (rfl : j + 1 = i)
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    symm
    change (((alternatingFaceMapComplex (SimplicialObject C)).obj X).d (j + 1) j).app (op ⦋q⦌) = _
    rw [alternatingFaceMapComplex_obj_d, alternatingFaceMapComplex_obj_d,
      AlternatingFaceMapComplex.objD, AlternatingFaceMapComplex.objD, NatTrans.app_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NatTrans.app_zsmul]
    rfl)

def rowIso_naturality {X Y : BisimplicialObject C} (f : X ⟶ Y) (q : ℕ) :
    Arrow.mk (((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (((alternatingFaceMapComplex C).mapHomologicalComplex _).map
          ((alternatingFaceMapComplex (SimplicialObject C)).map f))) ≅
      Arrow.mk ((alternatingFaceMapComplex C).map (outerRowMap f q)) :=
  Arrow.isoMk (rowIso X q) (rowIso Y q) (by ext; simp [rowIso])

theorem quasiIso_F₁_map_of_rows {X Y : BisimplicialObject C} (f : X ⟶ Y)
    (hrows : ∀ q, QuasiIso ((alternatingFaceMapComplex C).map (outerRowMap f q))) :
    QuasiIso (F₁.map f) := by
  refine HomologicalComplex₂.quasiIso_total_map_of_rows _ fun q => ?_
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (rowIso_naturality f q)).mpr (hrows q)

/-- **Diagonal homology comparison.** A bisimplicial map which is a quasi-isomorphism on the
alternating face complexes of every outer row induces a quasi-isomorphism on the alternating face
complexes of the diagonals. -/
theorem quasiIso_diag_of_rows {X Y : BisimplicialObject C} (f : X ⟶ Y)
    (hrows : ∀ q, QuasiIso ((alternatingFaceMapComplex C).map (outerRowMap f q))) :
    QuasiIso (F₂.map f) := by
  have h1 : QuasiIso (F₁.map f) := quasiIso_F₁_map_of_rows f hrows
  have h2 : QuasiIso (F₁.map f ≫ shuffleMap Y) := inferInstance
  rw [shuffleMap_naturality] at h2
  exact quasiIso_of_comp_left (shuffleMap X) (F₂.map f)

omit [Abelian C] in
/-- The diagonal of the transposed bisimplicial object is the diagonal. -/
def diagFlipIso (X : BisimplicialObject C) : diag.obj X.flip ≅ diag.obj X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {Δ Δ'} θ => by
    erw [Category.comp_id, Category.id_comp]
    change (X.obj Δ).map θ ≫ (X.map θ).app Δ' = (X.map θ).app Δ ≫ (X.obj Δ').map θ
    exact (X.map θ).naturality θ)

omit [Abelian C] in
theorem diagFlipIso_naturality {X Y : BisimplicialObject C} (f : X ⟶ Y) :
    BisimplicialObject.diag.map ((flipFunctor _ _ _).map f) ≫ (diagFlipIso Y).hom =
      (diagFlipIso X).hom ≫ BisimplicialObject.diag.map f := by
  ext Δ
  simp only [NatTrans.comp_app, diagFlipIso]
  erw [Category.comp_id, Category.id_comp]
  rfl

/-- **Diagonal homology comparison, column form.** If every inner simplicial map
`X_{p,•} ⟶ Y_{p,•}` is a quasi-isomorphism on alternating face complexes, so is the diagonal. -/
theorem quasiIso_diag_of_columns {X Y : BisimplicialObject C} (f : X ⟶ Y)
    (hcols : ∀ p, QuasiIso ((alternatingFaceMapComplex C).map (f.app (op ⦋p⦌)))) :
    QuasiIso (F₂.map f) := by
  have h : QuasiIso (F₂.map ((flipFunctor _ _ _).map f)) :=
    quasiIso_diag_of_rows _ fun q => hcols q
  refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).mp h
  exact Arrow.isoMk ((alternatingFaceMapComplex C).mapIso (diagFlipIso X))
    ((alternatingFaceMapComplex C).mapIso (diagFlipIso Y)) (by
      simp only [Arrow.mk_hom, Functor.mapIso_hom, F₂, Functor.comp_map]
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (diagFlipIso_naturality f).symm)

end StableAdams.ConnectiveComplexKTheory
