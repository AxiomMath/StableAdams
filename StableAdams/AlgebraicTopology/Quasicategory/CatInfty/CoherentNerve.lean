module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Enrichment
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The core enrichment as a simplicial category; its coherent nerve `Cat_∞`

The ordinary arrows of the core enrichment are the original simplicial maps: `E ⟶ F` corresponds to
the constant family `𝟙 ⟶ 𝓕(E, F)`, equivalently to the degree-zero simplex `fst ≫ w` of the core (every
functor is a vertex of the core). This makes `QCatObj.{u}` a simplicial category in Mathlib's sense, and
its (inclusion-ordered, `ULift (Fin (n+1))`-thickening) coherent nerve `Cat_∞` is a quasicategory since
every hom object `(F^E)^≃` is Kan.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace QCatEnr

universe u

open SSet FunComplex QCat

/-- The ordinary category of quasicategories: arrows are the simplicial maps. -/
instance : Category.{u} QCatObj.{u} where
  Hom E F := E.X ⟶ F.X
  id E := 𝟙 E.X
  comp f g := (f ≫ g : _ ⟶ _)
  id_comp _ := Category.id_comp (obj := SSet.{u}) _
  comp_id _ := Category.comp_id (obj := SSet.{u}) _
  assoc _ _ _ := Category.assoc (obj := SSet.{u}) _ _ _

lemma hom_def (E F : QCatObj.{u}) : (E ⟶ F) = (E.X ⟶ F.X) := rfl

/-- Recover a map from a point of `𝓕(E, F)`. -/
noncomputable def ofPt {E F : SSet.{u}} [F.Quasicategory] (φ : 𝟙_ SSet.{u} ⟶ Core.FCore E F) : E ⟶ F :=
  lift (𝟙 E) (ProductCone.toPt E) ≫ ((φ.app (op ⦋0⦌) PUnit.unit).1 : E ⊗ Δ[0] ⟶ F)

lemma whisker_toPt (E : SSet.{u}) {Z : SSet.{u}} (m : Z ⟶ Δ[0]) :
    E ◁ m = fst E Z ≫ lift (𝟙 E) (ProductCone.toPt E) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [whiskerLeft_snd, Category.assoc, lift_snd]
    exact ProductCone.toPt_ext _ _

/-- **Ordinary arrows are the original simplicial maps**: `w ↦ {w}`. -/
noncomputable def ptEquiv (E F : SSet.{u}) [F.Quasicategory] : (E ⟶ F) ≃ (𝟙_ SSet.{u} ⟶ Core.FCore E F) where
  toFun := cstC
  invFun := ofPt
  left_inv w := by
    change lift (𝟙 E) (ProductCone.toPt E) ≫ fst E Δ[0] ≫ w = w
    rw [lift_fst_assoc, Category.id_comp]
  right_inv φ := by
    ext U ⟨⟩
    refine Subtype.ext ?_
    let φ₀ : E ⊗ Δ[0] ⟶ F := (φ.app (op ⦋0⦌) PUnit.unit).1
    have hn := NatTrans.naturality_apply φ (SimplexCategory.const U.unop ⦋0⦌ 0).op PUnit.unit
    have h1 : ((φ.app U PUnit.unit).1 : E ⊗ SSet.stdSimplex.obj U.unop ⟶ F) =
        (E ◁ SSet.stdSimplex.map (SimplexCategory.const U.unop ⦋0⦌ 0)) ≫ φ₀ :=
      congrArg Subtype.val hn
    change fst E (SSet.stdSimplex.obj U.unop) ≫ lift (𝟙 E) (ProductCone.toPt E) ≫ φ₀ = _
    refine Eq.trans ?_ h1.symm
    rw [whisker_toPt, Category.assoc]

/-- **The core enrichment as a simplicial category** (Mathlib's `SimplicialCategory`: enriched
ordinary category over `SSet.{u}`). -/
noncomputable instance simplicialCategory : SimplicialCategory QCatObj.{u} where
  toEnrichedCategory := enr
  homEquiv {E F} := ptEquiv E.X F.X
  homEquiv_id E := rfl
  homEquiv_comp {E F G} f g := by
    ext U ⟨⟩
    refine Subtype.ext ?_
    change fst E.X (SSet.stdSimplex.obj U.unop) ≫ f ≫ g =
      lift (fst E.X (SSet.stdSimplex.obj U.unop) ≫ f) (snd _ _) ≫ fst F.X _ ≫ g
    rw [lift_fst_assoc]
    exact (Category.assoc (obj := SSet.{u}) _ _ _).symm

/-- **Every hom object of the core enrichment is Kan.** -/
instance homC_kan (E F : QCatObj.{u}) : KanComplex (EnrichedCategory.Hom (V := SSet.{u}) E F) :=
  Core.core_kanComplex

/-- **The selected model of `Cat_∞`** (HTT Def. 3.0.0.1): the coherent nerve of the core enrichment. -/
noncomputable abbrev CatInf : SSet.{u + 1} := SimplicialNerve QCatObj.{u}

/-- **`Cat_∞` is a quasicategory.** -/
instance catInf_quasicategory : (CatInf.{u}).Quasicategory :=
  CoherentHorn.simplicialNerve_quasicategory QCatObj.{u} homC_kan

end QCatEnr

end StableAdams.SectionedFibrationClassification
