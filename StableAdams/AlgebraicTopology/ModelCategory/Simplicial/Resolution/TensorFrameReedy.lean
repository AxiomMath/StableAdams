module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.TensorFrame
public import StableAdams.AlgebraicTopology.SimplicialSet.BoundaryFaceColimit
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ReedyCofibrant
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.ModelStructure

@[expose] public section

/-!
# The boundary `∂Δ[m]` as a latching colimit

* `latchToFace`, `faceToLatch`: the objects of the latching category
  `LatchObj (monomorphisms SimplexCategory) ⦋m⦌` of `Δ` at `[m]` are the proper faces `Face m`;
* `isColimitBdryLatchCocone`: `∂Δ[m]` is the colimit of the latching diagram `bdryLatchDiag m` of
  `Δ[•]` at `[m]`, with cocone the face inclusions `latchFaceι`;
* `isTerminalLimitOfIsTerminal`: a limit of terminal objects is terminal.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
 MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open ReedyFunctorialFactorization Reedy SimplexReedy Diagonal

/-! ### The boundary as a latching colimit -/

/-- A latching object of `Δ` at `[m]` as a proper face. -/
def latchToFace {m : ℕ} (a : LatchObj (monomorphisms SimplexCategory) ⦋m⦌) : Face m :=
  Face.mk' a.hom a.dir (LatchObj.deg_lt (r := reedy) a)

/-- A proper face as a latching object of `Δ` at `[m]`. -/
def faceToLatch {m : ℕ} (b : Face m) : LatchObj (monomorphisms SimplexCategory) ⦋m⦌ where
  src := b.tgt.unop
  hom := b.hom.unop
  dir := b.inv
  ne h := by
    have := congrArg SimplexCategory.len (eq_of_identities h)
    have := b.len_lt
    simp_all

/-- The face inclusion `Δ[s] ⟶ ∂Δ[m]` of a latching object `s ↪ [m]`. -/
noncomputable def latchFaceι {m : ℕ} (a : LatchObj (monomorphisms SimplexCategory) ⦋m⦌) :
    SSet.stdSimplex.{u}.obj a.src ⟶ (∂Δ[m] : SSet.{u}) :=
  faceι (latchToFace a)

@[reassoc (attr := simp)]
lemma latchFaceι_ι {m : ℕ} (a : LatchObj (monomorphisms SimplexCategory) ⦋m⦌) :
    latchFaceι.{u} a ≫ (∂Δ[m]).ι = SSet.stdSimplex.map a.hom :=
  faceι_ι _

/-- The latching diagram of `Δ[•]` at `[m]`. -/
noncomputable abbrev bdryLatchDiag (m : ℕ) :
    LatchObj (monomorphisms SimplexCategory) ⦋m⦌ ⥤ SSet.{u} :=
  latchDiag reedy (le_refl (reedy.deg ⦋m⦌)) ⋙ (lt reedy (reedy.deg ⦋m⦌)).ι ⋙ SSet.stdSimplex

/-- The cocone of proper faces on `∂Δ[m]`, indexed by the latching category of `Δ` at `[m]`. -/
noncomputable def bdryLatchCocone (m : ℕ) : Cocone (bdryLatchDiag.{u} m) where
  pt := ∂Δ[m]
  ι :=
    { app a := latchFaceι a
      naturality a a' f := by
        have h : SSet.stdSimplex.map f.hom ≫ latchFaceι a' = latchFaceι a := by
          rw [← cancel_mono (∂Δ[m]).ι, Category.assoc, latchFaceι_ι, latchFaceι_ι,
            ← Functor.map_comp]
          exact congrArg SSet.stdSimplex.map f.w
        exact h.trans (Category.comp_id _).symm }

/-- **`∂Δ[m]` is the colimit of the latching diagram of `Δ[•]` at `[m]`.** -/
noncomputable def isColimitBdryLatchCocone (m : ℕ) : IsColimit (bdryLatchCocone.{u} m) := by
  let hF := faceCoconeIsColimit.{u} m
  let toS : Cocone (bdryLatchDiag.{u} m) → Cocone (faceDiag.{u} m).leftOp := fun s =>
    { pt := s.pt
      ι :=
        { app := fun b => s.ι.app (faceToLatch b.unop)
          naturality := fun b b' g => by
            let f : faceToLatch b.unop ⟶ faceToLatch b'.unop :=
              ⟨g.unop.hom.unop, g.unop.inv, congrArg Quiver.Hom.unop g.unop.w⟩
            exact s.ι.naturality f } }
  exact
    { desc := fun s => hF.desc (toS s)
      fac := fun s a => hF.fac (toS s) (op (latchToFace a))
      uniq := fun s f hf => hF.uniq (toS s) f fun b => hf (faceToLatch b.unop) }

/-! ### Limits of terminal objects -/

/-- A limit of terminal objects is terminal. -/
noncomputable def isTerminalLimitOfIsTerminal {J C : Type*} [Category J] [Category C]
    (F : J ⥤ C) [HasLimit F] (h : ∀ j, IsTerminal (F.obj j)) : IsTerminal (limit F) :=
  IsTerminal.ofUniqueHom
    (fun Y => limit.lift F ⟨Y, ⟨fun j => (h j).from Y, fun _ _ _ => (h _).hom_ext _ _⟩⟩)
    (fun _ _ => limit.hom_ext fun _ => (h _).hom_ext _ _)

set_option linter.unusedSectionVars false

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
