module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.Forget
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FinitelyPresentable
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Mapping cylinders of symmetric spectra and the families `J`, `J_p`

* `S⁰ = 𝟙` (the smash unit), `I₊ = Δ[1]₊` with endpoints `e₀, e₁ : S⁰ ⟶ I₊` and collapse
  `I₊ ⟶ S⁰`.
* For `f : A ⟶ B`, the tensor mapping cylinder `Cyl f = (A ⊗ I₊) ⊔_{A ⊗ S⁰} B` (glued at the end
  `e₁`), the bottom inclusion `cylIncl f : A ⟶ Cyl f` (at `e₀`) and the retraction
  `cylRetr f : Cyl f ⟶ B`, with `cylIncl f ≫ cylRetr f = f`.
* `λ_n : F_{n+1}C ⟶ F_n S⁰`, adjoint to the structure coordinate
  `C ≅ C ∧ S⁰ → C^{∧1} ∧ (F_n S⁰)_n → (F_n S⁰)_{n+1}`.
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor

/-- The vertex map `[n] ⟶ [0]`. -/
abbrev toZero (n : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ n := (SimplexCategory.const n.unop ⦋0⦌ 0).op

/-- The based map `S⁰ ⟶ X` sending the non-basepoint vertex to `x`. -/
noncomputable def fromUnit (X : PointedSSet.{0}) (x : X.right _⦋0⦌) : 𝟙_ PointedSSet.{0} ⟶ X :=
  Under.homMk
    { app n := ↾fun (o : Option PUnit) => o.elim (X.point n) (fun _ => X.right.map (toZero n) x)
      naturality n m g := by
        ext (o : Option PUnit)
        rcases o with _ | ⟨⟨⟩⟩
        · exact (X.map_point g).symm
        · change X.right.map (toZero m) x = X.right.map g (X.right.map (toZero n) x)
          rw [← CategoryTheory.Functor.map_comp_apply]
          congr 2 }
    (by
      ext n a
      exact (PointedSSet.hom_app X n a).symm)

/-- The non-basepoint vertex of `S⁰` as a map `Δ[0] ⟶ S⁰`. -/
noncomputable def unitVertex : Δ[0] ⟶ (𝟙_ PointedSSet.{0}).right where
  app n := ↾fun _ => PointedSSet.tensorUnitSimplex n
  naturality _ _ _ := rfl

/-- `I₊ = Δ[1]₊`. -/
noncomputable abbrev Iplus : PointedSSet.{0} := plus.obj Δ[1]

/-- The endpoint `i` of `I₊` as a based map `S⁰ ⟶ I₊`. -/
noncomputable def endpt (i : Fin 2) : 𝟙_ PointedSSet.{0} ⟶ Iplus :=
  fromUnit Iplus ((coprod.inr : Δ[1] ⟶ Δ[0] ⨿ Δ[1]).app _ (SSet.stdSimplex.const 1 i _))

/-- The collapse `I₊ ⟶ S⁰`. -/
noncomputable def collapse : Iplus ⟶ 𝟙_ PointedSSet.{0} :=
  Under.homMk (coprod.desc (𝟙_ PointedSSet.{0}).hom
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫ unitVertex)) (coprod.inl_desc _ _)

lemma endpt_collapse (i : Fin 2) : endpt i ≫ collapse = 𝟙 _ := by
  apply Under.UnderMorphism.ext
  ext n (o : Option PUnit)
  rcases o with _ | ⟨⟨⟩⟩
  · exact PointedSSet.app_point collapse n
  · change (coprod.desc (𝟙_ PointedSSet.{0}).hom
      (SSet.stdSimplex.isTerminalObj₀.from _ ≫ unitVertex)).app n
        ((Δ[0] ⨿ Δ[1]).map (toZero n) ((coprod.inr : Δ[1] ⟶ Δ[0] ⨿ Δ[1]).app _
          (SSet.stdSimplex.const 1 i _))) = PointedSSet.tensorUnitSimplex n
    rw [NatTrans.naturality_apply]
    have h : (coprod.desc (𝟙_ PointedSSet.{0}).hom
        (SSet.stdSimplex.isTerminalObj₀.from _ ≫ unitVertex)).app (op ⦋0⦌)
          ((coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]).app (op ⦋0⦌)
            (SSet.stdSimplex.const 1 i (op ⦋0⦌))) = PointedSSet.tensorUnitSimplex (op ⦋0⦌) :=
      congrArg (fun φ : (Δ[1] : SSet.{0}) ⟶ (𝟙_ PointedSSet.{0}).right =>
        φ.app (op ⦋0⦌) (SSet.stdSimplex.const 1 i (op ⦋0⦌))) (coprod.inr_desc _ _)
    rw [h]
    rfl

/-- `A ⊗ S⁰ ≅ A`. -/
noncomputable def tensorUnitIso (A : SymmetricSpectrum) :
    (spTensor.obj A).obj (𝟙_ PointedSSet.{0}) ≅ A :=
  ((ModLim.rtModFunctor SymmetricSequence.sphere).obj A).mapIso unitSeqIso ≪≫
    ModLim.rtModUnitIso SymmetricSequence.sphere A

variable {A B : SymmetricSpectrum} (f : A ⟶ B)

/-- The tensor mapping cylinder `(A ⊗ I₊) ⊔_{A ⊗ S⁰} B`, glued along `e₁`. -/
noncomputable abbrev Cyl : SymmetricSpectrum :=
  pushout ((spTensor.obj A).map (endpt 1)) ((tensorUnitIso A).hom ≫ f)

/-- The bottom inclusion `A ⟶ Cyl f` at `e₀`. -/
noncomputable def cylIncl : A ⟶ Cyl f :=
  (tensorUnitIso A).inv ≫ (spTensor.obj A).map (endpt 0) ≫ pushout.inl _ _

/-- The retraction `Cyl f ⟶ B`. -/
noncomputable def cylRetr : Cyl f ⟶ B :=
  pushout.desc ((spTensor.obj A).map collapse ≫ (tensorUnitIso A).hom ≫ f) (𝟙 B) (by
    rw [← CategoryTheory.Functor.map_comp_assoc, endpt_collapse,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])

/-- The mapping cylinder factorization `f = r ∘ c`. -/
theorem cylIncl_cylRetr : cylIncl f ≫ cylRetr f = f := by
  rw [cylIncl, cylRetr, Category.assoc, Category.assoc, pushout.inl_desc,
    ← CategoryTheory.Functor.map_comp_assoc, endpt_collapse, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_assoc]

/-- The structure coordinate `C ⟶ (F_n S⁰)_{n+1}`. -/
noncomputable def structCoord (n : ℕ) :
    PointedSSet.circle ⟶ (evSpectrum (n + 1)).obj ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})) :=
  (ρ_ PointedSSet.circle).inv ≫
    (toSmashPowOne PointedSSet.circle ⊗ₘ (freeSpectrumAdj n).unit.app (𝟙_ PointedSSet.{0})) ≫
      seqStructure ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})) n

/-- `λ_n : F_{n+1}C ⟶ F_n S⁰`, adjoint to the structure coordinate. -/
noncomputable def lam (n : ℕ) :
    (freeSpectrum (n + 1)).obj PointedSSet.circle ⟶ (freeSpectrum n).obj (𝟙_ PointedSSet.{0}) :=
  ((freeSpectrumAdj (n + 1)).homEquiv _ _).symm (structCoord n)

end StableAdams.SectionedFibrationClassification.SymSp
