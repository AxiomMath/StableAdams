module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.Undercategory
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.Cofinality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Resolution bars in the larger universe

All indexing categories are small in a chosen larger
universe: for `M : Type u` with `Category.{v}`, `S_Xᵒᵖ × T_Y : Type (max u v)` (homs in `v`) is
made small by `ULiftHom` (`Ibig`), `(Δᵒᵖ)²` by `AsSmall` (`Abig`); the coefficients
`K_q(U, V) = 𝓜(U, V)_q` are lifted to `Type (max u v)` (`Kbig q`). The nerve of `AsSmall C` is
the lift of the nerve of `C` (`nerveAsSmallIso`).

* `uBig : Abig ⥤ Ibig`, the cofinal resolution functor `(n, m) ↦ (Xⁿ, Y_m)` (the product of the
  augmentations `x` and coaugmentations `y`); its composite with `Kbig q` is
  `(n, m) ↦ 𝓜(Xⁿ, Y_m)_q` (`uBig_Kbig_obj`);
* `wcontr_comma_uBig`: every comma nerve of `uBig` is weakly contractible, from
  `SkeletalCoendPresentation.SpecialCommaU.special_resolution_comma_contractibility` (in `SSet.{v}`) through
  `AsSmall`, `ULift` and `ULiftReal.wcontr_ulift`;
* `resolution_bar_cofinal`: for every `q`, the actual map
  `𝖻((Δᵒᵖ)², (n, m) ↦ 𝓜(Xⁿ, Y_m)_q) ⟶ 𝖻(S_Xᵒᵖ × T_Y, K_q)` induced by the resolution functor is a
  weak equivalence (ordinary bar cofinality, `SignedWordHammockDiagram.BarCof.bar_cofinal`).
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite Simplicial

universe v u v₀ u₀ w₀

namespace StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ResBar

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA (WContr toPt)

/-! ### Nerves of `AsSmall` -/

section AsSmallNerve

variable (C : Type u₀) [Category.{v₀} C]

/-- `N(AsSmall C) ≅ ULift (N C)`, chains unchanged. -/
def nerveAsSmallIso :
    nerve (AsSmall.{w₀} C) ≅ SSet.uliftFunctor.{w₀, max u₀ v₀}.obj (nerve C) :=
  NatIso.ofComponents (fun n =>
    { hom := TypeCat.ofHom fun c => ULift.up (c ⋙ AsSmall.down)
      inv := TypeCat.ofHom fun c => c.down ⋙ AsSmall.up
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

lemma wcontr_of_iso {X Y : SSet.{w₀}} (e : X ≅ Y) (h : WContr Y) : WContr X := by
  unfold WContr at h ⊢
  have : toPt X = e.hom ≫ toPt Y := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [this]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp h

/-- **`N(AsSmall C)` is weakly contractible if `N C` is.** -/
theorem wcontr_asSmall (h : WContr (nerve C)) : WContr (nerve (AsSmall.{w₀} C)) :=
  wcontr_of_iso (nerveAsSmallIso C) (ULiftReal.wcontr_ulift _ h)

end AsSmallNerve

/-! ### Comma categories of a lifted functor -/

section Comma

variable {A : Type u₀} [Category.{v₀} A] {I : Type u} [Category.{v} I] (F : A ⥤ I)

/-- The lift `AsSmall A ⥤ ULiftHom I` of `F`. -/
def liftF : AsSmall.{w₀} A ⥤ ULiftHom.{w₀} I := AsSmall.down ⋙ F ⋙ ULiftHom.up

variable (i : ULiftHom.{w₀} I)

/-- `i ↓ liftF F ⥤ AsSmall (i ↓ F)`. -/
def commaDown : StructuredArrow i (liftF F : AsSmall.{w₀} A ⥤ ULiftHom.{w₀} I) ⥤
    AsSmall.{w₀} (StructuredArrow (ULiftHom.objDown i) F) where
  obj P := AsSmall.up.obj (StructuredArrow.mk (Y := ULift.down P.right) (ULift.down P.hom))
  map {P Q} f := AsSmall.up.map (StructuredArrow.homMk (ULift.down f.right)
    (congrArg ULift.down (StructuredArrow.w f)))
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (commaDown F i).Faithful where
  map_injective {P Q} f g h := by
    have h' := congrArg (fun k => (ULift.down k).right) h
    apply StructuredArrow.hom_ext
    exact ULift.ext h'

instance : (commaDown F i).Full where
  map_surjective {P Q} g :=
    ⟨StructuredArrow.homMk (ULift.up (ULift.down g).right)
      (congrArg ULift.up (StructuredArrow.w (ULift.down g))), rfl⟩

instance : (commaDown F i).EssSurj where
  mem_essImage Y :=
    ⟨StructuredArrow.mk (Y := AsSmall.up.obj (ULift.down Y).right)
      (ULift.up (ULift.down Y).hom :
        i ⟶ (liftF F : AsSmall.{w₀} A ⥤ ULiftHom.{w₀} I).obj (AsSmall.up.obj (ULift.down Y).right)),
      ⟨Iso.refl _⟩⟩

instance : (commaDown F i).IsEquivalence where

end Comma

/-! ### The resolution bars -/

section Model

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SpecialCommaU MorphismProperty

variable {M : Type u} [Category.{v} M] [ModelCategory M] [HasColimitsOfSize.{0, 0} M]
  [HasLimitsOfSize.{0, 0} M] [SimplicialCategory M]
  (ffd₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (ffd₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))
  (X Y : McfS M)

/-- `S_Xᵒᵖ × T_Y`. -/
abbrev Ires : Type (max u v) := (SX (TFcf M) X)ᵒᵖ × TY (TCcf M) Y

/-- The resolution functor `u = xᵒᵖ × y : (Δᵒᵖ)² ⥤ S_Xᵒᵖ × T_Y`, `(n, m) ↦ (Xⁿ, Y_m)`. -/
noncomputable abbrev uRes : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Ires X Y :=
  (xF ffd₁ X).op.prod (yF ffd₂ Y)

/-- `(Δᵒᵖ)²`, small in the larger universe. -/
abbrev Abig : Type w₀ := AsSmall.{w₀} (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)

/-- `S_Xᵒᵖ × T_Y`, small in the larger universe. -/
abbrev Ibig : Type (max u v) := ULiftHom.{max u v} (Ires X Y)

/-- The resolution functor between the small models. -/
noncomputable def uBig : Abig.{max u v} ⥤ Ibig X Y := liftF (uRes ffd₁ ffd₂ X Y)

/-- `K_q`, lifted to `Type (max u v)`, as a diagram of discrete simplicial sets on
`S_Xᵒᵖ × T_Y`. -/
noncomputable def Kbig (q : ℕ) : Ibig X Y ⥤ SSet.{max u v} :=
  StrictSequentialSpectrumModel.RoofConv.Bar.discrete (ULiftHom.down ⋙ K (TFcf M) (TCcf M) X Y q ⋙ uliftFunctor.{u, v})

/-- The coefficients of the resolution bar: `(n, m) ↦ 𝓜(Xⁿ, Y_m)_q`. -/
lemma uBig_Kbig_obj (q : ℕ) (n m : SimplexCategoryᵒᵖ) :
    (uBig ffd₁ ffd₂ X Y ⋙ Kbig X Y q).obj (AsSmall.up.obj (n, m)) =
      (Functor.const SimplexCategoryᵒᵖ).obj
        (ULift.{u} ((K (TFcf M) (TCcf M) X Y q).obj (op ((xF ffd₁ X).obj n.unop), (yF ffd₂ Y).obj m))) := by
  rfl

/-- **Every comma nerve of the resolution functor is weakly contractible** (in the larger
universe). -/
theorem wcontr_comma_uBig (i : Ibig X Y) :
    WContr (nerve (StructuredArrow i (uBig ffd₁ ffd₂ X Y))) := by
  have h := (special_resolution_comma_contractibility ffd₁ ffd₂ X Y).2.2
    (unop (ULiftHom.objDown i).1) (ULiftHom.objDown i).2
  exact SignedWordHammockDiagram.ThmA.wcontr_of_equivalence (commaDown (uRes ffd₁ ffd₂ X Y) i).asEquivalence
    (wcontr_asSmall _ h)

/-- **Cofinality of resolution bars.** For every `q`, the
cofinal resolution functor induces a weak map
`𝖻((Δᵒᵖ)², (n, m) ↦ 𝓜(Xⁿ, Y_m)_q) ⟶ 𝖻(S_Xᵒᵖ × T_Y, K_q)` (the actual reindexing map
`(σ, f) ↦ (u σ, f)` of bars, `SignedWordHammockDiagram.BarCof.barReindex`). -/
theorem resolution_bar_cofinal (q : ℕ) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map
      (SignedWordHammockDiagram.BarCof.barReindex (uBig ffd₁ ffd₂ X Y) (Kbig X Y q))) :=
  SignedWordHammockDiagram.BarCof.bar_cofinal _ _ fun i => wcontr_comma_uBig ffd₁ ffd₂ X Y i

end Model

end StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ResBar
