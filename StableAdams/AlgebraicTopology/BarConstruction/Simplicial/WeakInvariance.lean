module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordinary simplicial bars: weak invariance, contractible nerves, constant coefficients

For the bar `𝖡(I, F)` and its diagonal
`𝖻(I, F)` (`StrictSequentialSpectrumModel.RoofConv.Bar`):

* `barMap α`: the bar is functorial in the coefficient diagram;
* `real_weak`: an objectwise weak equivalence `α : F ⟶ G` induces a weak equivalence
  `𝖻(I, F) ⟶ 𝖻(I, G)` (each column is a coproduct of the given weak maps,
  `SimplicialModelFunctionComplex.isWeakEquivalence_sigmaMap`; then bisimplicial diagonal invariance
  `Diagonal.diag_weakEquivalence_of_levelwise`);
* `vertex_weak_of_initial`: if `I` has an initial object, the inclusion of any vertex
  `Δ[0] ⟶ N I` is weak;
* `realConstIso`: for a constant diagram `L`, `𝖻(I, L) ≅ N I × L`.

Empty categories and empty values are included in all statements.  Cofinality
(`𝖻(A, F u) ⟶ 𝖻(I, F)` weak for `u` with weakly contractible comma nerves) is
`SignedWordHammockDiagram.BarCof.bar_cofinal`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.BarCof

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar

variable {I : Type w} [Category.{w} I]

/-! ### Functoriality in the coefficients -/

/-- The column map `𝖡(I, F)_n ⟶ 𝖡(I, G)_n` induced by `α : F ⟶ G`. -/
def colNat {F G : I ⥤ SSet.{w}} (α : F ⟶ G) (n : ℕ) : col F n ⟶ col G n where
  app m := TypeCat.ofHom fun x => ⟨x.1, (α.app (x.1.obj 0)).app m x.2⟩
  naturality m m' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (α.app (x.1.obj 0)).app m' ((F.obj (x.1.obj 0)).map φ x.2)⟩ :
        Σ σ : ComposableArrows I n, (G.obj (σ.obj 0)).obj m') =
      ⟨x.1, (G.obj (x.1.obj 0)).map φ ((α.app (x.1.obj 0)).app m x.2)⟩
    exact Sigma.ext rfl (heq_of_eq (NatTrans.naturality_apply (α.app (x.1.obj 0)) φ x.2))

/-- **The bar is functorial in the coefficient diagram.** -/
def barMap {F G : I ⥤ SSet.{w}} (α : F ⟶ G) : bar F ⟶ bar G where
  app n := colNat α n.unop.len
  naturality n n' θ := by
    ext m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (α.app _).app m ((F.map (head x.1 θ.unop)).app m x.2) =
      (G.map (head x.1 θ.unop)).app m ((α.app (x.1.obj 0)).app m x.2)
    exact congrArg (fun φ : F.obj (x.1.obj 0) ⟶ G.obj _ => (φ.app m) x.2)
      (α.naturality (head x.1 θ.unop))

/-! ### Columns are coproducts -/

/-- The inclusion of the summand `σ`. -/
def colι (F : I ⥤ SSet.{w}) {n : ℕ} (σ : ComposableArrows I n) : F.obj (σ.obj 0) ⟶ col F n where
  app _ := TypeCat.ofHom fun x => ⟨σ, x⟩
  naturality _ _ _ := rfl

/-- `col F n` is the coproduct `∐_σ F(σ₀)`. -/
def colIsColimit (F : I ⥤ SSet.{w}) (n : ℕ) :
    IsColimit (Cofan.mk (col F n) (fun σ : ComposableArrows I n => colι F σ)) :=
  Cofan.IsColimit.mk _
    (fun s =>
      { app := fun m => TypeCat.ofHom fun x => (s.inj x.1).app m x.2
        naturality := fun m m' φ => by
          refine ConcreteCategory.hom_ext _ _ fun x => ?_
          exact NatTrans.naturality_apply (s.inj x.1) φ x.2 })
    (fun s σ => rfl)
    (fun s m hm => by
      ext k x
      exact congrArg (fun φ => φ.app k x.2) (hm x.1))

attribute [local instance] KanQuillen.modelCategory

/-- The column map is the coproduct of the components of `α`. -/
theorem colNat_weak {F G : I ⥤ SSet.{w}} (α : F ⟶ G)
    (hα : ∀ i, SSetW.IsWeakEquivalence (α.app i)) (n : ℕ) :
    SSetW.IsWeakEquivalence (colNat α n) := by
  have hs := SimplicialModelFunctionComplex.isWeakEquivalence_sigmaMap (fun σ : ComposableArrows I n => α.app (σ.obj 0))
    (fun σ => hα _)
  let eF := (colIsColimit F n).coconePointUniqueUpToIso (colimit.isColimit _)
  let eG := (colIsColimit G n).coconePointUniqueUpToIso (colimit.isColimit _)
  have hsq : colNat α n ≫ eG.hom = eF.hom ≫ Limits.Sigma.map (fun σ : ComposableArrows I n => α.app (σ.obj 0)) := by
    apply (colIsColimit F n).hom_ext
    intro j
    rcases j with ⟨σ⟩
    have h1 := (colIsColimit F n).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨σ⟩
    have h2 := (colIsColimit G n).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨σ⟩
    have h1' : colι F σ ≫ eF.hom = Sigma.ι (fun σ : ComposableArrows I n => F.obj (σ.obj 0)) σ :=
      h1
    have h2' : colι G σ ≫ eG.hom = Sigma.ι (fun σ : ComposableArrows I n => G.obj (σ.obj 0)) σ :=
      h2
    have h3 : colι F σ ≫ colNat α n = α.app (σ.obj 0) ≫ colι G σ := rfl
    change colι F σ ≫ colNat α n ≫ eG.hom = colι F σ ≫ eF.hom ≫ _
    rw [reassoc_of% h3, h2', reassoc_of% h1', Sigma.ι_map]
  rw [← KanQuillen.weakEquivalence_iff] at hs ⊢
  have : WeakEquivalence (colNat α n ≫ eG.hom) := by rw [hsq]; infer_instance
  exact weakEquivalence_of_postcomp _ eG.hom

/-- **Objectwise weak invariance of the bar.** -/
theorem real_weak {F G : I ⥤ SSet.{w}} (α : F ⟶ G)
    (hα : ∀ i, SSetW.IsWeakEquivalence (α.app i)) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (barMap α)) :=
  Diagonal.diag_weakEquivalence_of_levelwise _ fun n => colNat_weak α hα n.unop.len

/-! ### Constant coefficients -/

/-- **`𝖻(I, L) ≅ N I × L` for a constant diagram `L`.** -/
def realConstIso (L : SSet.{w}) : real ((Functor.const I).obj L) ≅ nerve I ⊗ L :=
  NatIso.ofComponents
    (fun m => (Equiv.sigmaEquivProd (ComposableArrows I m.unop.len) (L.obj m)).toIso)
    (fun _ => rfl)

/-! ### Vertices of nerves with initial or terminal objects -/

section Vertex

variable {C : Type w} [SmallCategory C]

/-- A map with a section `s` such that `f ≫ s` is homotopic to the identity (homotopy in the
other direction) is weak. -/
theorem isWeakEquivalence_of_deformation' {X Y : SSet.{w}} (f : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 Y) (H : X ⊗ Δ[1] ⟶ X) (h₀ : SSet.ι₀ ≫ H = f ≫ s) (h₁ : SSet.ι₁ ≫ H = 𝟙 X) :
    SSetW.IsWeakEquivalence f := by
  have hom := (KanQuillen.homotopic_of_homotopy H h₀ h₁).symm
  unfold SSetW.IsWeakEquivalence
  refine IsWeakHomotopyEquivalence.of_comp_of_comp (g := (SSet.toTop.map s).hom) ?_ ?_
  · rw [← TopCat.hom_comp, ← Functor.map_comp]
    rw [CategoryTheory.Functor.map_id, TopCat.hom_id] at hom
    exact IsWeakHomotopyEquivalence.of_homotopic hom IsWeakHomotopyEquivalence.id
  · rw [← TopCat.hom_comp, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, TopCat.hom_id]
    exact IsWeakHomotopyEquivalence.id

/-- `c ↦ (I ⟶ c)` for an initial object `I`. -/
def fromInit {I₀ : C} (hI : IsInitial I₀) : C ⥤ ComposableArrows C 1 where
  obj c := ComposableArrows.mk₁ (hI.to c)
  map f := ComposableArrows.homMk₁ (𝟙 I₀) f (hI.hom_ext _ _)
  map_id _ := ComposableArrows.hom_ext₁ rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ (Category.id_comp _).symm rfl

/-- The contraction of `N C` from the initial vertex. -/
def initContraction {I₀ : C} (hI : IsInitial I₀) : nerve C ⊗ Δ[1] ⟶ nerve C where
  app _ := TypeCat.ofHom fun z =>
    Functor.prod' z.1 (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor ⋙
      Functor.uncurry.obj (fromInit hI)
  naturality _ _ _ := rfl

lemma ι₁_initContraction {I₀ : C} (hI : IsInitial I₀) : SSet.ι₁ ≫ initContraction hI = 𝟙 _ := by
  ext q F
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((fromInit hI).map (F.map h)).app 1 ≫ ((fromInit hI).obj (F.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma ι₀_initContraction {I₀ : C} (hI : IsInitial I₀) :
    SSet.ι₀ ≫ initContraction hI = SSet.const (RelativeCategoryHammocks.DeltaComma.termVertex I₀) := by
  ext q F
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((fromInit hI).map (F.map h)).app 0 ≫ ((fromInit hI).obj (F.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

attribute [local instance] KanQuillen.modelCategory

lemma vertex_weak_of_toPoint {X : SSet.{w}}
    (h : SSetW.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from X)) (v : X _⦋0⦌) :
    SSetW.IsWeakEquivalence (SSet.const v : Δ[0] ⟶ X) := by
  rw [← KanQuillen.weakEquivalence_iff] at h ⊢
  have hc : (SSet.const v : Δ[0] ⟶ X) ≫ SSet.stdSimplex.isTerminalObj₀.from X = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : WeakEquivalence ((SSet.const v : Δ[0] ⟶ X) ≫ SSet.stdSimplex.isTerminalObj₀.from X) := by
    rw [hc]; infer_instance
  exact weakEquivalence_of_postcomp _ (SSet.stdSimplex.isTerminalObj₀.from X)

/-- **If `C` has an initial object, the inclusion of any vertex `Δ[0] ⟶ N C` is weak.** -/
theorem vertex_weak_of_initial {I₀ : C} (hI : IsInitial I₀) (v : (nerve C) _⦋0⦌) :
    SSetW.IsWeakEquivalence (SSet.const v : Δ[0] ⟶ nerve C) := by
  refine vertex_weak_of_toPoint ?_ v
  exact isWeakEquivalence_of_deformation' _ (SSet.const (RelativeCategoryHammocks.DeltaComma.termVertex I₀))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (initContraction hI)
    (by rw [ι₀_initContraction]; rfl) (ι₁_initContraction hI)

end Vertex

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.BarCof
