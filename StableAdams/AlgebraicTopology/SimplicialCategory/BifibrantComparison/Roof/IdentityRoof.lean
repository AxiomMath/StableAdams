module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.BarComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ParameterSimplex
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.MappingSpaceInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The repeated identity-roof map is weak

For the stipulated simplicial model data `D`
on `M`, `C = 𝓜_cf`, `S_X` the trivial fibrations over `X` and `T_Y` the trivial cofibrations
under `Y`: the repeated identity-roof map `z : 𝓜(X, Y) ⟶ diag_q N Z_q(X, Y)` is a weak
equivalence (`identity_roof_diagonal_weak`).

Proof: with `I = S_Xᵒᵖ × T_Y` (small models of `StrongCotensorPrefixRefinement.RoofBar`) and the
simplicial coefficient diagram `K(U, V) = 𝓜(U, V)` (`Ksimp`), the maps `f ↦ j f p` out of the
constant diagram (`kappa`) are weak by simplicial mapping invariance (`kappa_weak`), so the bar map
`𝖻(I, 𝓜(X, Y)) ⟶ 𝖻(I, K)` is weak (`SignedWordHammockDiagram.BarCof.real_weak`); the identity pair is initial in
`I` (`isInitialP₀`), so the vertex inclusion `𝓜(X, Y) ⟶ N I × 𝓜(X, Y)` is weak (`vtx_weak`).
The diagonal of the bars of the discrete `K_q` is this simplicial-coefficient bar (`Ξ`), and the
mixed-variance comparison (`RoofBar.mixed_variance_roof_bar_comparison`) with its strict
identity-pair compatibility identifies the composite with `z` up to the weak maps of the zigzag.
-/

open CategoryTheory Limits Opposite Simplicial SimplicialCategory MonoidalCategory
  HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.RoofBar

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedZ
  StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (TF TC : MorphismProperty C)
  (X Y : C)

/-- The index category `I = S_Xᵒᵖ × T_Y`. -/
abbrev Iix : Type (max u v) := (Sb TF X)ᵒᵖ × Tb TC Y

/-- **The simplicial coefficient diagram** `K(U, V) = 𝓜(U, V)` on `I`. -/
noncomputable abbrev Ksimp : Iix TF TC X Y ⥤ SSet.{max u v} := (Kfam TF TC X Y).flip

/-- **The diagonal of the bars of the discrete `K_q` is the simplicial-coefficient bar.** -/
noncomputable def Ξ : Bisimplicial.diag.obj (Xfam TF TC X Y ⋙ n₁₁.{max u v}) ≅
    Bar.real (Ksimp TF TC X Y) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    ext x
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (NatTrans.naturality_apply ((Kfam TF TC X Y).map θ) _ x.2).symm)

variable [TF.ContainsIdentities] [TC.ContainsIdentities]

/-- The identity pair. -/
abbrev P₀ : Iix TF TC X Y := (op (s₀ TF X), t₀ TC Y)

/-- `1_X` is terminal in the small model of `S_X`. -/
def isTerminal_s₀ : IsTerminal (s₀ TF X) :=
  IsTerminal.ofUniqueHom (fun s => ULift.up ((SX.isTerminal X).from (ULiftHom.objDown s)))
    (fun s m => ULift.ext ((SX.isTerminal X).hom_ext _ _))

/-- `1_Y` is initial in the small model of `T_Y`. -/
def isInitial_t₀ : IsInitial (t₀ TC Y) :=
  IsInitial.ofUniqueHom (fun t => ULift.up ((TY.isInitial Y).to (ULiftHom.objDown t)))
    (fun t m => ULift.ext ((TY.isInitial Y).hom_ext _ _))

/-- **The identity pair is initial in `I`.** -/
def isInitialP₀ : IsInitial (P₀ TF TC X Y) :=
  IsInitial.ofUniqueHom (fun P => (((isTerminal_s₀ TF X).from P.1.unop).op,
      (isInitial_t₀ TC Y).to P.2))
    (fun P m => Prod.ext (Quiver.Hom.unop_inj ((isTerminal_s₀ TF X).hom_ext _ _))
      ((isInitial_t₀ TC Y).hom_ext _ _))

/-- `𝓜(X, Y)`. -/
abbrev Mxy : SSet.{max u v} := sHom X Y ⋙ uliftFunctor.{u, v}

/-- **`f ↦ j f p`**, from the constant diagram on `𝓜(X, Y)`. -/
noncomputable def kappa : (Functor.const (Iix TF TC X Y)).obj (Mxy X Y) ⟶ Ksimp TF TC X Y where
  app P := coefIncl TF TC X Y ≫ (Ksimp TF TC X Y).map ((isInitialP₀ TF TC X Y).to P)
  naturality P P' m := by
    change 𝟙 _ ≫ _ = (_ ≫ _) ≫ _
    rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
    congr 2
    exact (isInitialP₀ TF TC X Y).hom_ext _ _

/-- The vertex inclusion `𝓜(X, Y) ⟶ 𝖻(I, 𝓜(X, Y)) = N I × 𝓜(X, Y)` at the identity pair. -/
noncomputable def vtx : Mxy X Y ⟶ Bar.real ((Functor.const (Iix TF TC X Y)).obj (Mxy X Y)) where
  app k := TypeCat.ofHom fun f =>
    ⟨(nerve (Iix TF TC X Y)).map (SimplexCategory.const k.unop ⦋0⦌ 0).op
      (ComposableArrows.mk₀ (P₀ TF TC X Y)), f⟩
  naturality _ _ _ := rfl

/-- The vertex `Δ[0] ⟶ N I` at the identity pair. -/
noncomputable abbrev v₀ : (nerve (Iix TF TC X Y)) _⦋0⦌ := ComposableArrows.mk₀ (P₀ TF TC X Y)

/-- `𝓜(X, Y) ≅ Δ[0] × 𝓜(X, Y)`. -/
noncomputable def unitIso : Mxy X Y ≅ Δ[0] ⊗ Mxy X Y where
  hom := CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  inv := CartesianMonoidalCategory.snd _ _
  hom_inv_id := by simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp

lemma vtx_eq : vtx TF TC X Y ≫ (SignedWordHammockDiagram.BarCof.realConstIso (Mxy X Y)).hom =
    (unitIso X Y).hom ≫ (SSet.const (v₀ TF TC X Y) ⊗ₘ 𝟙 _) := rfl

/-- **The vertex inclusion is weak.** -/
theorem vtx_weak : SSetW.IsWeakEquivalence (vtx TF TC X Y) := by
  have h1 : SSetW.IsWeakEquivalence (SSet.const (v₀ TF TC X Y) ⊗ₘ 𝟙 (Mxy X Y)) :=
    SSetW.isWeakEquivalence_tensorHom
      (SignedWordHammockDiagram.BarCof.vertex_weak_of_initial (isInitialP₀ TF TC X Y) _)
      (SSetW.isWeakEquivalence_id _)
  have h2 : SSetW.IsWeakEquivalence (vtx TF TC X Y ≫ (SignedWordHammockDiagram.BarCof.realConstIso (Mxy X Y)).hom) := by
    rw [vtx_eq]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp h1
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) h2

end General

/-! ### The stipulated simplicial model category -/

section Model

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) (X Y : McfS M)

/-- `Ksimp.map m` is the mapping-complex action `f ↦ j f p`. -/
lemma Ksimp_map_eq {P P' : Iix (TFcf M) (TCcf M) X Y} (m : P ⟶ P') :
    (Ksimp (TFcf M) (TCcf M) X Y).map m = SSet.uliftFunctor.{u, v}.map
      (((sHomFunctor (McfS M)).obj (op _)).map m.2.down.hom.right ≫
        (((sHomFunctor (McfS M)).map m.1.unop.down.hom.left.op).app _)) := by
  ext k x
  apply ULift.ext
  change (degF (C := McfS M) _).map _ ≫ x.down ≫ (degF (C := McfS M) _).map _ = _
  erw [RestrictedEndRoofComparison.DT.comp_degF (C := McfS M), RestrictedEndRoofComparison.DT.degF_comp (C := McfS M)]
  rfl

include D in
/-- **The maps `f ↦ j f p` are weak** (simplicial mapping invariance). -/
theorem kappa_weak (P : Iix (TFcf M) (TCcf M) X Y) :
    SSetW.IsWeakEquivalence ((kappa (TFcf M) (TCcf M) X Y).app P) := by
  have := coefIncl_isIso (TFcf M) (TCcf M) X Y
  refine (SSetW.isWeakEquivalence_of_isIso (coefIncl (TFcf M) (TCcf M) X Y)).comp ?_
  rw [Ksimp_map_eq]
  refine MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ ?_
  set m := (isInitialP₀ (TFcf M) (TCcf M) X Y).to P
  have ha : weakEquivalences M m.1.unop.down.hom.left.hom :=
    SX.weak (W := Wcf M) (TFcf_le M) m.1.unop.down
  have hb : weakEquivalences M m.2.down.hom.right.hom :=
    TY.weak (W := Wcf M) (TCcf_le M) m.2.down
  have : IsCofibrant P.1.unop.objDown.obj.left.obj := P.1.unop.objDown.obj.left.property.1
  have : IsCofibrant X.obj := X.property.1
  have : IsFibrant Y.obj := Y.property.2
  have : IsFibrant P.2.objDown.obj.right.obj := P.2.objDown.obj.right.property.2
  have : IsFibrant (ULiftHom.objDown (P₀ (TFcf M) (TCcf M) X Y).2).obj.right.obj := Y.property.2
  have : IsCofibrant (ULiftHom.objDown (P₀ (TFcf M) (TCcf M) X Y).1.unop).obj.left.obj :=
    X.property.1
  have : WeakEquivalence m.1.unop.down.hom.left.hom := (weakEquivalence_iff _).2 ha
  have : WeakEquivalence m.2.down.hom.right.hom := (weakEquivalence_iff _).2 hb
  exact (PuncturedCellRetraction.SimplicialModelData.isWeakEquivalence_sHom_map D _ m.2.down.hom.right.hom).comp
    (PuncturedCellRetraction.SimplicialModelData.isWeakEquivalence_sHom_comap D _ m.1.unop.down.hom.left.hom)

/-- The bar coefficient inclusion at the identity pair is `vtx` followed by the bar map of
`f ↦ j f p`, through `Ξ`. -/
lemma diagSec10_eq :
    coefIncl (TFcf M) (TCcf M) X Y ≫ diagSec (Sb (TFcf M) X) (Tb (TCcf M) Y) (s₀ (TFcf M) X)
        (t₀ (TCcf M) Y) (Kfam (TFcf M) (TCcf M) X Y) 10 ≫ (Ξ (TFcf M) (TCcf M) X Y).hom =
      vtx (TFcf M) (TCcf M) X Y ≫
        Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barMap (kappa (TFcf M) (TCcf M) X Y)) := by
  ext k f
  refine Sigma.ext rfl (heq_of_eq ?_)
  let f' : (Kl (TFcf M) (TCcf M) X Y k.unop.len).obj (P₀ (TFcf M) (TCcf M) X Y) := f
  change ((Kl (TFcf M) (TCcf M) X Y k.unop.len).map _) f' =
    ((Kl (TFcf M) (TCcf M) X Y k.unop.len).map _) f'
  exact congrArg (fun m => ((Kl (TFcf M) (TCcf M) X Y k.unop.len).map m) f')
    ((isInitialP₀ (TFcf M) (TCcf M) X Y).hom_ext _ _)

include D in
/-- **The bar coefficient inclusion at the identity pair is weak.** -/
theorem diagSec10_weak :
    SSetW.IsWeakEquivalence (diagSec (Sb (TFcf M) X) (Tb (TCcf M) Y) (s₀ (TFcf M) X)
      (t₀ (TCcf M) Y) (Kfam (TFcf M) (TCcf M) X Y) 10) := by
  have := coefIncl_isIso (TFcf M) (TCcf M) X Y
  have hr : SSetW.IsWeakEquivalence (vtx (TFcf M) (TCcf M) X Y ≫
        Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barMap (kappa (TFcf M) (TCcf M) X Y))) :=
    (vtx_weak _ _ X Y).comp (SignedWordHammockDiagram.BarCof.real_weak _ (kappa_weak D X Y))
  rw [← diagSec10_eq X Y] at hr
  have h2 := SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) hr
  have : IsIso (Ξ (TFcf M) (TCcf M) X Y).hom := Iso.isIso_hom _
  exact SSetW.IsWeakEquivalence.of_comp_left
    (SSetW.isWeakEquivalence_of_isIso (Ξ (TFcf M) (TCcf M) X Y).hom) h2

include D in
/-- For `C = 𝓜_cf` (with `S_X` the trivial
fibrations over `X` and `T_Y` the trivial cofibrations under `Y`), the repeated identity-roof map
`z : 𝓜(X, Y) ⟶ diag_q N Z_q(X, Y)` is a weak equivalence. -/
theorem identity_roof_diagonal_weak :
    SSetW.IsWeakEquivalence (zMap (TFcf M) (TCcf M) X Y) := by
  have H := mixed_variance_roof_bar_comparison (TFcf M) (TCcf M) X Y
  have hd := H.2.2.1
  have hz := H.2.2.2.1
  have hs := mixed_family_diagonal_sections (Sb (TFcf M) X) (Tb (TCcf M) Y) (s₀ (TFcf M) X)
    (t₀ (TCcf M) Y) (Kfam (TFcf M) (TCcf M) X Y)
  have w10 := diagSec10_weak D X Y
  have w9 := SSetW.IsWeakEquivalence.of_comp_left hd.2.2.2.2.2.2.2.2.2.2
    (hs.2.2.2.2.2.2.2.2.2.symm ▸ w10)
  have w8 := hs.2.2.2.2.2.2.2.2.1 ▸ w9.comp hd.2.2.2.2.2.2.2.2.2.1
  have w7 := SSetW.IsWeakEquivalence.of_comp_left hd.2.2.2.2.2.2.2.2.1
    (hs.2.2.2.2.2.2.2.1.symm ▸ w8)
  have w6 := hs.2.2.2.2.2.2.1 ▸ w7.comp hd.2.2.2.2.2.2.2.1
  have w5 := SSetW.IsWeakEquivalence.of_comp_left hd.2.2.2.2.2.2.1
    (hs.2.2.2.2.2.1.symm ▸ w6)
  have w4 := hs.2.2.2.2.1 ▸ w5.comp hd.2.2.2.2.2.1
  have w3 := hs.2.2.2.1 ▸ w4.comp hd.2.2.2.2.1
  have w2 := SSetW.IsWeakEquivalence.of_comp_left hd.2.2.2.1 (hs.2.2.1.symm ▸ w3)
  have w1 := hs.2.1 ▸ w2.comp hd.2.2.1
  have w0 := SSetW.IsWeakEquivalence.of_comp_left hd.2.1 (hs.1.symm ▸ w1)
  have := coefIncl_isIso (TFcf M) (TCcf M) X Y
  have hzw : SSetW.IsWeakEquivalence
      (zMap (TFcf M) (TCcf M) X Y ≫ Bisimplicial.diag.map (NZiso (TFcf M) (TCcf M) X Y).hom) := by
    rw [hz]; exact (SSetW.isWeakEquivalence_of_isIso _).comp w0
  have : IsIso (Bisimplicial.diag.map (NZiso (TFcf M) (TCcf M) X Y).hom) :=
    Functor.map_isIso _ _
  exact SSetW.IsWeakEquivalence.of_comp_left
    (SSetW.isWeakEquivalence_of_isIso (Bisimplicial.diag.map (NZiso (TFcf M) (TCcf M) X Y).hom)) hzw

end Model

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.RoofBar
