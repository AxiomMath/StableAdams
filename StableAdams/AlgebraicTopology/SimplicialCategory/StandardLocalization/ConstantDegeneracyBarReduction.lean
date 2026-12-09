module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.WordNormalization
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.BarConstantParameter
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.BarComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.ConstantDegeneracy
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.HammockWordReduction
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The constant-degree hammock degeneracy is weak, separate universes

For the stipulated simplicial model category `M : Type u` with `Category.{v} M` (`ModelCategory M`,
`HasColimitsOfSize.{0, 0} M`, `HasLimitsOfSize.{0, 0} M`, `SimplicialCategory M`, the ordinary
functorial factorizations `ffd₁, ffd₂`, the simplicial model data `D`), `C = 𝓜_cf` and bifibrant
`X, Y`, the constant-`q`-simplex functor `θ^* : C_0 ⥤ C_q` induces a weak map
`H(C_0, W_0)(X, Y) ⟶ H(C_q, W_q)(X, Y)` (`homMap (opF (toZeroD q))`, `weak_const_hammock`).

Proof:
* `N Z_0 → N Z_q` commutes with the reductions `r` (`r_square`);
* at the end of the mixed-variance roof/bar zigzag of `StrongCotensorPrefixRefinement.RoofBar` the
  bar is identified, compatibly with the constant maps, with the bar of
  `MixedVarianceBarComparison.ResBar` (`barE`, an isomorphism, `barE_const`), whose constant map is
  weak (`weak_bar_const`, from `MixedVarianceBarComparison.ResBar.constMap_weak`);
* two-out-of-three along the zigzag makes `N Z_0 → N Z_q` weak (`weak_NZ_const`);
* both reductions `r_0, r_q` are weak
  (`UniverseGeneralHammockComparison.RoofAsmU.parameterized_roof_hammock_word_assembly_univ2`), and
  two-out-of-three in the reduction square concludes.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.ConstDegU

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd
  StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.RoofBar
  StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ResBar

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

instance : (TFc M).ContainsIdentities := ⟨fun X => (trivialFibrations M).id_mem X.obj⟩
instance : (TCc M).ContainsIdentities := ⟨fun X => (trivialCofibrations M).id_mem X.obj⟩

/-- The constant-`q`-simplex operator `[0] ← [q]` in `Δᵒᵖ`. -/
abbrev θc (q : ℕ) : (op (SimplexCategory.mk 0) : SimplexCategoryᵒᵖ) ⟶ op (SimplexCategory.mk q) :=
  (toZeroD q).op

/-! ### The reduction square -/

/-- **`r_q ∘ N(θ^*) = H(θ^*) ∘ r_0`** for the constant operator. -/
lemma r_square (q : ℕ) (X Y : McfS M) :
    (NZ (TFc M) (TCc M) X Y).map (θc q) ≫ r (hTF (M := M)) (hTC (M := M)) q =
      r (hTF (M := M)) (hTC (M := M)) 0 ≫
        StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.homMap (opF (toZeroD q)) (opF_rel (Wc M) (toZeroD q)) (toDeg 0 X) (toDeg 0 Y) := by
  ext n y
  exact rWord_roofMap (hTF (M := M)) (hTC (M := M)) (toZeroD q) y

/-! ### The bar end of the zigzag compared with the resolution bars -/

section Bar

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] (X Y : McfS M)

/-- `(ULiftHom S_X)ᵒᵖ × ULiftHom T_Y ⥤ ULiftHom (S_Xᵒᵖ × T_Y)`. -/
def E : (Sb (TFc M) X)ᵒᵖ × Tb (TCc M) Y ⥤ Ibig X Y where
  obj P := ULiftHom.objUp (op (ULiftHom.objDown P.1.unop), ULiftHom.objDown P.2)
  map {P P'} m := ULift.up (m.1.unop.down.op, m.2.down)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inverse. -/
def E' : Ibig X Y ⥤ (Sb (TFc M) X)ᵒᵖ × Tb (TCc M) Y where
  obj P := (op (ULiftHom.objUp (ULiftHom.objDown P).1.unop), ULiftHom.objUp (ULiftHom.objDown P).2)
  map {P P'} m := (Quiver.Hom.op (ULift.up m.down.1.unop), ULift.up m.down.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coefficients agree along `E`. -/
def αE (k : ℕ) : StrictSequentialSpectrumModel.RoofConv.Bar.discrete (Kl (TFc M) (TCc M) X Y k) ⟶ E X Y ⋙ Kbig X Y k where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

def αE' (k : ℕ) : Kbig X Y k ⟶ E' X Y ⋙ StrictSequentialSpectrumModel.RoofConv.Bar.discrete (Kl (TFc M) (TCc M) X Y k) where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

/-- **The bar of `StrongCotensorPrefixRefinement` compared with the bar of `MixedVarianceBarComparison`.** -/
def barE (k : ℕ) : n₁₁.obj ((Xfam (TFc M) (TCc M) X Y).obj (op (SimplexCategory.mk k))) ⟶
    Bisimplicial.diag.obj (StrictSequentialSpectrumModel.RoofConv.Bar.bar (Kbig X Y k)) :=
  Bisimplicial.diag.map (barMapV (E X Y) (αE X Y k))

instance (k : ℕ) : IsIso (barE X Y k) := by
  refine ⟨⟨Bisimplicial.diag.map (barMapV (E' X Y) (αE' X Y k)), ?_, ?_⟩⟩
  · ext n x
    rfl
  · ext n x
    rfl

/-- **The identification commutes with the constant maps.** -/
lemma barE_const (q : ℕ) :
    (Xfam (TFc M) (TCc M) X Y ⋙ n₁₁).map (θc q) ≫ barE X Y q = barE X Y 0 ≫ constMap X Y q := by
  ext n x
  rfl

variable (ffd₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (ffd₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))
  (D : SimplicialModelData M)

include ffd₁ ffd₂ D in
/-- **The constant map at the bar end of the zigzag is weak.** -/
theorem weak_bar_const (q : ℕ) :
    SSetW.IsWeakEquivalence ((Xfam (TFc M) (TCc M) X Y ⋙ n₁₁).map (θc q)) := by
  have e : (Xfam (TFc M) (TCc M) X Y ⋙ n₁₁).map (θc q) =
      barE X Y 0 ≫ constMap X Y q ≫ inv (barE X Y q) := by
    rw [← Category.assoc, ← barE_const, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp ((constMap_weak ffd₁ ffd₂ X Y D q).comp
    (SSetW.isWeakEquivalence_of_isIso _))

include ffd₁ ffd₂ D in
/-- **`N Z_0 → N Z_q` is weak**: two-out-of-three along the natural mixed-variance zigzag. -/
theorem weak_NZ_const (q : ℕ) :
    SSetW.IsWeakEquivalence ((NZ (TFc M) (TCc M) X Y).map (θc q)) := by
  obtain ⟨-, hz, -, -, -, -⟩ := mixed_variance_roof_bar_comparison (TFc M) (TCc M) X Y
  let Xf := Xfam (TFc M) (TCc M) X Y
  have t : ∀ {F G : MData.{max u v} ⥤ SSet.{max u v}} (z : F ⟶ G),
      (∀ k, SSetW.IsWeakEquivalence (z.app (Xf.obj k))) →
      (SSetW.IsWeakEquivalence ((Xf ⋙ F).map (θc q)) ↔
        SSetW.IsWeakEquivalence ((Xf ⋙ G).map (θc q))) := fun z hk =>
    StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.ConstDeg.transfer (Functor.whiskerLeft Xf z) (θc q) (hk _) (hk _)
  have h11 := weak_bar_const X Y ffd₁ ffd₂ D q
  have h10 := (t z₁₀ fun k => (hz k).2.2.2.2.2.2.2.2.2).2 h11
  have h9 := (t z₉ fun k => (hz k).2.2.2.2.2.2.2.2.1).1 h10
  have h8 := (t z₈ fun k => (hz k).2.2.2.2.2.2.2.1).2 h9
  have h7 := (t z₇ fun k => (hz k).2.2.2.2.2.2.1).1 h8
  have h6 := (t z₆ fun k => (hz k).2.2.2.2.2.1).2 h7
  have h5 := (t z₅ fun k => (hz k).2.2.2.2.1).1 h6
  have h4 := (t z₄ fun k => (hz k).2.2.2.1).1 h5
  have h3 := (t z₃ fun k => (hz k).2.2.1).2 h4
  have h2 := (t z₂ fun k => (hz k).2.1).1 h3
  have h1 := (t z₁ fun k => (hz k).1).2 h2
  exact (StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.ConstDeg.transfer (NZiso (TFc M) (TCc M) X Y).hom (θc q) (SSetW.isWeakEquivalence_of_isIso _)
    (SSetW.isWeakEquivalence_of_isIso _)).2 h1

include ffd₁ ffd₂ D in
/-- **The constant-`q`-simplex hammock map is weak.** -/
theorem weak_const_hammock (q : ℕ) :
    SSetW.IsWeakEquivalence
      (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.homMap (opF (toZeroD q)) (opF_rel (Wc M) (toZeroD q)) (toDeg 0 X) (toDeg 0 Y)) := by
  obtain ⟨hr, -⟩ := StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.RoofAsmU.parameterized_roof_hammock_word_assembly_univ2 D
  refine SSetW.IsWeakEquivalence.of_comp_right (hr 0 X Y).1 ?_
  rw [← r_square]
  exact (weak_NZ_const X Y ffd₁ ffd₂ D q).comp (hr q X Y).1

end Bar

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.ConstDegU
