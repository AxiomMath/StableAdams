module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.Naturality
public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.TwistedChains
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivial monodromy gives a constant local system

* `constTwistedIso`: for a Kan fibration `q : X ⟶ Y` and identifications
  `θ σ : H_b(q⁻¹(σ(0))) ≅ M` compatible with all face coefficients, the normalized twisted chains
  are isomorphic to the normalized chains of `Y` with constant coefficients `M`;
* `serreConstantTwistedIso`: for a Serre-type `p : X ⟶ B` (`Sing p` Kan) over a path-connected
  base on which `π₁(B, b₀)` acts trivially by monodromy on `H_b(p⁻¹ b₀; R)`, the local system
  `ℋ_b` is constant: `C_*(B; ℋ_b) ≅ N_*(Sing B; H_b(p⁻¹ b₀; R))`, hence
  `E²_{a,b} ≅ H_a(N_*(Sing B; H_b(p⁻¹ b₀; R)))` (`serreSecondPageConstant`).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSingularTransport TauCeti
  TauCeti.LocalCoefficientSystem

variable (R : Type u) [CommRing R] (b : ℕ)

/-! ### Trivialized twisted chains -/

section Trivialized

variable {X Y : SSet.{u}} (q : X ⟶ Y) [Fibration q] (M : ModuleCat.{u} R)
  (θ : ∀ {a : ℕ} (σ : Y _⦋a⦌), Coef R b q σ ≅ M)
  (hθ : ∀ (n : ℕ) (σ : Y _⦋n + 1⦌) (i : Fin (n + 2)),
    (faceCoef R b q σ i).hom ≫ (θ (Y.δ i σ)).hom = (θ σ).hom)

open Classical in
/-- `σ ⊗ h ↦ [σ] ⊗ θ_σ h`. -/
def constMapX (a : ℕ) : TwC R b q a →ₗ[R] (Y.normalizedChainComplex M).X a :=
  DirectSum.toModule R (Y.nonDegenerate a) _ fun σ =>
    ((θ σ.1).hom ≫ Y.ιNormalizedChainComplex (R := M) σ.1).hom

open Classical in
omit [Fibration q] in
lemma constMapX_lof {a : ℕ} (σ : Y.nonDegenerate a) (h : Coef R b q σ.1) :
    constMapX R b q M θ a (DirectSum.lof R (Y.nonDegenerate a) (fun σ => Coef R b q σ.1) σ h) =
      (Y.ιNormalizedChainComplex (R := M) σ.1).hom ((θ σ.1).hom h) := by
  rw [constMapX, DirectSum.toModule_lof]
  rfl

omit [Fibration q] in
lemma constMapX_gen {a : ℕ} (τ : Y _⦋a⦌) (k : Coef R b q τ) :
    constMapX R b q M θ a (gen R b q τ k) =
      (Y.ιNormalizedChainComplex (R := M) τ).hom ((θ τ).hom k) := by
  by_cases hτ : τ ∈ Y.nonDegenerate a
  · rw [gen_of_mem R b q τ hτ, constMapX_lof]
  · rw [gen_of_notMem R b q τ hτ, LinearMap.zero_apply, map_zero,
      Y.ιNormalizedChainComplex_eq_zero (R := M) τ
        ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 hτ)]
    rfl

include hθ in
lemma constMapX_comm (n : ℕ) :
    constMapX R b q M θ n ∘ₗ twistedD R b q n =
      ((Y.normalizedChainComplex M).d (n + 1) n).hom ∘ₗ constMapX R b q M θ (n + 1) := by
  classical
  refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun h => ?_
  simp only [LinearMap.comp_apply]
  rw [twistedD_lof_eq, map_sum, constMapX_lof, ← ModuleCat.comp_apply,
    SSet.ιNormalizedChainComplex_d]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (θ (Y.δ i σ.1)).hom ((faceCoef R b q σ.1 i).hom h) = (θ σ.1).hom h := by
    rw [← CategoryTheory.comp_apply, hθ]
  rw [constMapX_gen, e]

include hθ in
/-- The chain map `C_*(Y; ℋ_b) ⟶ N_*(Y; M)` of a trivialization. -/
def constChainMap : twistedChains R b q ⟶ Y.normalizedChainComplex M where
  f a := ModuleCat.ofHom (constMapX R b q M θ a)
  comm' := by
    rintro i j (rfl : j + 1 = i)
    rw [twistedChains_d]
    show ModuleCat.ofHom (constMapX R b q M θ (j + 1)) ≫ _ =
      ModuleCat.ofHom (twistedD R b q j) ≫ ModuleCat.ofHom (constMapX R b q M θ j)
    refine ModuleCat.hom_ext ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom]
    exact (constMapX_comm R b q M θ hθ j).symm

open Classical in
/-- The inverse in degree `a`, out of the coproduct `N_a(Y; M) = ∐_{σ nondegenerate} M`. -/
def constInvX (a : ℕ) : (Y.normalizedChainComplex M).X a ⟶ ModuleCat.of R (TwC R b q a) :=
  Cofan.IsColimit.desc (Y.isColimitCofanNormalizedChainComplex M a) fun σ =>
    (θ σ.1).inv ≫ ModuleCat.ofHom (DirectSum.lof R (Y.nonDegenerate a) (fun σ => Coef R b q σ.1) σ)

open Classical in
omit [Fibration q] in
lemma ι_constInvX {a : ℕ} (σ : Y.nonDegenerate a) :
    Y.ιNormalizedChainComplex (R := M) σ.1 ≫ constInvX R b q M θ a =
      (θ σ.1).inv ≫ ModuleCat.ofHom
        (DirectSum.lof R (Y.nonDegenerate a) (fun σ => Coef R b q σ.1) σ) :=
  Cofan.IsColimit.fac (Y.isColimitCofanNormalizedChainComplex M a) _ σ

include hθ in
lemma isIso_constChainMap : IsIso (constChainMap R b q M θ hθ) := by
  classical
  have : ∀ a, IsIso ((constChainMap R b q M θ hθ).f a) := fun a => by
    refine ⟨constInvX R b q M θ a, ?_, ?_⟩
    · ext1
      refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun h => ?_
      change (constInvX R b q M θ a).hom (constMapX R b q M θ a (DirectSum.lof R _ _ σ h)) =
        DirectSum.lof R _ _ σ h
      rw [constMapX_lof, ← ModuleCat.comp_apply, ι_constInvX]
      change (DirectSum.lof R (Y.nonDegenerate a) (fun σ => Coef R b q σ.1) σ)
        ((θ σ.1).inv.hom ((θ σ.1).hom.hom h)) = _
      rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
      rfl
    · refine Cofan.IsColimit.hom_ext (Y.isColimitCofanNormalizedChainComplex M a) _ _ fun σ => ?_
      change Y.ιNormalizedChainComplex (R := M) σ.1 ≫ constInvX R b q M θ a ≫
          ModuleCat.ofHom (constMapX R b q M θ a) = Y.ιNormalizedChainComplex (R := M) σ.1 ≫ 𝟙 _
      rw [reassoc_of% (ι_constInvX R b q M θ σ), Category.comp_id]
      ext h
      change (constMapX R b q M θ a) (DirectSum.lof R _ _ σ ((θ σ.1).inv.hom h)) = _
      rw [constMapX_lof]
      change (Y.ιNormalizedChainComplex (R := M) σ.1).hom ((θ σ.1).hom.hom ((θ σ.1).inv.hom h)) = _
      rw [← ModuleCat.comp_apply (θ σ.1).inv, Iso.inv_hom_id]
      rfl
  exact HomologicalComplex.Hom.isIso_of_components _

include hθ in
/-- **A trivialized local system is constant**: `C_*(Y; ℋ_b) ≅ N_*(Y; M)`. -/
def constTwistedIso : twistedChains R b q ≅ Y.normalizedChainComplex M :=
  haveI := isIso_constChainMap R b q M θ hθ
  asIso (constChainMap R b q M θ hθ)

end Trivialized

/-! ### Trivial monodromy -/

section Monodromy

variable {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B]
  (b₀ : B)

/-- The identification of the monodromy system at `x` with the fibre over `b₀`, along a chosen
path. -/
def pathTriv (x : FundamentalGroupoid B) :
    (monodromySystem R b p).obj x ≅ (monodromySystem R b p).obj (FundamentalGroupoid.mk b₀) :=
  ((monodromySystem R b p).mapIso
    (asIso (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b₀ x.as) :
      FundamentalGroupoid.mk b₀ ⟶ x))).symm

/-- With trivial loop action at `b₀`, the path identifications are compatible with all
transports. -/
lemma map_pathTriv
    (htriv : ∀ ℓ : FundamentalGroupoid.mk b₀ ⟶ FundamentalGroupoid.mk b₀,
      (monodromySystem R b p).map ℓ = 𝟙 _)
    {x x' : FundamentalGroupoid B} (f : x ⟶ x') :
    (monodromySystem R b p).map f ≫ (pathTriv R b p b₀ x').hom = (pathTriv R b p b₀ x).hom := by
  let g : FundamentalGroupoid.mk b₀ ⟶ x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b₀ x.as)
  let g' : FundamentalGroupoid.mk b₀ ⟶ x' :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b₀ x'.as)
  change (monodromySystem R b p).map f ≫ (monodromySystem R b p).map (inv g') =
    (monodromySystem R b p).map (inv g)
  have hl := htriv (g ≫ f ≫ inv g')
  rw [Functor.map_comp, Functor.map_comp] at hl
  rw [← cancel_epi ((monodromySystem R b p).map g), hl, ← CategoryTheory.Functor.map_comp,
    IsIso.hom_inv_id, CategoryTheory.Functor.map_id]

/-- The trivialization of the simplicial coefficients `H_b((Sing p)⁻¹(σ(0)))`. -/
def serreTriv {a : ℕ} (σ : (TopCat.toSSet.obj B) _⦋a⦌) :
    Coef R b (TopCat.toSSet.map p) σ ≅ NH R b (TopCat.toSSet.obj (fiberTop p b₀)) :=
  (coefIso R b p σ).symm ≪≫ pathTriv R b p b₀ (initialVertex σ)

lemma iso_compat_aux {A A' C C' T : ModuleCat.{u} R} (cσ : A ≅ C) (cδ : A' ≅ C') (v : A ⟶ A')
    (F : C ⟶ C') (P : A ≅ T) (P' : A' ≅ T) (hkey : v ≫ cδ.hom = cσ.hom ≫ F)
    (hP : v ≫ P'.hom = P.hom) : F ≫ (cδ.symm ≪≫ P').hom = (cσ.symm ≪≫ P).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← cancel_epi cσ.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← hkey, Category.assoc,
    Iso.hom_inv_id_assoc, hP]

lemma serreTriv_compat
    (htriv : ∀ ℓ : FundamentalGroupoid.mk b₀ ⟶ FundamentalGroupoid.mk b₀,
      (monodromySystem R b p).map ℓ = 𝟙 _)
    (n : ℕ) (σ : (TopCat.toSSet.obj B) _⦋n + 1⦌) (i : Fin (n + 2)) :
    (faceCoef R b (TopCat.toSSet.map p) σ i).hom ≫
        (serreTriv R b p b₀ ((TopCat.toSSet.obj B).δ i σ)).hom =
      (serreTriv R b p b₀ σ).hom :=
  iso_compat_aux R _ _ _ _ _ _ (map_vertexTransport_coefIso R b p σ i)
    (map_pathTriv R b p b₀ htriv _)

/-- **Trivial monodromy gives a constant local system**: if `π₁(B, b₀)` acts trivially on
`H_b(p⁻¹ b₀; R)` by monodromy (`B` path connected), then
`C_*(B; ℋ_b) ≅ N_*(Sing B; H_b(p⁻¹ b₀; R))`. -/
def serreConstantTwistedIso
    (htriv : ∀ γ : Path b₀ b₀, (monodromy R b p γ).hom = 𝟙 _) :
    twistedChains R b (TopCat.toSSet.map p) ≅
      (TopCat.toSSet.obj B).normalizedChainComplex (NH R b (TopCat.toSSet.obj (fiberTop p b₀))) :=
  constTwistedIso R b (TopCat.toSSet.map p) _ (fun σ => serreTriv R b p b₀ σ)
    (serreTriv_compat R b p b₀ (fun ℓ => by
      induction ℓ using Quotient.ind
      exact htriv _))

/-- **`E²` with trivial monodromy**: `E²_{a,b} ≅ H_a(B; H_b(p⁻¹ b₀; R))`, homology of `B` with
constant coefficients. -/
def serreSecondPageConstant (a : ℕ) (htriv : ∀ γ : Path b₀ b₀, (monodromy R b p γ).hom = 𝟙 _) :
    serrePage R p 1 a b ≃ₗ[R]
      ((TopCat.toSSet.obj B).normalizedChainComplex
        (NH R b (TopCat.toSSet.obj (fiberTop p b₀)))).homology a :=
  (serreSecondPage R p a b).trans ((hcEquivHomology _ a).trans
    (HomologicalComplex.homologyMapIso (serreConstantTwistedIso R b p b₀ htriv) a).toLinearEquiv)

end Monodromy

end StableAdams.ArithmeticFractureSquare.SerreSS
