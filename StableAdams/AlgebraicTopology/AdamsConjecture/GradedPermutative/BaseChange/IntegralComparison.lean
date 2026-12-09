module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.ActionNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.DGLModelBaseChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelBaseChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.BaseChange.Composition
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.Composition
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.Cartesian
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral base-change identification of the actual rigid diagonal nerves

Let `πZ : Spec ℂ ⟶ Spec ℤ` be the canonical map. For a map `β : P' ⟶ P` of graded permutative
categories over `πZ` whose factor squares are pullbacks, every degree of the rigid diagonal nerve
`Δ∘N𝒜'_J^S` over `Spec ℂ` is identified with the base change `(Δ∘N𝒜_J^S)_s ⨯ Spec ℂ` of the integral
nerve, by `prod.lift (diagBC β J S s).left (structure map)` (`intBCIso`, an isomorphism because the
square of `diagBC` is a pullback square and `Spec ℤ` is terminal). These identifications

* are natural in the simplicial degree (an isomorphism of simplicial schemes);
* intertwine the Galois symmetry `gDhom βρ` of a Galois structure `βρ` over `Spec ρ` lying over
  the identity of the integral form with the Galois action `galAct ρ = 1 ⨯ Spec ρ` on the base
  change (`intBCIso_gDhom`, componentwise `intBCIso_gal_app`).

The comparison of a single scheme with its base change is `intCmp`, with `intCmp_isIso`,
`intCmp_natural` and `intCmp_gal`.

Applied to the actual systems `(D, GL)`, `(E, N)`, `(S, N)` with `β = bcDGL πZ`, `bcEN πZ`,
`bcSN πZ`: `intIso_DGL`, `intIso_EN`, `intIso_SN`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

open GradedPermCat

/-- `Spec ℤ`. -/
noncomputable abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The canonical map `Spec ℂ ⟶ Spec ℤ`. -/
noncomputable abbrev πZ : specC ⟶ specZ := toSpecZ specC

lemma galSpec_πZ (ρ : Gal ℂ) : πZ = galSpec ρ ≫ πZ := specZIsTerminal.hom_ext _ _

/-! ### Comparison with the product with `Spec ℂ` -/

section cmp

/-- The comparison `Y' ⟶ Y ⨯ Spec ℂ` of a scheme over `Spec ℂ` with a map over `πZ` to a scheme
over `Spec ℤ`. -/
noncomputable abbrev intCmp {Y' : Over specC} {Y : Over specZ} (d : (Over.map πZ).obj Y' ⟶ Y) :
    Y'.left ⟶ (baseChangeFunctor ℂ).obj Y.left :=
  prod.lift d.left Y'.hom

/-- A pullback square over `πZ` identifies the source
with the base change (`Spec ℤ` is terminal). -/
theorem intCmp_isIso {Y' : Over specC} {Y : Over specZ} (d : (Over.map πZ).obj Y' ⟶ Y)
    (h : IsPullback d.left Y'.hom Y.hom πZ) : IsIso (intCmp d) := by
  have h' : IsPullback (prod.fst : Y.left ⨯ specC ⟶ _) prod.snd Y.hom πZ := by
    have := IsPullback.of_is_product' (prodIsProd Y.left specC) specZIsTerminal
    rwa [specZIsTerminal.hom_ext (specZIsTerminal.from _) Y.hom] at this
  have e : intCmp d = (h.isoIsPullback _ _ h').hom := by
    apply prod.hom_ext
    · rw [prod.lift_fst, IsPullback.isoIsPullback_hom_fst]
    · rw [prod.lift_snd, IsPullback.isoIsPullback_hom_snd]
  rw [e]
  infer_instance

/-- The comparisons intertwine maps compatible over `πZ` with base changes of integral maps. -/
theorem intCmp_natural {Y'₁ Y'₂ : Over specC} {Y₁ Y₂ : Over specZ} {d₁ : (Over.map πZ).obj Y'₁ ⟶ Y₁}
    {d₂ : (Over.map πZ).obj Y'₂ ⟶ Y₂} (f' : Y'₁ ⟶ Y'₂) (f : Y₁ ⟶ Y₂)
    (h : (Over.map πZ).map f' ≫ d₂ = d₁ ≫ f) :
    f'.left ≫ intCmp d₂ = intCmp d₁ ≫ (baseChangeFunctor ℂ).map f.left := by
  have hl := congrArg CommaMorphism.left h
  simp only [Over.comp_left, Over.map_map_left] at hl
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, prod.lift_map, hl]
  · simp only [Category.assoc, prod.lift_snd, prod.lift_map, Category.comp_id]
    exact Over.w f'

/-- The comparisons intertwine a map over `Spec ρ` that composes with `d` to `d` with `1 ⨯ Spec ρ`. -/
theorem intCmp_gal {Y' : Over specC} {Y : Over specZ} (d : (Over.map πZ).obj Y' ⟶ Y) (ρ : Gal ℂ)
    (g : (Over.map (galSpec ρ)).obj Y' ⟶ Y') (h : d.left = g.left ≫ d.left) :
    g.left ≫ intCmp d = intCmp d ≫ (galBC ρ).app Y.left := by
  rw [galBC_app]
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, ← h]
  · rw [Category.assoc, prod.lift_snd, Category.assoc, prod.map_snd, prod.lift_snd_assoc]
    exact Over.w g

end cmp

/-! ### The identification of the rigid diagonal nerves -/

section iso

variable {P' : GradedPermCat (Over specC)} {P : GradedPermCat (Over specZ)} (β : BCHom πZ P' P)
  (hX : ∀ i s, IsPullback (β.φX i s).left ((P'.X i).obj s).hom ((P.X i).obj s).hom πZ)
  (hG : ∀ i, IsPullback (β.φG i).left (P'.G i).hom (P.G i).hom πZ)
  {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The identification of the rigid diagonal
nerve over `Spec ℂ` with the base change of the integral rigid diagonal nerve**, as an isomorphism of
simplicial schemes. -/
noncomputable def intBCIso {P' : GradedPermCat (Over specC)} {P : GradedPermCat (Over specZ)}
    (β : BCHom πZ P' P)
    (hX : ∀ i s, IsPullback (β.φX i s).left ((P'.X i).obj s).hom ((P.X i).obj s).hom πZ)
    (hG : ∀ i, IsPullback (β.φG i).left (P'.G i).hom (P.G i).hom πZ) {n : ℕ} (J : Fin n → ℕ)
    (S : Finset (Fin n)) :
    rigN P' J S ⋙ Over.forget specC ≅ baseChange ℂ (rigN P J S ⋙ Over.forget specZ) :=
  NatIso.ofComponents
    (fun s => @asIso _ _ _ _ (intCmp (diagBC β J S s))
      (intCmp_isIso (diagBC β J S s) (diagBC_isPullback β hX hG J S s)))
    (fun α => intCmp_natural _ _ (diagBC_natural β J S α))

/-- The components of the identification. -/
lemma intBCIso_hom_app (s : SimplexCategoryᵒᵖ) :
    (intBCIso β hX hG J S).hom.app s = prod.lift (diagBC β J S s).left ((rigN P' J S).obj s).hom := rfl

variable {β}

/-- Componentwise, the
identification intertwines the base change of a Galois structure along `Spec ρ` with `1 ⨯ Spec ρ`. -/
theorem intBCIso_gal_app (ρ : Gal ℂ) (βρ : BCHom (galSpec ρ) P' P')
    (hXρ : ∀ i s, (β.φX i s).left = (βρ.φX i s).left ≫ (β.φX i s).left)
    (hGρ : ∀ i, (β.φG i).left = (βρ.φG i).left ≫ (β.φG i).left) (s : SimplexCategoryᵒᵖ) :
    (diagBC βρ J S s).left ≫ (intBCIso β hX hG J S).hom.app s =
      (intBCIso β hX hG J S).hom.app s ≫ prod.map (𝟙 _) (galSpec ρ) :=
  by
  have := intCmp_gal (diagBC β J S s) ρ (diagBC βρ J S s)
    (diagBC_left_trans βρ β β (galSpec_πZ ρ) hXρ hGρ J S s)
  rw [galBC_app] at this
  rw [intBCIso_hom_app]
  exact this

/-- The underlying natural transformation of the Galois symmetry of `Δ∘N𝒜_J^S`, typed on the
underlying simplicial scheme `rigN ⋙ forget`. -/
noncomputable def gDhom {ρ : Gal ℂ} (βρ : BCHom (galSpec ρ) P' P') :
    rigN P' J S ⋙ Over.forget specC ⟶ rigN P' J S ⋙ Over.forget specC where
  app s := (diagBC βρ J S s).left
  naturality _ _ α := by
    have h := congrArg Over.Hom.left (diagBC_natural βρ J S α)
    simp only [Over.comp_left, Over.map_map_left] at h
    exact h

/-- The identification intertwines the Galois symmetry (on the
underlying simplicial scheme) with the Galois action `galAct ρ = 1 ⨯ Spec ρ`. -/
theorem intBCIso_gDhom (ρ : Gal ℂ) (βρ : BCHom (galSpec ρ) P' P')
    (hXρ : ∀ i s, (β.φX i s).left = (βρ.φX i s).left ≫ (β.φX i s).left)
    (hGρ : ∀ i, (β.φG i).left = (βρ.φG i).left ≫ (β.φG i).left) :
    gDhom J S βρ ≫ (intBCIso β hX hG J S).hom =
      (intBCIso β hX hG J S).hom ≫ galAct (rigN P J S ⋙ Over.forget specZ) ρ :=
  NatTrans.ext (funext fun s => intBCIso_gal_app hX hG J S ρ βρ hXρ hGρ s)

end iso

/-! ### The actual systems -/

section actual

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The rigid
diagonal nerve of `(D, GL)` over `Spec ℂ` is the base change of the integral one. -/
noncomputable abbrev intIso_DGL :
    rigN fixedDGL J S ⋙ Over.forget specC ≅
      baseChange ℂ (rigN (sphereDGL specZ).toGradedPermCat J S ⋙ Over.forget specZ) :=
  intBCIso (P' := fixedDGL) (P := (sphereDGL specZ).toGradedPermCat) (bcDGL πZ) (bcDGL_isPullback_X πZ) (bcDGL_isPullback_G πZ) J S

/-- The rigid
diagonal nerve of `(E, N)` over `Spec ℂ` is the base change of the integral one. -/
noncomputable abbrev intIso_EN :
    rigN fixedEN J S ⋙ Over.forget specC ≅
      baseChange ℂ (rigN (sphereEN specZ).toGradedPermCat J S ⋙ Over.forget specZ) :=
  intBCIso (P' := fixedEN) (P := (sphereEN specZ).toGradedPermCat) (bcEN πZ) (bcEN_isPullback_X πZ) (bcEN_isPullback_G πZ) J S

/-- The rigid
diagonal nerve of `(S, N)` over `Spec ℂ` is the base change of the integral one. -/
noncomputable abbrev intIso_SN :
    rigN fixedSN J S ⋙ Over.forget specC ≅
      baseChange ℂ (rigN (sphereSN specZ).toGradedPermCat J S ⋙ Over.forget specZ) :=
  intBCIso (P' := fixedSN) (P := (sphereSN specZ).toGradedPermCat) (bcSN πZ) (bcSN_isPullback_X πZ) (bcSN_isPullback_G πZ) J S

lemma intIso_DGL_hom_app (s : SimplexCategoryᵒᵖ) :
    (intIso_DGL J S).hom.app s = prod.lift (diagBC (bcDGL πZ) J S s).left ((rigN fixedDGL J S).obj s).hom := rfl

lemma intIso_EN_hom_app (s : SimplexCategoryᵒᵖ) :
    (intIso_EN J S).hom.app s = prod.lift (diagBC (bcEN πZ) J S s).left ((rigN fixedEN J S).obj s).hom := rfl

lemma intIso_SN_hom_app (s : SimplexCategoryᵒᵖ) :
    (intIso_SN J S).hom.app s = prod.lift (diagBC (bcSN πZ) J S s).left ((rigN fixedSN J S).obj s).hom := rfl

end actual

end StableAdams.AlgebraicPermutativeCategories
