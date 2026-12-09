module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.TwistedChains
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the twisted chains

A map of Kan fibrations `φ : X ⟶ X'` over a base map `g : Y ⟶ Y'` (`φ ≫ p' = p ≫ g`) induces the
chain map `twistedChainsMap : C_*(Y; H_b(p)) ⟶ C_*(Y'; H_b(p'))`,
`σ ⊗ h ↦ [g σ] ⊗ φ_* h` (zero when `g σ` is degenerate), because the transports commute with the
fibre maps (`simplexTransport_naturality`).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen

variable (R : Type u) [CommRing R] (b : ℕ)

section General

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]

/-- `[τ] ⊗ h` is the `𝟙`-face of `τ`. -/
lemma gen_eq_pullAt_id {m : ℕ} (τ : Y _⦋m⦌) (k : Coef R b p τ) :
    gen R b p τ k = pullAt R b p τ (v0 m) (vertex0 τ) rfl (𝟙 _) k := by
  rw [pullAt_apply, gen_transport_congr R b p τ (v0 m) _ _ rfl _ τ (by simp) _
    ((vertex0_map τ (𝟙 _)).trans (by simp)) k,
    simplexTransport_congr R b p τ _ _ _ _ _ _ rfl (show (SSet.stdSimplex.map (𝟙 ⦋m⦌)).app _
      (v0 m) = v0 m from rfl) rfl rfl, simplexTransport_refl, fibreCongr_rfl]
  rfl

end General

variable {X Y X' Y' : SSet.{u}} (p : X ⟶ Y) [Fibration p] (p' : X' ⟶ Y') [Fibration p']
  (φ : X ⟶ X') (g : Y ⟶ Y') (w : φ ≫ p' = p ≫ g)

omit [Fibration p] [Fibration p'] in
lemma vertex0_naturality {a : ℕ} (σ : Y _⦋a⦌) : g.app _ (vertex0 σ) = vertex0 (g.app _ σ) :=
  (congrArg (fun f => f.app _ (v0 a)) (charMap_naturality g σ)).symm

/-- The coefficient map `φ_* : H_b(p⁻¹(σ(0))) ⟶ H_b(p'⁻¹((g σ)(0)))`. -/
noncomputable abbrev coefMap {a : ℕ} (σ : Y _⦋a⦌) : Coef R b p σ ⟶ Coef R b p' (g.app _ σ) :=
  nH R b (fibreMapOverBase p p' φ g w (vertex0 σ) (vertex0 (g.app _ σ)) (vertex0_naturality g σ))

open Classical in
/-- The map of twisted chains in degree `a`: `σ ⊗ h ↦ [g σ] ⊗ φ_* h`. -/
noncomputable def twistedMapX (a : ℕ) : TwC R b p a →ₗ[R] TwC R b p' a :=
  DirectSum.toModule R (Y.nonDegenerate a) _ fun σ =>
    gen R b p' (g.app _ σ.1) ∘ₗ (coefMap R b p p' φ g w σ.1).hom

omit [Fibration p] [Fibration p'] in
/-- `φ_*([τ] ⊗ k) = [g τ] ⊗ φ_* k` for every simplex `τ`, degenerate or not. -/
lemma twistedMapX_gen {a : ℕ} (τ : Y _⦋a⦌) (k : Coef R b p τ) :
    twistedMapX R b p p' φ g w a (gen R b p τ k) =
      gen R b p' (g.app _ τ) ((coefMap R b p p' φ g w τ).hom k) := by
  by_cases hτ : τ ∈ Y.nonDegenerate a
  · rw [gen_of_mem R b p τ hτ, twistedMapX, DirectSum.toModule_lof]
    rfl
  · rw [gen_of_notMem R b p τ hτ, LinearMap.zero_apply, map_zero, gen_of_notMem R b p',
      LinearMap.zero_apply]
    rw [← mem_degenerate_iff_notMem_nonDegenerate] at hτ ⊢
    exact degenerate_app_apply hτ g

/-- **The twisted chain maps commute with the differentials.** -/
theorem twistedD_twistedMapX (n : ℕ) :
    twistedD R b p' n ∘ₗ twistedMapX R b p p' φ g w (n + 1) =
      twistedMapX R b p p' φ g w n ∘ₗ twistedD R b p n := by
  classical
  refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun h => ?_
  simp only [LinearMap.comp_apply]
  have e1 : twistedMapX R b p p' φ g w (n + 1)
      (DirectSum.lof R (Y.nonDegenerate (n + 1)) (fun σ => Coef R b p σ.1) σ h) =
      gen R b p' (g.app _ σ.1) ((coefMap R b p p' φ g w σ.1).hom h) := by
    rw [twistedMapX, DirectSum.toModule_lof]; rfl
  rw [e1, twistedD_lof, gen_eq_pullAt_id, twistedD_pullAt, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, pullAt_congr R b p' _ _ _ rfl (Category.comp_id (SimplexCategory.δ i)),
    pullAt_apply, pullAt_apply, twistedMapX_gen]
  congr 1
  have hn := simplexTransport_naturality R b p p' φ g w σ.1 (v0 (n + 1))
    ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (v0 n)) (vertex0 σ.1)
    (vertex0 (Y.map (SimplexCategory.δ i).op σ.1)) (vertex0 (g.app _ σ.1))
    (vertex0 (g.app _ (Y.map (SimplexCategory.δ i).op σ.1))) rfl (vertex0_map σ.1 _) rfl
    ((vertex0_map (g.app _ σ.1) (SimplexCategory.δ i)).trans
      (congrArg vertex0 (NatTrans.naturality_apply g _ σ.1).symm)) (vertex0_naturality g σ.1) (vertex0_naturality g _)
  have hn' := congrArg (fun f => f.hom h) hn
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn'
  rw [← hn']
  refine (gen_transport_congr R b p' _ _ _ _ rfl _ _ ?_ _ _ _).symm
  exact NatTrans.naturality_apply g _ σ.1

/-- **The chain map of twisted chains induced by a map of Kan fibrations over a base map.** -/
noncomputable def twistedChainsMap : twistedChains R b p ⟶ twistedChains R b p' :=
  ChainComplex.ofHom (fun a => ModuleCat.ofHom (twistedMapX R b p p' φ g w a)) fun n => by
    rw [twistedChains_d, twistedChains_d]
    exact ModuleCat.hom_ext (twistedD_twistedMapX R b p p' φ g w n)

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
