module

public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
public import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.TwoDimensionalLifting
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.SelfMapIso
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Minimal fibrations over a simplex are trivial

A minimal fibration `q : X ⟶ Δ[n]` is isomorphic over `Δ[n]` to the projection
`F × Δ[n] ⟶ Δ[n]`, where `F` is its fibre over the vertex `0`
(`MinimalFibration.trivial_over_stdSimplex`). Hence the pullback of a minimal fibration along any
simplex `σ : Δ[n] ⟶ B` is trivial, with fibre the fibre over the vertex `σ 0`
(`MinimalFibration.trivial_over_simplex`; Goerss–Jardine, *Simplicial Homotopy Theory*,
Cor. I.10.8).

The proof lifts the contraction of `Δ[n]` onto its vertex `0` to maps `X ⟶ F × Δ[n]` and
`F × Δ[n] ⟶ X` over `Δ[n]`, shows by filling two-dimensional horns that both composites are
fibrewise homotopic to the identity, and applies `MinimalFibration.isIso_of_homotopy`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite
open CartesianMonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

/-! ### The contraction of `Δ[m]` onto the vertex `0` -/

/-- The order-theoretic contraction onto `0`: constant `0` where `s = 0`, the identity where
`s = 1`. -/
def contractFirstHom {m d : ℕ} (x : Fin (d + 1) →o Fin (m + 1)) (s : Fin (d + 1) →o Fin 2) :
    Fin (d + 1) →o Fin (m + 1) :=
  ⟨fun k => if s k = 0 then 0 else x k, by
    intro a b hab
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso
      have := s.monotone hab
      rw [h2] at this
      exact h1 (le_antisymm this (Fin.zero_le _))
    · exact x.monotone hab⟩

/-- The homotopy `Δ[m] × Δ[1] ⟶ Δ[m]` from the constant map at `0` to the identity. -/
def contractFirst (m : ℕ) : Δ[m] ⊗ Δ[1] ⟶ (Δ[m] : SSet.{u}) where
  app _ := TypeCat.ofHom fun z =>
    stdSimplex.objMk (contractFirstHom (stdSimplex.asOrderHom z.1) (stdSimplex.asOrderHom z.2))
  naturality _ _ _ := rfl

@[reassoc]
lemma ι₀_contractFirst (m : ℕ) :
    ι₀ ≫ contractFirst.{u} m = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro k
  change (if (0 : Fin 2) = 0 then 0 else x k) = 0
  simp

@[reassoc (attr := simp)]
lemma ι₁_contractFirst (m : ℕ) : ι₁ ≫ contractFirst.{u} m = 𝟙 _ := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro k
  change (if (1 : Fin 2) = 0 then 0 else x k) = x k
  simp

/-! ### Auxiliary lifting statements -/

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- Lifting along `p` of a homotopy below, from a given end. -/
lemma exists_path_lift₁ [Fibration p] {L : SSet.{u}} (t : L ⟶ E) (G : L ⊗ Δ[1] ⟶ B)
    (hG : ι₁ ≫ G = t ≫ p) : ∃ T : L ⊗ Δ[1] ⟶ E, ι₁ ≫ T = t ∧ T ≫ p = G := by
  obtain ⟨T, h₁, -, hp⟩ := homotopy_extension₁ (A := (⊥ : L.Subcomplex)) p
    (fst _ _ ≫ Subcomplex.isInitialBot.to E) t
    (Subcomplex.isInitialBot.hom_ext _ _) G hG (by
      ext _ ⟨a, _⟩
      exact a.2.elim)
  exact ⟨T, h₁, hp⟩

lemma bot_tensor_hom_ext {X Y Z : SSet.{u}} (f g : ((⊥ : X.Subcomplex) : SSet.{u}) ⊗ Y ⟶ Z) :
    f = g := by
  ext _ ⟨a, _⟩
  exact a.2.elim

variable {p}

/-- The fibre of a minimal fibration over a vertex is a minimal Kan complex. -/
lemma MinimalFibration.minimal_fibre [hp : MinimalFibration p] (y : B _⦋0⦌) :
    MinimalFibration (stdSimplex.isTerminalObj₀.from (fibre p y : SSet.{u})) where
  fibration := by
    have := hp.fibration
    exact fibration_to_stdSimplex_zero _
  eq_of_fibHomotopy := fun {_ x y'} ⟨H⟩ => by
    rw [← cancel_mono (fibre p y).ι]
    exact hp.eq_of_fibHomotopy ⟨H.map (fibre p y).ι (SSet.const y)
      (by rw [fibre_ι_comp, comp_const])⟩

/-- The projection `F × Δ[n] ⟶ Δ[n]` is minimal for a minimal Kan complex `F`. -/
lemma MinimalFibration.minimal_snd {F : SSet.{u}}
    [MinimalFibration (stdSimplex.isTerminalObj₀.from F)] (n : ℕ) :
    MinimalFibration (snd F (Δ[n] : SSet.{u})) :=
  MinimalFibration.of_isPullback (p := stdSimplex.isTerminalObj₀.from F)
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct F Δ[n])
      stdSimplex.isTerminalObj₀)

/-! ### Trivialization over `Δ[n]` -/

/-- **A minimal fibration over `Δ[n]` is trivial**, with fibre the fibre over the vertex `0`. -/
theorem MinimalFibration.trivial_over_stdSimplex {n : ℕ} {X : SSet.{u}} (q : X ⟶ Δ[n])
    [hq : MinimalFibration q] :
    ∃ e : X ≅ (fibre q (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) ⊗ Δ[n],
      e.hom ≫ snd _ _ = q := by
  have := hq.fibration
  set v₀ : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  set F := fibre q v₀
  let c := contractFirst.{u} n
  -- the deformation of `X` into the fibre `F`
  obtain ⟨H, hH₁, hHq⟩ := exists_path_lift₁ q (𝟙 X) (q ▷ Δ[1] ≫ c)
    (by rw [ι₁_comp_assoc, ι₁_contractFirst, Category.comp_id, Category.id_comp])
  let g : X ⟶ (F : SSet.{u}) := liftFibre v₀ (ι₀ ≫ H)
    (by rw [Category.assoc, hHq, ι₀_comp_assoc, ι₀_contractFirst, comp_const])
  let φ : X ⟶ (F : SSet.{u}) ⊗ Δ[n] := lift g q
  -- the map `F × Δ[n] ⟶ X`
  obtain ⟨K, hK₀, hKq⟩ := exists_path_lift q (fst _ _ ≫ F.ι)
    (snd (F : SSet.{u}) Δ[n] ▷ Δ[1] ≫ c)
    (by rw [ι₀_comp_assoc, ι₀_contractFirst, comp_const, Category.assoc, fibre_ι_comp,
      comp_const])
  let ψ : (F : SSet.{u}) ⊗ Δ[n] ⟶ X := ι₁ ≫ K
  have hψq : ψ ≫ q = snd _ _ := by
    rw [Category.assoc, hKq, ι₁_comp_assoc, ι₁_contractFirst, Category.comp_id]
  have hφs : φ ≫ snd _ _ = q := lift_snd _ _
  have hφf : φ ≫ fst _ _ = g := lift_fst _ _
  -- `φ ≫ ψ` is fibrewise homotopic to the identity
  have iso₁ : IsIso (φ ≫ ψ) := by
    obtain ⟨Φ, h01, h02, -, hΦq⟩ := lift_horn₂₀ q (⊥ : X.Subcomplex) H (φ ▷ Δ[1] ≫ K)
      (by rw [ι₀_comp_assoc, hK₀, reassoc_of% hφf, liftFibre_ι])
      (fst _ _ ≫ Subcomplex.isInitialBot.to X) (bot_tensor_hom_ext _ _)
      (bot_tensor_hom_ext _ _) (X ◁ stdSimplex.σ (1 : Fin 2) ≫ q ▷ Δ[1] ≫ c)
      (by rw [← whiskerLeft_comp_assoc, δ₂_σ₁, whiskerLeft_id, Category.id_comp, hHq])
      (by rw [← whiskerLeft_comp_assoc, δ₁_σ₁, whiskerLeft_id, Category.id_comp,
        Category.assoc, hKq, ← comp_whiskerRight_assoc, hφs])
      (bot_tensor_hom_ext _ _)
    refine MinimalFibration.isIso_of_homotopy (p := q) _ (by rw [Category.assoc, hψq, hφs])
      (X ◁ stdSimplex.δ (0 : Fin 3) ≫ Φ) ?_ ?_ ?_
    · rw [ι₀_δ₀_assoc, ← ι₁_δ₂_assoc, h01, hH₁]
    · rw [ι₁_δ₀_assoc, ← ι₁_δ₁_assoc, h02, ι₁_comp_assoc]
    · rw [Category.assoc, hΦq, ← whiskerLeft_comp_assoc, δ₀_σ₁, whiskerLeft_const_comp,
        ← ι₁_eq_vtx, ι₁_comp_assoc, ι₁_contractFirst, Category.comp_id]
  -- `ψ ≫ φ` is fibrewise homotopic to the identity
  have iso₂ : IsIso (ψ ≫ φ) := by
    have : MinimalFibration (stdSimplex.isTerminalObj₀.from (F : SSet.{u})) :=
      MinimalFibration.minimal_fibre v₀
    have := MinimalFibration.minimal_snd (F := (F : SSet.{u})) n
    let Y := (F : SSet.{u}) ⊗ Δ[n]
    obtain ⟨Φ, h02, h12, -, hΦq⟩ := lift_horn₂₂ q (⊥ : Y.Subcomplex) K (ψ ▷ Δ[1] ≫ H)
      (by rw [ι₁_comp_assoc, hH₁, Category.comp_id])
      (fst _ _ ≫ Subcomplex.isInitialBot.to X) (bot_tensor_hom_ext _ _)
      (bot_tensor_hom_ext _ _) (Y ◁ stdSimplex.σ (0 : Fin 2) ≫ snd _ _ ▷ Δ[1] ≫ c)
      (by rw [← whiskerLeft_comp_assoc, δ₁_σ₀, whiskerLeft_id, Category.id_comp, hKq])
      (by rw [← whiskerLeft_comp_assoc, δ₀_σ₀, whiskerLeft_id, Category.id_comp,
        Category.assoc, hHq, ← comp_whiskerRight_assoc, hψq])
      (bot_tensor_hom_ext _ _)
    have hΦ₀ : (Y ◁ stdSimplex.δ (2 : Fin 3) ≫ Φ) ≫ q = SSet.const v₀ := by
      rw [Category.assoc, hΦq, ← whiskerLeft_comp_assoc, δ₂_σ₀, whiskerLeft_const_comp,
        ← ι₀_eq_vtx, ι₀_comp_assoc, ι₀_contractFirst, comp_const, comp_const]
    let e₀₁ : Y ⊗ Δ[1] ⟶ (F : SSet.{u}) := liftFibre v₀ _ hΦ₀
    have he₀ : ι₀ ≫ e₀₁ = fst _ _ := by
      rw [← cancel_mono F.ι, Category.assoc, liftFibre_ι, ι₀_δ₂_assoc, ← ι₀_δ₁_assoc, h02, hK₀]
    have he₁ : ι₁ ≫ e₀₁ = ψ ≫ g := by
      rw [← cancel_mono F.ι, Category.assoc, liftFibre_ι, ι₁_δ₂_assoc, ← ι₀_δ₀_assoc, h12,
        ι₀_comp_assoc]
      rfl
    refine MinimalFibration.isIso_of_homotopy (p := snd (F : SSet.{u}) Δ[n]) _
      (by rw [Category.assoc, hφs, hψq]) (lift e₀₁ (fst _ _ ≫ snd _ _)) ?_ ?_ (lift_snd _ _)
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, he₀, Category.id_comp]
      · rw [Category.assoc, lift_snd, ι₀_fst_assoc, Category.id_comp]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, he₁, Category.assoc ψ φ, hφf]
      · rw [Category.assoc, lift_snd, ι₁_fst_assoc, Category.assoc, hφs, hψq]
  -- hence `φ` is an isomorphism
  have : IsIso φ := by
    refine ⟨ψ ≫ inv (φ ≫ ψ), by rw [← Category.assoc, IsIso.hom_inv_id], ?_⟩
    have hl : inv (ψ ≫ φ) ≫ ψ ≫ φ = 𝟙 _ := IsIso.inv_hom_id _
    calc (ψ ≫ inv (φ ≫ ψ)) ≫ φ = (inv (ψ ≫ φ) ≫ ψ ≫ φ) ≫ (ψ ≫ inv (φ ≫ ψ)) ≫ φ := by
          rw [hl, Category.id_comp]
      _ = inv (ψ ≫ φ) ≫ ψ ≫ ((φ ≫ ψ) ≫ inv (φ ≫ ψ)) ≫ φ := by
          simp only [Category.assoc]
      _ = 𝟙 _ := by rw [IsIso.hom_inv_id, Category.id_comp, hl]
  exact ⟨asIso φ, hφs⟩

/-- The fibre of the base change `pullback p σ ⟶ Δ[n]` over a vertex `v` is the fibre of `p` over
`σ v`. -/
noncomputable def fibrePullbackIso {n : ℕ} (σ : Δ[n] ⟶ B) (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
    (fibre (pullback.snd p σ) v : SSet.{u}) ≅ (fibre p (σ.app _ v) : SSet.{u}) where
  hom := liftFibre _ ((fibre (pullback.snd p σ) v).ι ≫ pullback.fst p σ)
    (by rw [Category.assoc, pullback.condition, fibre_ι_comp_assoc, const_comp])
  inv := liftFibre v (pullback.lift (fibre p (σ.app _ v)).ι (SSet.const v)
    (by rw [fibre_ι_comp, const_comp])) (pullback.lift_snd _ _ _)
  hom_inv_id := by
    rw [← cancel_mono (fibre (pullback.snd p σ) v).ι, Category.assoc, liftFibre_ι,
      Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, liftFibre_ι]
    · rw [Category.assoc, pullback.lift_snd, comp_const, fibre_ι_comp]
  inv_hom_id := by
    rw [← cancel_mono (fibre p (σ.app _ v)).ι, Category.assoc, liftFibre_ι, liftFibre_ι_assoc,
      pullback.lift_fst, Category.id_comp]

/-- **(M3) Minimal fibrations are trivial over simplices** (Goerss–Jardine, Cor. I.10.8): the
pullback of a minimal fibration along `σ : Δ[n] ⟶ B` is isomorphic over `Δ[n]` to the product of
`Δ[n]` with the fibre over the vertex `σ 0`. -/
theorem MinimalFibration.trivial_over_simplex [MinimalFibration p] {n : ℕ} (σ : Δ[n] ⟶ B) :
    ∃ e : pullback p σ ≅ (fibre p (σ.app _ (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) ⊗ Δ[n],
      e.hom ≫ CartesianMonoidalCategory.snd _ _ = pullback.snd p σ := by
  have : MinimalFibration (pullback.snd p σ) :=
    MinimalFibration.of_isPullback (IsPullback.of_hasPullback p σ)
  obtain ⟨e, he⟩ := MinimalFibration.trivial_over_stdSimplex (pullback.snd p σ)
  exact ⟨e ≪≫ whiskerRightIso (fibrePullbackIso σ _) Δ[n], by
    rw [Iso.trans_hom, whiskerRightIso_hom, Category.assoc, whiskerRight_snd, he]⟩

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
