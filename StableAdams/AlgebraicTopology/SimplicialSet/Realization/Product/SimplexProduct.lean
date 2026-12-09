module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.ChainCoupling
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The prism comparison `|Δ[p] × Δ[q]| ≅ |Δ[p]| × |Δ[q]|`

The canonical coordinate map `c : |Δ[p] × Δ[q]| → |Δ[p]| × |Δ[q]|`, whose coordinates are the
realizations of the two projections, is a bijection. A point of `|Δ[p] × Δ[q]|` is the image of a
monotone chain `σ : [n] → [p] × [q]` with weights `t`; its image under `c` is the pair of marginals
of the chain-supported measure `σ_* t`. Chain-supported measures with given marginals exist and
are unique (`StableAdams.GammaSpaceHomotopyTheory.ChainCoupling`), and every point is represented by the canonical chain of
its measure. Since `|Δ[p] × Δ[q]|` is compact (a finite union of images of simplices) and the
target is Hausdorff, `c` is a homeomorphism.

This is the triangulation input for the CGWH product comparison `|K × M| ≅ k(|K| × |M|)`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace ProdSimplex

open RealizationPiZero ChainCoupling

variable {p q : ℕ}

/-- `Δ[p] × Δ[q]`. -/
abbrev Prism (p q : ℕ) : SSet.{u} := Δ[p] ⊗ Δ[q]

/-- The `n`-simplex of `Δ[p] × Δ[q]` given by a monotone chain `σ : [n] → [p] × [q]`. -/
def sx {n : ℕ} (σ : Fin (n + 1) →o P p q) : (Prism.{u} p q) _⦋n⦌ :=
  (SSet.stdSimplex.objMk (OrderHom.fst.comp σ), SSet.stdSimplex.objMk (OrderHom.snd.comp σ))

/-- The monotone chain of an `n`-simplex of `Δ[p] × Δ[q]`. -/
def chainOf {n : ℕ} (x : (Prism.{u} p q) _⦋n⦌) : Fin (n + 1) →o P p q where
  toFun i := (x.1 i, x.2 i)
  monotone' _ _ h := ⟨SSet.stdSimplex.monotone_apply x.1 h, SSet.stdSimplex.monotone_apply x.2 h⟩

lemma sx_chainOf {n : ℕ} (x : (Prism.{u} p q) _⦋n⦌) : sx (chainOf x) = x := by
  obtain ⟨a, b⟩ := x
  refine Prod.ext ?_ ?_
  · ext i; rfl
  · ext i; rfl

lemma map_sx {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : Fin (n + 1) →o P p q) :
    (Prism.{u} p q).map θ.op (sx σ) = sx (σ.comp θ.toOrderHom) := rfl

/-- The coordinate map `c : |Δ[p] × Δ[q]| → |Δ[p]| × |Δ[q]|`. -/
noncomputable def coord (K M : SSet.{u}) : |K ⊗ M| → |K| × |M| := fun z =>
  (SSet.toTop.map (CartesianMonoidalCategory.fst K M) z,
    SSet.toTop.map (CartesianMonoidalCategory.snd K M) z)

lemma continuous_coord (K M : SSet.{u}) : Continuous (coord K M) :=
  (SSet.toTop.map _).hom.continuous.prodMk (SSet.toTop.map _).hom.continuous

lemma coord_simplex (K M : SSet.{u}) {n : ℕ} (x : (K ⊗ M) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    coord K M (simplex x t) = (simplex x.1 t, simplex x.2 t) := by
  unfold coord
  rw [simplex_naturality, simplex_naturality]
  rfl

lemma coord_simplex_sx {n : ℕ} (σ : Fin (n + 1) →o P p q) (t : stdSimplex ℝ (Fin (n + 1))) :
    coord (Δ[p]) (Δ[q]) (simplex (sx.{u} σ) t) =
      (stdSimplexHomeo p (stdSimplex.map Prod.fst (stdSimplex.map σ t)),
        stdSimplexHomeo q (stdSimplex.map Prod.snd (stdSimplex.map σ t))) := by
  rw [coord_simplex, simplex_stdSimplex, simplex_stdSimplex, stdSimplex.map_comp_apply,
    stdSimplex.map_comp_apply]
  rfl

/-- The canonical simplex attached to a chain-supported measure. -/
noncomputable def canonSx (μ : stdSimplex ℝ (P p q)) (hμ : IsChainSupported μ) :
    (Prism.{u} p q) _⦋canonDim μ⦌ :=
  sx ⟨canonEnum μ, canonEnum_monotone hμ⟩

lemma simplex_canon_congr {μ ν : stdSimplex ℝ (P p q)} (h : μ = ν) (hμ : IsChainSupported μ)
    (hν : IsChainSupported ν) :
    simplex (canonSx.{u} μ hμ) (canonWeights μ) = simplex (canonSx.{u} ν hν) (canonWeights ν) := by
  subst h; rfl

/-- Every point given by a chain is the canonical point of its measure. -/
lemma simplex_sx_eq_canon {n : ℕ} (σ : Fin (n + 1) →o P p q) (t : stdSimplex ℝ (Fin (n + 1))) :
    simplex (sx.{u} σ) t = simplex (canonSx (stdSimplex.map σ t) (isChainSupported_map σ t))
      (canonWeights (stdSimplex.map σ t)) := by
  obtain ⟨m, δ, w', ρ, hw, hσ, hρ⟩ := reduction σ t
  have hμ : IsChainSupported (stdSimplex.map σ t) := isChainSupported_map σ t
  let δ' : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk δ
  let ρ' : ⦋m⦌ ⟶ ⦋canonDim (stdSimplex.map σ t)⦌ := SimplexCategory.Hom.mk ρ
  have e1 : simplex (sx.{u} σ) t = simplex (sx.{u} (σ.comp δ)) w' := by
    rw [← hw]
    exact (simplex_map δ' (sx σ) w').symm
  have e2 : sx.{u} (σ.comp δ) = (Prism.{u} p q).map ρ'.op
      (canonSx (stdSimplex.map σ t) hμ) := by
    rw [canonSx, map_sx]
    congr 1
    exact OrderHom.ext _ _ (funext hσ)
  rw [e1, e2, simplex_map, ← hρ]
  rfl

lemma coord_injective : Function.Injective (coord.{u} (Δ[p]) (Δ[q])) := by
  intro z₁ z₂ h
  obtain ⟨n₁, x₁, t₁, rfl⟩ := exists_simplex z₁
  obtain ⟨n₂, x₂, t₂, rfl⟩ := exists_simplex z₂
  rw [← sx_chainOf x₁, ← sx_chainOf x₂] at h ⊢
  rw [coord_simplex_sx, coord_simplex_sx] at h
  have h₁ := (stdSimplexHomeo p).injective (congrArg Prod.fst h)
  have h₂ := (stdSimplexHomeo q).injective (congrArg Prod.snd h)
  have hμ := eq_of_marginals (isChainSupported_map (chainOf x₁) t₁)
    (isChainSupported_map (chainOf x₂) t₂) h₁ h₂
  rw [simplex_sx_eq_canon, simplex_sx_eq_canon]
  exact simplex_canon_congr hμ _ _

lemma coord_surjective : Function.Surjective (coord.{u} (Δ[p]) (Δ[q])) := by
  rintro ⟨a, b⟩
  obtain ⟨s, rfl⟩ := (stdSimplexHomeo p).surjective a
  obtain ⟨t, rfl⟩ := (stdSimplexHomeo q).surjective b
  obtain ⟨μ, hμ, h₁, h₂⟩ := exists_chainSupported s t
  obtain ⟨k, σ, w, hw⟩ := exists_monotone_rep μ hμ
  refine ⟨simplex (sx σ) w, ?_⟩
  rw [coord_simplex_sx, hw, h₁, h₂]

lemma coord_bijective : Function.Bijective (coord.{u} (Δ[p]) (Δ[q])) :=
  ⟨coord_injective, coord_surjective⟩

/-- `|Δ[p] × Δ[q]|` is compact. -/
instance compactSpace_prism : CompactSpace |Prism.{u} p q| := by
  refine ⟨?_⟩
  have hfin : ∀ k, (Set.univ : Set (Fin (k + 1) →o P p q)).Finite := fun k => by
    have : Finite (Fin (k + 1) →o P p q) := Finite.of_injective _ DFunLike.coe_injective
    exact Set.toFinite _
  let S : Set |Prism.{u} p q| := ⋃ k ∈ Finset.range (Fintype.card (P p q)),
    ⋃ σ ∈ (Set.univ : Set (Fin (k + 1) →o P p q)), Set.range (simplex (sx.{u} σ))
  have hS : IsCompact S := by
    refine (Finset.range _).isCompact_biUnion fun k _ => (hfin k).isCompact_biUnion
      fun σ _ => isCompact_range (simplex (sx σ)).continuous
  convert hS
  symm
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨n, x, t, rfl⟩ := exists_simplex z
  rw [← sx_chainOf x, simplex_sx_eq_canon]
  set μ := stdSimplex.map (chainOf x) t
  have hk : canonDim μ < Fintype.card (P p q) := by
    have := Fintype.card_le_of_injective _ (canonEnum_injective μ)
    simp only [Fintype.card_fin] at this
    omega
  exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk))
    (Set.mem_biUnion (Set.mem_univ _) ⟨_, rfl⟩)

instance t2Space_stdSimplexReal (n : ℕ) : T2Space |(Δ[n] : SSet.{u})| :=
  (stdSimplexHomeo n).symm.isEmbedding.t2Space

/-- The prism homeomorphism `|Δ[p] × Δ[q]| ≃ₜ |Δ[p]| × |Δ[q]|`. -/
noncomputable def prismHomeo (p q : ℕ) : |Prism.{u} p q| ≃ₜ |(Δ[p] : SSet.{u})| × |(Δ[q] : SSet.{u})| :=
  (continuous_coord _ _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ coord_bijective)

@[simp] lemma prismHomeo_apply (z : |Prism.{u} p q|) : prismHomeo p q z = coord _ _ z := rfl

end ProdSimplex

end StableAdams.GammaSpaceHomotopyTheory
