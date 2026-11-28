module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplex
import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-!
# The base filtration of a simplicial map

For `p : X ⟶ Y`, `X^{(a)} = X ×_Y sk_a Y` (empty for `a < 0`), where `sk_a Y` consists of the
simplices whose nondegenerate ancestor has dimension `≤ a` (Mathlib's `Y.skeleton (a + 1)`).
The normalized chains are filtered by the images of `N_*(X^{(a)}; R)`.
-/

open CategoryTheory Limits Opposite

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialFiltration

open SSet

variable {X Y : SSet.{u}} (p : X ⟶ Y)

/-- `X^{(a)} = p⁻¹(sk_a Y)`, with `sk_a Y = Y.skeleton (a + 1)`; this is `⊥` for `a < 0`. -/
def baseSkeleton (a : ℤ) : X.Subcomplex :=
  (Y.skeleton (a + 1).toNat).preimage p

/-- `p(x)` has a nondegenerate ancestor of dimension at most `a`. -/
def HasAncestorLE (a : ℤ) {n : ℕ} (x : X _⦋n⦌) : Prop :=
  ∃ (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) (_ : Epi f) (y : Y.nonDegenerate m),
    (m : ℤ) ≤ a ∧ p.app _ x = Y.map f.op y.1

theorem mem_baseSkeleton_iff (a : ℤ) {n : ℕ} (x : X _⦋n⦌) :
    x ∈ (baseSkeleton p a).obj (op ⦋n⦌) ↔ HasAncestorLE p a x := by
  constructor
  · intro hx
    change p.app _ x ∈ (Y.skeleton (a + 1).toNat).obj _ at hx
    obtain ⟨m, f, hf, y, hy⟩ := Y.exists_nonDegenerate (p.app _ x)
    have := isSplitEpi_of_epi f
    refine ⟨m, f, hf, y, ?_, hy⟩
    have hs : Y.map (section_ f).op (p.app _ x) = y.1 := by
      rw [hy, ← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id,
        Functor.map_id_apply]
    have hy' : y.1 ∈ (Y.skeleton (a + 1).toNat).obj _ := by
      rw [← hs]; exact (Y.skeleton _).map _ hx
    rw [mem_skeleton_obj_iff_of_nonDegenerate] at hy'
    omega
  · rintro ⟨m, f, hf, y, hm, hy⟩
    change p.app _ x ∈ (Y.skeleton (a + 1).toNat).obj _
    rw [hy]
    exact (Y.skeleton _).map _ (Y.mem_skeleton y.1 (by omega))

variable (R : Type u) [CommRing R]

/-- The `n`-chain of `X` given by a simplex `x` (zero if `x` is degenerate). -/
noncomputable abbrev chain {Z : SSet.{u}} {n : ℕ} (x : Z _⦋n⦌) :
    (Z.normalizedChainComplex (ModuleCat.of R R)).X n :=
  (Z.ιNormalizedChainComplex (R := ModuleCat.of R R) x).hom (1 : R)

theorem span_chain_nonDegenerate (Z : SSet.{u}) (n : ℕ) :
    Submodule.span R {c | ∃ x ∈ Z.nonDegenerate n, chain R x = c} = ⊤ := by
  set S := Submodule.span R {c | ∃ x ∈ Z.nonDegenerate n, chain R x = c}
  have h : (ModuleCat.ofHom S.mkQ :
      (Z.normalizedChainComplex (ModuleCat.of R R)).X n ⟶ ModuleCat.of R (_ ⧸ S)) = 0 := by
    refine normalizedChainComplex_hom_ext _ (fun x hx => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Submodule.Quotient.mk (chain R x) = (0 : _ ⧸ S)
    exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨x, hx, rfl⟩)
  rw [eq_top_iff]
  intro c _
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) c
  exact (Submodule.Quotient.mk_eq_zero S).1 this

/-- `F_a N_n(X; R)`: the image of `N_n(X^{(a)}; R) → N_n(X; R)`. -/
noncomputable def filtration (a : ℤ) (n : ℕ) :
    Submodule R ((X.normalizedChainComplex (ModuleCat.of R R)).X n) :=
  LinearMap.range ((normalizedChainComplexMap (baseSkeleton p a).ι
    (ModuleCat.of R R)).f n).hom

theorem chain_map {Z W : SSet.{u}} (g : Z ⟶ W) {n : ℕ} (z : Z _⦋n⦌) :
    ((normalizedChainComplexMap g (ModuleCat.of R R)).f n).hom (chain R z) =
      chain R (g.app _ z) := by
  rw [chain, ← ModuleCat.comp_apply, ι_normalizedChainComplexMap_f]

/-- The equivalence clause: `F_a N_n` is spanned by the nondegenerate `x ∈ X_n` such that
`p(x)` has a nondegenerate ancestor of dimension at most `a`. -/
theorem filtration_eq_span (a : ℤ) (n : ℕ) :
    filtration p R a n =
      Submodule.span R {c | ∃ x ∈ X.nonDegenerate n, HasAncestorLE p a x ∧ chain R x = c} := by
  apply le_antisymm
  · rw [filtration, LinearMap.range_eq_map, ← span_chain_nonDegenerate R,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, chain_map]
    by_cases hz : (baseSkeleton p a).ι.app _ z ∈ X.nonDegenerate n
    · exact Submodule.subset_span ⟨_, hz, (mem_baseSkeleton_iff p a _).1 z.2, rfl⟩
    · rw [← mem_degenerate_iff_notMem_nonDegenerate] at hz
      rw [chain, ιNormalizedChainComplex_eq_zero _ _ hz]
      exact zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨x, -, hx, rfl⟩
    exact ⟨chain R (⟨x, (mem_baseSkeleton_iff p a x).2 hx⟩ :
      (baseSkeleton p a : SSet) _⦋n⦌), chain_map R _ _⟩

theorem filtration_mono {a b : ℤ} (h : a ≤ b) (n : ℕ) :
    filtration p R a n ≤ filtration p R b n := by
  simp only [filtration_eq_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, hx, ⟨m, f, hf, y, hm, hy⟩, rfl⟩
  exact ⟨x, hx, ⟨m, f, hf, y, hm.trans h, hy⟩, rfl⟩

theorem filtration_neg {a : ℤ} (h : a < 0) (n : ℕ) :
    filtration p R a n = ⊥ := by
  rw [filtration_eq_span, Submodule.span_eq_bot]
  rintro _ ⟨x, -, ⟨m, -, -, -, hm, -⟩, rfl⟩
  omega

theorem filtration_eq_top {a : ℤ} {n : ℕ} (h : (n : ℤ) ≤ a) :
    filtration p R a n = ⊤ := by
  rw [filtration_eq_span, eq_top_iff, ← span_chain_nonDegenerate R]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, hx, (mem_baseSkeleton_iff p a x).1 ?_, rfl⟩
  exact Y.mem_skeleton (p.app _ x) (by omega)

theorem filtration_d_mem (a : ℤ) (n : ℕ) (c) (hc : c ∈ filtration p R a n) :
    FilteredSpectral.dO _ n c ∈ filtration p R a (n - 1) := by
  obtain ⟨c, rfl⟩ := hc
  refine ⟨((baseSkeleton p a : SSet).normalizedChainComplex (ModuleCat.of R R)).d n (n - 1)
    |>.hom c, ?_⟩
  have := congrArg (fun φ => φ.hom c)
    ((normalizedChainComplexMap (baseSkeleton p a).ι (ModuleCat.of R R)).comm n (n - 1))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  exact this.symm

/-- The base filtration of `N_*(X; R)` as a filtration of chain complexes. -/
noncomputable def baseFiltration :
    FilteredSpectral.Filtration (X.normalizedChainComplex (ModuleCat.of R R)) where
  F := filtration p R
  mono h n := filtration_mono p R h n
  d_mem := filtration_d_mem p R

theorem baseFiltration_firstQuadrant : FilteredSpectral.FirstQuadrant (baseFiltration p R) where
  neg _ ha n := filtration_neg p R ha n
  top _ := filtration_eq_top p R le_rfl

section Cells

variable {a : ℕ} (σ : Y.nonDegenerate a)

/-- `P_σ = X ×_Y Δ[a]`. -/
noncomputable def P : SSet.{u} := pullback p (yonedaEquiv.symm σ.1)

end Cells

end StableAdams.ArithmeticFractureSquare.SimplicialFiltration
