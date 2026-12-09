module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SliceDisk
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology Set
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.CellForm

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SlicedFibre

variable {K L : SSet.{u}} (f : K ⟶ L) {m : ℕ}
    (σ : L.nonDegenerate m) (b : stdSimplex ℝ (Fin (m + 1)))

abbrev ActualFibre := {x : |K| // SSet.toTop.map f x = simplex σ.1 b}

structure FibreCell where
  n : ℕ
  τ : K.nonDegenerate n
  α : ⦋n⦌ ⟶ ⦋m⦌
  epi : Epi α
  image : f.app _ τ.1 = L.map α.op σ.1

attribute [instance] FibreCell.epi

theorem characteristic_mem (c : FibreCell f σ) (t : Slice c.α.toOrderHom b) :
    SSet.toTop.map f (simplex c.τ.1 t.1) = simplex σ.1 b := by
  rw [simplex_naturality, c.image, simplex_map, t.2]

def characteristic (c : FibreCell f σ) :
    C(Slice c.α.toOrderHom b, ActualFibre f σ b) :=
  ⟨fun t ↦ ⟨simplex c.τ.1 t.1, characteristic_mem f σ b c t⟩,
    ((simplex c.τ.1).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem characteristic_val (c : FibreCell f σ) (t : Slice c.α.toOrderHom b) :
    (characteristic f σ b c t).1 = simplex c.τ.1 t.1 := rfl

theorem characteristic_injOn (c : FibreCell f σ) :
    Set.InjOn (characteristic f σ b c) {t | ∀ i, 0 < t.1 i} := by
  intro t ht t' ht' h
  apply Subtype.ext
  exact eq_of_heq (canon_unique c.τ c.τ t.1 t'.1 ht ht' (congrArg Subtype.val h)).2.2

theorem characteristic_disjoint {c c' : FibreCell f σ}
    {t : Slice c.α.toOrderHom b} {t' : Slice c'.α.toOrderHom b}
    (ht : ∀ i, 0 < t.1 i) (ht' : ∀ i, 0 < t'.1 i)
    (h : characteristic f σ b c t = characteristic f σ b c' t') :
    c.n = c'.n ∧ HEq c.τ c'.τ ∧ HEq t.1 t'.1 :=
  canon_unique c.τ c'.τ t.1 t'.1 ht ht' (congrArg Subtype.val h)

theorem characteristic_cover (hb : ∀ j, 0 < b j) (x : ActualFibre f σ b) :
    ∃ (c : FibreCell f σ) (t : Slice c.α.toOrderHom b),
      (∀ i, 0 < t.1 i) ∧ characteristic f σ b c t = x := by
  obtain ⟨n₀, s, t₀, hs⟩ := exists_simplex x.1
  obtain ⟨n, τ, t, θ, ht, he, hτ⟩ := exists_canon s t₀
  have hx : simplex τ.1 t = x.1 := he.symm.trans hs
  obtain ⟨k, α, hα, η, hη⟩ := L.exists_nonDegenerate (f.app _ τ.1)
  have hp : ∀ i, 0 < stdSimplex.map α.toOrderHom t i := map_pos_of_epi α t ht
  have hbase : simplex η.1 (stdSimplex.map α.toOrderHom t) = simplex σ.1 b := by
    rw [← simplex_map, ← hη, ← simplex_naturality, hx]
    exact x.2
  obtain ⟨hdim, hησ, htb⟩ := canon_unique η σ _ b hp hb hbase
  subst k
  have hησ' : η = σ := eq_of_heq hησ
  subst η
  let c : FibreCell f σ := ⟨n, τ, α, hα, hη⟩
  refine ⟨c, ⟨t, eq_of_heq htb⟩, ht, ?_⟩
  apply Subtype.ext
  exact hx

def cellDisk (c : FibreCell f σ) (hb : ∀ j, 0 < b j) :
    Metric.closedBall (0 : Fin (∑ j, blockDim c.α.toOrderHom j) → ℝ) 1 ≃ₜ
      Slice c.α.toOrderHom b :=
  sliceDisk c.α.toOrderHom (SimplexCategory.epi_iff_surjective.1 c.epi) b hb

theorem cell_dimension (c : FibreCell f σ) :
    (∑ j, blockDim c.α.toOrderHom j) = c.n - m := by
  simpa using sum_blockDim c.α.toOrderHom (SimplexCategory.epi_iff_surjective.1 c.epi)

end StableAdams.ArithmeticFractureSquare.SlicedFibre
