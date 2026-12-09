module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import StableAdams.AlgebraicTopology.SimplexCategory.EpiCount

@[expose] public section

/-!
# Dimension counting for normalized complexes of simplicial chain complexes

For a simplicial object `Z` in rational chain complexes, the Dold–Kan equivalence decomposes each
`Z_p` as `⨁_{⦋p⦌ ↠ ⦋k⦌} (N Z)_k`, so
`dim H_q(Z_p) = ∑_k (p choose k) · dim H_q((N Z)_k)`. If `dim H_q(Z_p) = (p choose q)` for all `p`,
binomial inversion gives `dim H_q((N Z)_k) = [k = q]`.
-/

noncomputable section

open CategoryTheory Limits Opposite Finset AlgebraicTopology
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

/-- Rational chain complexes. -/
abbrev RatComplex := ChainComplex (ModuleCat.{0} ℚ) ℕ

instance : HasFiniteBiproducts RatComplex := HasFiniteBiproducts.of_hasFiniteProducts

section Biproduct

variable {ι : Type} [Fintype ι] (F : ι → RatComplex) (q : ℕ)

/-- Homology of a finite coproduct of rational chain complexes. -/
def homologySigmaIso :
    (∐ F).homology q ≅ ModuleCat.of ℚ (∀ i, (F i).homology q) :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso (biproduct.isoCoproduct F).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ q).mapBiproduct F ≪≫
    ModuleCat.biproductIsoPi _

theorem finite_homology_of_sigma [Module.Finite ℚ ((∐ F).homology q)] (i : ι) :
    Module.Finite ℚ ((F i).homology q) := by
  have : Module.Finite ℚ (∀ i, (F i).homology q) :=
    Module.Finite.equiv (homologySigmaIso F q).toLinearEquiv
  exact Module.Finite.of_surjective (LinearMap.proj (R := ℚ) (φ := fun i => (F i).homology q) i)
    (fun x => by classical exact ⟨Function.update 0 i x, by simp⟩)

theorem finrank_homology_sigma [∀ i, Module.Finite ℚ ((F i).homology q)] :
    Module.finrank ℚ ((∐ F).homology q) = ∑ i, Module.finrank ℚ ((F i).homology q) := by
  rw [(homologySigmaIso F q).toLinearEquiv.finrank_eq]
  exact Module.finrank_pi_fintype ℚ

end Biproduct

section DoldKan

variable (Z : SimplicialObject RatComplex)

/-- The normalized complex `N Z`, a chain complex of chain complexes. -/
abbrev normZ : ChainComplex RatComplex ℕ := (normalizedMooreComplex RatComplex).obj Z

/-- The Dold–Kan decomposition `Z_p ≅ ∐_{A} (N Z)_{len A}`. -/
def levelSigmaIso (p : ℕ) :
    Z.obj (op ⦋p⦌) ≅ ∐ fun A : SimplicialObject.Splitting.IndexSet (op ⦋p⦌) =>
      (normZ Z).X A.1.unop.len :=
  (Abelian.DoldKan.equivalence.unitIso.app Z).app (op ⦋p⦌) ≪≫ Iso.refl _

theorem finite_homology_normZ (q k : ℕ) [hZ : Module.Finite ℚ ((Z.obj (op ⦋k⦌)).homology q)] :
    Module.Finite ℚ (((normZ Z).X k).homology q) := by
  have : Module.Finite ℚ ((∐ fun A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌) =>
      (normZ Z).X A.1.unop.len).homology q) :=
    Module.Finite.equiv (HomologicalComplex.homologyMapIso (levelSigmaIso Z k) q).toLinearEquiv
  exact finite_homology_of_sigma (fun A : SimplicialObject.Splitting.IndexSet (op ⦋k⦌) =>
      (normZ Z).X A.1.unop.len) q (SimplicialObject.Splitting.IndexSet.id (op ⦋k⦌))

theorem finrank_homology_level (q p : ℕ)
    [hZ : ∀ k, Module.Finite ℚ ((Z.obj (op ⦋k⦌)).homology q)] :
    Module.finrank ℚ ((Z.obj (op ⦋p⦌)).homology q) =
      ∑ k ∈ range (p + 1), p.choose k * Module.finrank ℚ (((normZ Z).X k).homology q) := by
  have hN : ∀ k, Module.Finite ℚ (((normZ Z).X k).homology q) := fun k =>
    finite_homology_normZ Z q k
  rw [(HomologicalComplex.homologyMapIso (levelSigmaIso Z p) q).toLinearEquiv.finrank_eq]
  erw [finrank_homology_sigma]
  set f : ℕ → ℕ := fun k => Module.finrank ℚ (((normZ Z).X k).homology q)
  change ∑ A : SimplicialObject.Splitting.IndexSet (op ⦋p⦌), f A.1.unop.len = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : SimplicialObject.Splitting.IndexSet (op ⦋p⦌) =>
    A.1.unop.len) (t := range (p + 1)) (fun A _ => Finset.mem_range.2
      (Nat.lt_succ_of_le (SimplexCategory.len_le_of_epi A.e)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.1 hA).2]), Finset.sum_const,
    smul_eq_mul]
  congr 1
  rw [← EpiCount.card_indexSet_len (p := p) (k := k), Fintype.card_subtype]

end DoldKan

/-- **Binomial inversion.** -/
theorem binomial_inversion (q : ℕ) (a : ℕ → ℕ)
    (h : ∀ p, ∑ k ∈ range (p + 1), p.choose k * a k = p.choose q) (k : ℕ) :
    a k = if k = q then 1 else 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk := h k
    rw [Finset.sum_range_succ, Nat.choose_self, one_mul,
      Finset.sum_congr rfl (fun j hj => by rw [ih j (Finset.mem_range.1 hj)])] at hk
    have hsum : ∑ j ∈ range k, k.choose j * (if j = q then 1 else 0) =
        if q < k then k.choose q else 0 := by
      split_ifs with hq
      · rw [Finset.sum_eq_single q (fun j _ hj => by simp [hj]) (fun h => absurd
          (Finset.mem_range.2 hq) h)]
        simp
      · exact Finset.sum_eq_zero fun j hj => by
          have := Finset.mem_range.1 hj
          have : j ≠ q := by omega
          simp [this]
    rw [hsum] at hk
    split_ifs at hk with hq
    · have : k ≠ q := by omega
      simp only [this, ite_false]
      omega
    · rw [zero_add] at hk
      rw [hk]
      rcases Nat.lt_or_ge k q with h1 | h1
      · rw [Nat.choose_eq_zero_of_lt h1]; simp [Nat.ne_of_lt h1]
      · have : k = q := by omega
        subst this; simp

theorem finrank_homology_normZ_of_choose (Z : SimplicialObject RatComplex) (q : ℕ)
    [∀ k, Module.Finite ℚ ((Z.obj (op ⦋k⦌)).homology q)]
    (h : ∀ p, Module.finrank ℚ ((Z.obj (op ⦋p⦌)).homology q) = p.choose q) (k : ℕ) :
    Module.finrank ℚ (((normZ Z).X k).homology q) = if k = q then 1 else 0 :=
  binomial_inversion q _ (fun p => (finrank_homology_level Z q p).symm.trans (h p)) k

end StableAdams.ConnectiveComplexKTheory
