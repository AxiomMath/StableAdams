module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.DiscreteGroup
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The alternating-face complex of `ND` is the inhomogeneous bar complex

`C_*(ND; k)` is Mathlib's unnormalized `SSet.chainComplex (ND D) (ModuleCat.of k k)`, whose
`n`-chains are a coproduct of copies of `k` indexed by `(ND D)_n`. Mathlib's group homology is the
homology of `groupHomology.inhomogeneousChains (Rep.trivial k D k)`, with `n`-chains
`(Fin n → D) →₀ k` and differential
`d(g ⊗ a) = (g₁, …, gₙ) ⊗ a + ∑ⱼ (-1)^{j+1} (Fin.contractNth j (· * ·) g) ⊗ a`
(the `ρ(g₀)⁻¹` of the first term is trivial). With the right-action convention for `ND`, the
`0`-th face drops the first label and the `(j+1)`-st face is `Fin.contractNth j (· * ·)`, so sending
the generator of a simplex to the basis vector of its tuple of labels is an isomorphism of chain
complexes on the same tuple basis (`chainIso`), not only of homology. For a group homomorphism
`f : D →* D'`, `trivialRes` is the identity of `k` as the coefficient map
`Rep.trivial k D k ⟶ Rep.res f (Rep.trivial k D' k)` of Mathlib's functoriality of group homology.

Everything holds for every commutative ring `k` (in particular every field).
-/

open CategoryTheory Limits Opposite groupHomology Finsupp

open scoped Simplicial

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

variable (k : Type u) [CommRing k] {D : Type u} [Group D]

/-- The degree-`n` comparison: the generator of a simplex goes to the basis vector of its labels. -/
def chainsXIso (n : ℕ) :
    ((ND D).chainComplex (ModuleCat.of k k)).X n ≅
      (inhomogeneousChains (Rep.trivial k D k)).X n where
  hom := Sigma.desc fun x : (ND D) _⦋n⦌ =>
    (ModuleCat.ofHom (Finsupp.lsingle (labelEquiv n x)) :
      ModuleCat.of k k ⟶ ModuleCat.of k ((Fin n → D) →₀ k))
  inv := ModuleCat.ofHom (Finsupp.lsum k fun g : Fin n → D =>
    ((ND D).ιChainComplex (R := ModuleCat.of k k) (n := n) ((labelEquiv n).symm g)).hom)
  hom_inv_id := by
    refine SSet.chainComplex_hom_ext fun x => ?_
    simp only [SSet.ιChainComplex, Category.comp_id]
    rw [Sigma.ι_desc_assoc]
    ext : 2
    simp
  inv_hom_id := by
    refine inhomogeneousChains.ext fun g => ?_
    ext : 2
    simp [SSet.ιChainComplex]

theorem ι_chainsXIso_hom {n : ℕ} (x : (ND D) _⦋n⦌) :
    (ND D).ιChainComplex (R := ModuleCat.of k k) x ≫ (chainsXIso k n).hom =
      ModuleCat.ofHom (Finsupp.lsingle (labelEquiv n x)) := by
  simp [chainsXIso, SSet.ιChainComplex]

theorem chainsXIso_comm (n : ℕ) :
    (chainsXIso k (n + 1)).hom ≫ (inhomogeneousChains (Rep.trivial k D k)).d (n + 1) n =
      ((ND D).chainComplex (ModuleCat.of k k)).d (n + 1) n ≫ (chainsXIso k n).hom := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  rw [SSet.ιChainComplex_d_assoc, reassoc_of% ι_chainsXIso_hom, inhomogeneousChains.d_def,
    Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_chainsXIso_hom]
  ext : 2
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, lsingle_apply,
    labelEquiv_apply]
  erw [inhomogeneousChains.d_single]
  rw [Fin.sum_univ_succ (n := n + 1), labels_δ_zero]
  simp only [labels_δ_succ]
  simp [pow_succ]

variable (D) in
/-- **The chain isomorphism** `C_*(ND; k) ≅ inhomogeneousChains (Rep.trivial k D k)`: the identity
on the tuple basis (the generator of `x ∈ (ND)_n` goes to the basis vector of its labels). -/
def chainIso :
    (ND D).chainComplex (ModuleCat.of k k) ≅ inhomogeneousChains (Rep.trivial k D k) :=
  HomologicalComplex.Hom.isoOfComponents (chainsXIso k) (by
    rintro _ n rfl
    exact chainsXIso_comm k n)

theorem ι_chainIso_hom_f {n : ℕ} (x : (ND D) _⦋n⦌) :
    (ND D).ιChainComplex (R := ModuleCat.of k k) x ≫ (chainIso k D).hom.f n =
      ModuleCat.ofHom (Finsupp.lsingle (labelEquiv n x)) :=
  ι_chainsXIso_hom k x

/-- The identity of `k`, as the coefficient map `Rep.trivial k D k ⟶ res f (Rep.trivial k D' k)`
along a homomorphism `f : D →* D'` used by Mathlib's functoriality of group homology. -/
def trivialRes {D' : Type u} [Group D'] (f : D →* D') :
    Rep.trivial k D k ⟶ Rep.res f (Rep.trivial k D' k) :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

end StableAdams.ArithmeticFractureSquare.Bar
