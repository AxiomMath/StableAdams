module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WeakEquivalence
public import StableAdams.AlgebraicTopology.KTheory.Connective.GeneralLinearGammaSpace
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.UnitaryInclusionFiberwise
import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryInclusionLevelwise
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness of a rank-graded Γ-space is fibrewise

Generic. For a rank `ρ : B ⟶ Γ(M)` to a discrete Γ-space:

* **`piFib ρ n v = ∏ⱼ fib ρ 𝟏 (pⱼ v)`** and the fibrewise Segal map **`segFib ρ n v : fib ρ 𝐧 v ⟶ piFib ρ n v`**,
  `σ ↦ (pⱼ σ)ⱼ`;
* **`powSigmaIso ρ n : B(𝟏)ⁿ ≅ ∐_{v ∈ Mⁿ} piFib ρ n v`**, through the components bijection
  `Mⁿ ≃ (M¹)ⁿ` (`MonoidGamma.components_bijective`): a tuple of simplices is a rank vector together with a tuple of
  fibre simplices;
* **`segal_sigma`**: under `fibSigmaIso` and `powSigmaIso`, the Segal map of `B` is the coproduct of the fibrewise
  Segal maps;
* **`isSpecial_iff_segFib`**: `B` is special iff every fibrewise Segal map `segFib ρ n v` is a weak equivalence
  (`isWeakEquivalence_of_sigmaMapSS` and `weak_sigmaMapSS`);
* **`isSpecial_loc_iff`**: specialness of `A_L` is fibrewise; **`segFib_BGL_weak`**, **`segFib_KGeom_weak`**: the
  fibrewise Segal maps of the special block-sum Γ-spaces `BGLnat` and `KGeom` are weak.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

variable {M : Type u} [AddCommMonoid M] {B : GammaSpace.{u}} (ρ : B ⟶ gammaSpace M)

/-- `Mⁿ ≃ (M¹)ⁿ`, the components. -/
def compEquiv (n : ℕ) : Vec M (FinPt.of n) ≃ (Fin n → Vec M (FinPt.of 1)) :=
  Equiv.ofBijective _ (components_bijective M n)

lemma compEquiv_apply (n : ℕ) (v : Vec M (FinPt.of n)) (j : Fin n) :
    compEquiv n v j = push (FinPt.proj n j) v := rfl

/-- **The product of the rank fibres of the components.** -/
def piFib (n : ℕ) (v : Vec M (FinPt.of n)) : SSet.{u} where
  obj K := ∀ j : Fin n, (fib ρ (FinPt.of 1) (push (FinPt.proj n j) v)).obj K
  map θ := ↾fun x j => (fib ρ (FinPt.of 1) _).map θ (x j)
  map_id K := by
    ext x j
    exact (fib ρ (FinPt.of 1) (push (FinPt.proj n j) v)).map_id_apply K (x j)
  map_comp θ θ' := by
    ext x j
    exact (fib ρ (FinPt.of 1) (push (FinPt.proj n j) v)).map_comp_apply θ θ' (x j)

/-- **The fibrewise Segal map.** -/
def segFib (n : ℕ) (v : Vec M (FinPt.of n)) : fib ρ (FinPt.of n) v ⟶ piFib ρ n v where
  app K := ↾fun σ j => (fibMap ρ (FinPt.proj n j) v _ rfl).app K σ
  naturality K K' θ := by
    ext σ
    funext j
    exact NatTrans.naturality_apply (fibMap ρ (FinPt.proj n j) v _ rfl) θ σ

lemma sigma_pi_eq (n : ℕ) {K : SimplexCategoryᵒᵖ} (x : Fin n → (B.obj.obj (FinPt.of 1)).obj K)
    (w w' : Vec M (FinPt.of n)) (e : w = w') (h : ∀ j, rk ρ (x j) = push (FinPt.proj n j) w)
    (h' : ∀ j, rk ρ (x j) = push (FinPt.proj n j) w') :
    (⟨w, fun j => ⟨x j, h j⟩⟩ : Σ v, (piFib ρ n v).obj K) = ⟨w', fun j => ⟨x j, h' j⟩⟩ := by
  subst e
  rfl

/-- The rank vector of a tuple of simplices. -/
def tupRank (n : ℕ) {K : SimplexCategoryᵒᵖ} (x : Fin n → (B.obj.obj (FinPt.of 1)).obj K) : Vec M (FinPt.of n) :=
  (compEquiv n).symm fun j => rk ρ (x j)

lemma rk_tup (n : ℕ) {K : SimplexCategoryᵒᵖ} (x : Fin n → (B.obj.obj (FinPt.of 1)).obj K) (j : Fin n) :
    rk ρ (x j) = push (FinPt.proj n j) (tupRank ρ n x) :=
  (congrFun ((compEquiv n).apply_symm_apply fun j => rk ρ (x j)) j).symm

/-- **A tuple of simplices is a rank vector with a tuple of fibre simplices.** -/
def powSigmaIso (n : ℕ) : SSetPow (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) n ≅ SigmaSS (piFib ρ n) :=
  NatIso.ofComponents (fun K => Equiv.toIso
    { toFun := fun x => ⟨tupRank ρ n x, fun j => ⟨x j, rk_tup ρ n x j⟩⟩
      invFun := fun e j => (e.2 j).1
      left_inv := fun _ => rfl
      right_inv := fun e => by
        obtain ⟨v, τ⟩ := e
        have hv : tupRank ρ n (fun j => (τ j).1) = v := by
          apply (compEquiv n).injective
          rw [tupRank, Equiv.apply_symm_apply]
          funext j
          exact (τ j).2
        exact sigma_pi_eq ρ n (fun j => (τ j).1) _ v hv _ fun j => (τ j).2 })
    fun {K K'} θ => by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      have hr : ∀ j, rk ρ (((B.obj.obj (FinPt.of 1)).map θ).toFun (x j)) = rk ρ (x j) := fun j => rk_map ρ θ (x j)
      have e : tupRank ρ n (fun j => ((B.obj.obj (FinPt.of 1)).map θ).toFun (x j)) = tupRank ρ n x := by
        unfold tupRank
        congr 1
        funext j
        exact hr j
      exact sigma_pi_eq ρ n _ _ _ e _ _

/-- **The Segal map is the coproduct of the fibrewise Segal maps.** -/
theorem segal_sigma (n : ℕ) :
    B.segalMap n ≫ (powSigmaIso ρ n).hom = (fibSigmaIso ρ (FinPt.of n)).hom ≫ sigmaMapSS (segFib ρ n) := by
  ext K σ
  have e : tupRank ρ n (fun j => B.act (FinPt.proj n j) K σ) = rk ρ σ := by
    apply (compEquiv n).injective
    rw [tupRank, Equiv.apply_symm_apply]
    funext j
    exact rk_act ρ (FinPt.proj n j) σ
  exact sigma_pi_eq ρ n _ _ _ e _ _

/-- **A rank-graded Γ-space is special iff all its fibrewise Segal maps are weak equivalences.** -/
theorem isSpecial_iff_segFib :
    B.IsSpecial ↔ ∀ (n : ℕ) (v : Vec M (FinPt.of n)), SSetW.IsWeakEquivalence (segFib ρ n v) := by
  constructor
  · intro h n v
    refine isWeakEquivalence_of_sigmaMapSS _ ?_ v
    refine weak_of_conj (fibSigmaIso ρ (FinPt.of n)).symm (powSigmaIso ρ n).symm ?_ (h n)
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← segal_sigma, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · intro h n
    exact weak_of_conj (fibSigmaIso ρ (FinPt.of n)) (powSigmaIso ρ n) (segal_sigma ρ n)
      (weak_sigmaMapSS _ fun v => h n v)

/-- **Specialness of a componentwise localization is fibrewise.** -/
theorem isSpecial_loc_iff {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M) (L : SSet.{u} ⥤ SSet.{u}) :
    (loc r L).IsSpecial ↔
      ∀ (n : ℕ) (v : Vec M (FinPt.of n)), SSetW.IsWeakEquivalence (segFib (locRank r L) n v) :=
  isSpecial_iff_segFib (locRank r L)

open StableAdams.ConnectiveComplexKTheory.KGeom in
/-- **The fibrewise Segal maps of the block-sum Γ-space `BGL^top(ℂ)` are weak** (by specialness). -/
theorem segFib_BGL_weak (n : ℕ) (v : Vec ℕ (FinPt.of n)) : SSetW.IsWeakEquivalence (segFib dimHom n v) :=
  (isSpecial_iff_segFib dimHom).1 BGLnat_isSpecial n v

open StableAdams.ConnectiveComplexKTheory.KGeom in
/-- **The fibrewise Segal maps of the unitary `KGeom` are weak** (by specialness). -/
theorem segFib_KGeom_weak (n : ℕ) (v : Vec ℕ (FinPt.of n)) : SSetW.IsWeakEquivalence (segFib rankHom n v) :=
  (isSpecial_iff_segFib rankHom).1 KGeom_isSpecial n v

end StableAdams.AlgebraicPermutativeCategories.RankLocal
