module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.CollapseWeakEquiv
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Special
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Special
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness of the corrected componentwise localization; the corrected `S⁻¹𝒰` target is special

Universe `0`, for a rank-graded Γ-space `r : A ⟶ Γ(M)` and any `L`:

* **`facV r L X w : L(fib r X w) ⟶ fib (locRankV) X w`**, uniform in `w` (no case split on the rank): `τ ↦ [w, τ]`;
* **`facV_isIso_of_ne`**: for `w ≠ 0` it is an isomorphism; `collToFib`, **`isIso_collToFib`**: the rank-zero fibre
  of `locV(X)` is the RoofWordNormalization collapse `L(fib r X 0)/L(∗)`, and `coll ≫ collToFib = facV` (`coll_collToFib`);
  **`facV_weak`**: every `facV` is a weak equivalence when `L(∗)` is weakly contractible (`coll_weak`);
* **`segFib_locV_eq`**: `facV ≫ segFib(locV) = L(segFib(A)) ≫ piCmp ≫ ∏ facV`, for EVERY rank vector, including those
  with zero components and `v = 0` (signed-rank cancellations keep the true fibre maps);
* **`isSpecial_locV`**: if `A` is special and `L` preserves weak equivalences and finite products and `L(∗)` is
  weakly contractible, then `locV r L` is special;
* actual instance, unconditional: **`isSpecial_sLocV_pU`** (the corrected `𝒫_p`-localization of
  `S⁻¹𝒰` retaining its virtual rank-zero component is special: `sGamma_isSpecial`, `weq_pU_map`,
  `weq_pU_piCmp`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout
  StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.Collapse StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.ArithmeticFractureSquare.ModP
  StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable {M : Type} [AddCommMonoid M] {A : GammaSpace.{0}} (r : A ⟶ gammaSpace M) (L : SSet.{0} ⥤ SSet.{0})

/-- **The uniform factor map.** -/
def facV (X : FinPt) (w : Vec M X) : L.obj (fib r X w) ⟶ fib (locRankV r L) X w where
  app K := ↾fun τ => ⟨nrm r L X w τ, eltRankV_nrm r L w τ⟩
  naturality K K' θ := by
    ext τ
    exact Subtype.ext (eltMapV_nrm r L θ w τ).symm

lemma facV_isIso_of_ne (X : FinPt) (w : Vec M X) (hw : w ≠ zv X) : IsIso (facV r L X w) := by
  have hn : ∀ {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X w)).obj K), ¬ IsPt r L X w τ := fun _ h => hw h.1
  refine isIso_of_bij _ fun K => ⟨fun τ τ' h => ?_, fun z => ?_⟩
  · have h1 := congrArg Subtype.val h
    change nrm r L X w τ = nrm r L X w τ' at h1
    rw [nrm_of_not r L (hn τ), nrm_of_not r L (hn τ')] at h1
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Option.some.inj h1)).2)
  · obtain ⟨e, he⟩ := z
    rcases e with _ | ⟨w', τ'⟩
    · exact absurd he.symm hw
    · change w' = w at he
      subst he
      exact ⟨τ'.1, Subtype.ext (nrm_of_not r L τ'.2)⟩

variable (X : FinPt)

lemma rank_bwColl {K : SimplexCategoryᵒᵖ} (q : (Coll (A0 r L X)).obj K) : eltRankV r L (bwColl r L X q) = zv X := by
  induction q using Quotient.inductionOn with
  | h x =>
    rcases x with _ | z
    · rfl
    · exact eltRankV_nrm r L (zv X) z

/-- **The collapse onto the rank-zero fibre of `locV(X)`.** -/
def collToFib : Coll (A0 r L X) ⟶ fib (locRankV r L) X (zv X) where
  app K := TypeCat.ofHom fun q => ⟨bwColl r L X q, rank_bwColl r L X q⟩
  naturality K K' θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => Subtype.ext ?_
    induction q using Quotient.inductionOn with
    | h x =>
      rcases x with _ | z
      · rfl
      · exact (eltMapV_nrm r L θ (zv X) z).symm

lemma coll_collToFib : coll (A0 r L X) ≫ collToFib r L X = facV r L X (zv X) := rfl

lemma isIso_collToFib : IsIso (collToFib r L X) := by
  refine isIso_of_bij _ fun K => ⟨fun q q' h => ?_, fun z => ?_⟩
  · have h1 : bwColl r L X q = bwColl r L X q' := congrArg Subtype.val h
    have h2 := congrArg (fwE r L X) h1
    have e1 := fw_bw r L X (K := K) ⟨none, q⟩
    have e2 := fw_bw r L X (K := K) ⟨none, q'⟩
    change fwE r L X (bwColl r L X q) = ⟨none, q⟩ at e1
    change fwE r L X (bwColl r L X q') = ⟨none, q'⟩ at e2
    rw [e1, e2] at h2
    exact eq_of_heq (Sigma.mk.inj h2).2
  · obtain ⟨e, he⟩ := z
    rcases e with _ | ⟨v, τ⟩
    · exact ⟨Quotient.mk _ none, rfl⟩
    · change v = zv X at he
      subst he
      exact ⟨Quotient.mk _ (some τ.1), Subtype.ext (nrm_of_not r L τ.2)⟩

/-- **Every factor map is a weak equivalence** when `L(∗)` is weakly contractible. -/
theorem facV_weak (hpt : IsWeaklyContractible (L.obj ptS)) (w : Vec M X) :
    SSetW.IsWeakEquivalence (facV r L X w) := by
  by_cases hw : w = zv X
  · subst hw
    have := isIso_toRange r L X
    have hA : IsWeaklyContractible (A0 r L X : SSet.{0}) :=
      weak_toPt_of_iso (SSet.Subcomplex.toRange (L.map (ptIncl r X (zv X) rfl))) hpt
    have := isIso_collToFib r L X
    rw [← coll_collToFib]
    exact (coll_weak (A0 r L X) hA).comp (SSetW.isWeakEquivalence_of_isIso _)
  · have := facV_isIso_of_ne r L X w hw
    exact SSetW.isWeakEquivalence_of_isIso _

/-- **The fibrewise Segal map of `locV`, uniformly in the rank vector.** -/
theorem segFib_locV_eq (n : ℕ) (v : Vec M (FinPt.of n)) :
    facV r L (FinPt.of n) v ≫ segFib (locRankV r L) n v =
      L.map (segFib r n v) ≫ piCmp L (fun j => fib r (FinPt.of 1) (push (FinPt.proj n j) v)) ≫
        piMap (fun j => facV r L (FinPt.of 1) (push (FinPt.proj n j) v)) := by
  ext K τ
  funext j
  refine Subtype.ext ?_
  change eltActV r L (FinPt.proj n j) K (nrm r L _ v τ) =
    nrm r L _ (push (FinPt.proj n j) v) ((L.map (projS _ j)).app K ((L.map (segFib r n v)).app K τ))
  rw [eltActV_nrm r L _ v τ _ rfl]
  unfold actW
  congr 1
  rw [← segFib_proj r n v j]
  exact congrArg (fun φ => φ.app K τ) (L.map_comp (segFib r n v) (projS _ j))

/-- **Specialness of the corrected componentwise localization.** -/
theorem isSpecial_locV (hA : A.IsSpecial)
    (hW : ∀ {F G : SSet.{0}} (f : F ⟶ G), SSetW.IsWeakEquivalence f → SSetW.IsWeakEquivalence (L.map f))
    (hP : PreservesPiS L) (hpt : IsWeaklyContractible (L.obj ptS)) : (locV r L).IsSpecial := by
  refine (isSpecial_iff_segFib (locRankV r L)).2 fun n v => ?_
  have hR : SSetW.IsWeakEquivalence (L.map (segFib r n v) ≫ piCmp L _ ≫ piMap _) :=
    (hW _ ((isSpecial_iff_segFib r).1 hA n v)).comp ((hP n _).comp
      (piMap_weak _ fun j => facV_weak r L _ hpt _))
  rw [← segFib_locV_eq] at hR
  exact SSetW.IsWeakEquivalence.of_comp_right (facV_weak r L _ hpt v) hR

variable (p : ℕ) [Fact p.Prime]

/-- **The corrected `𝒫_p`-localization of `S⁻¹𝒰`, retaining its virtual rank-zero component, is special.** -/
theorem isSpecial_sLocV_pU : (sLocV (pUFunctor p)).IsSpecial :=
  isSpecial_locV sRank (pUFunctor p) sGamma_isSpecial (fun f hf => weak_pU_map p f hf) (preservesPiS_pU p)
    (contractible_pU_ptS p)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
