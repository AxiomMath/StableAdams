module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.FiberwiseSegal
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.DwyerKanInvariance
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Unitary
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness of the componentwise localization

For a rank-graded Γ-space `A` and an endofunctor `L` of simplicial sets:

* `projS`, **`piCmp L P : L(∏ P) ⟶ ∏ L(P i)`**, the comparison of `L` with finite levelwise products
  (`RigidificationGraphPushout.PiS`), and the property **`PreservesPiS L`** (every `piCmp` is a weak equivalence);
* `toZ`, `factorMap`: the factor maps `L(fib r 𝟏 w) ⟶ fib (locRank) 𝟏 w` (the fibre identification for `w ≠ 0`, the
  map to the point for `w = 0`);
* **`segFib_loc_eq`**: on every nonzero rank `v`, the fibrewise Segal map of `A_L` through `fibIncl` is
  `L(segFib r n v)` followed by `piCmp` and the product of factor maps;
* `eq_none_of_zero`, `segFib_loc_zero_isIso`: on the rank-zero fibre it is an isomorphism of points;
* **`isSpecial_loc`**: if `A` is special, `L` preserves weak equivalences and finite products (`PreservesPiS`), and
  `L` of the rank-zero fibre of `A(𝟏)` is weakly contractible (`toZ` weak), then **`A_L` is special**;
  **`isSpecial_KLoc`**: for the block-sum Γ-space `KGeom`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

/-- The projection of a finite levelwise product. -/
def projS {n : ℕ} (P : Fin n → SSet.{u}) (i : Fin n) : PiS P ⟶ P i where
  app _ := ↾fun x => x i
  naturality _ _ _ := rfl

variable (L : SSet.{u} ⥤ SSet.{u})

/-- **The comparison of `L` with finite products.** -/
def piCmp {n : ℕ} (P : Fin n → SSet.{u}) : L.obj (PiS P) ⟶ PiS (fun i => L.obj (P i)) where
  app K := ↾fun x i => (L.map (projS P i)).app K x
  naturality K K' θ := by
    ext x
    funext i
    exact NatTrans.naturality_apply (L.map (projS P i)) θ x

/-- `L` preserves finite levelwise products up to weak equivalence. -/
def PreservesPiS : Prop := ∀ (n : ℕ) (P : Fin n → SSet.{u}), SSetW.IsWeakEquivalence (piCmp L P)

variable {M : Type u} [AddCommMonoid M] {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M)

/-- Every simplex of a rank-zero fibre of `A_L` is the basepoint. -/
lemma eq_none_of_zero {X : FinPt} {w : Vec M X} (h : w = zv X) {K : SimplexCategoryᵒᵖ}
    (x : (fib (locRank r L) X w).obj K) : x.1 = Option.none := by
  obtain ⟨e, he⟩ := x
  rcases e with _ | ⟨⟨w', hw'⟩, τ⟩
  · rfl
  · exact absurd ((show w' = w from he).trans h) hw'

/-- The map to a rank-zero fibre of `A_L` (the point). -/
def toZ (F : SSet.{u}) {X : FinPt} (w : Vec M X) (h : w = zv X) : F ⟶ fib (locRank r L) X w where
  app _ := ↾fun _ => ⟨Option.none, h.symm⟩
  naturality _ _ _ := rfl

open Classical in
/-- The factor maps. -/
def factorMap {X : FinPt} (w : Vec M X) : L.obj (fib r X w) ⟶ fib (locRank r L) X w :=
  if h : w = zv X then toZ L r _ w h else fibIncl r L X w h

lemma segFib_proj (n : ℕ) (v : Vec M (FinPt.of n)) (j : Fin n) :
    segFib r n v ≫ projS (fun j => fib r (FinPt.of 1) (push (FinPt.proj n j) v)) j =
      fibMap r (FinPt.proj n j) v _ rfl := rfl

/-- **On nonzero ranks the fibrewise Segal map of `A_L` is `L` of that of `A`, then the product comparison.** -/
theorem segFib_loc_eq (n : ℕ) (v : Vec M (FinPt.of n)) (hv : v ≠ zv _) :
    fibIncl r L (FinPt.of n) v hv ≫ segFib (locRank r L) n v =
      L.map (segFib r n v) ≫ piCmp L (fun j => fib r (FinPt.of 1) (push (FinPt.proj n j) v)) ≫
        piMap (fun j => factorMap L r (push (FinPt.proj n j) v)) := by
  ext K τ
  funext j
  refine Subtype.ext ?_
  change eltAct r L (FinPt.proj n j) K (some ⟨⟨v, hv⟩, τ⟩) =
    ((factorMap L r (push (FinPt.proj n j) v)).app K
      ((L.map (projS _ j)).app K ((L.map (segFib r n v)).app K τ))).1
  by_cases h : push (FinPt.proj n j) v = zv _
  · rw [eltAct_some_of_eq r L _ ⟨v, hv⟩ τ h, eq_none_of_zero L r h]
  · rw [eltAct_some_of_ne r L _ ⟨v, hv⟩ τ _ rfl h]
    unfold factorMap
    simp only [h, ↓reduceDIte]
    change some _ = some _
    congr 2
    rw [← segFib_proj r n v j]
    exact congrArg (fun φ => φ.app K τ) (L.map_comp (segFib r n v) (projS _ j))

/-- On the rank-zero fibre the fibrewise Segal map of `A_L` is an isomorphism. -/
theorem segFib_loc_zero_isIso (n : ℕ) : IsIso (segFib (locRank r L) n (zv _)) := by
  refine isIso_of_bij _ fun K => ⟨fun x y _ => Subtype.ext ((eq_none_of_zero L r rfl x).trans
    (eq_none_of_zero L r rfl y).symm), fun z => ⟨⟨Option.none, rfl⟩, ?_⟩⟩
  funext j
  exact Subtype.ext ((eq_none_of_zero L r (push_zv _) _).trans (eq_none_of_zero L r (push_zv _) (z j)).symm)

/-- **Specialness of the componentwise localization.** -/
theorem isSpecial_loc (hA : A.IsSpecial)
    (hW : ∀ {F G : SSet.{u}} (f : F ⟶ G), SSetW.IsWeakEquivalence f → SSetW.IsWeakEquivalence (L.map f))
    (hP : PreservesPiS L)
    (hZ : SSetW.IsWeakEquivalence (toZ L r (L.obj (fib r (FinPt.of 1) (zv _))) (zv (FinPt.of 1)) rfl)) :
    (loc r L).IsSpecial := by
  refine (isSpecial_loc_iff r L).2 fun n v => ?_
  by_cases hv : v = zv _
  · subst hv
    have := segFib_loc_zero_isIso L r n
    exact SSetW.isWeakEquivalence_of_isIso _
  · have hfac : ∀ j, SSetW.IsWeakEquivalence (factorMap L r (push (FinPt.proj n j) v)) := by
      intro j
      unfold factorMap
      split_ifs with h
      · have e : push (FinPt.proj n j) v = zv _ := h
        revert h
        rw [e]
        intro h
        exact hZ
      · exact SSetW.isWeakEquivalence_of_isIso _
    have hR : SSetW.IsWeakEquivalence (L.map (segFib r n v) ≫ piCmp L _ ≫ piMap _) :=
      (hW _ ((isSpecial_iff_segFib r).1 hA n v)).comp ((hP n _).comp (piMap_weak _ hfac))
    rw [← segFib_loc_eq L r n v hv] at hR
    refine TwoSidedGrothendieckInvariance.FixedObj.weak_of_conj (fibIso r L (FinPt.of n) v hv).symm (Iso.refl _) ?_ hR
    rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    change _ = (fibIso r L (FinPt.of n) v hv).inv ≫ (fibIso r L (FinPt.of n) v hv).hom ≫ _
    rw [Iso.inv_hom_id_assoc]

section Instances

open StableAdams.ConnectiveComplexKTheory.KGeom

variable {L₀ : SSet.{0} ⥤ SSet.{0}}

/-- **The componentwise localization of the unitary `KGeom` is special.** -/
theorem isSpecial_KLoc
    (hW : ∀ {F G : SSet.{0}} (f : F ⟶ G), SSetW.IsWeakEquivalence f → SSetW.IsWeakEquivalence (L₀.map f))
    (hP : PreservesPiS L₀)
    (hZ : SSetW.IsWeakEquivalence (toZ L₀ rankHom (L₀.obj (fib rankHom (FinPt.of 1) (zv _))) (zv (FinPt.of 1)) rfl)) :
    (KLoc L₀).IsSpecial :=
  isSpecial_loc L₀ rankHom KGeom_isSpecial hW hP hZ

end Instances

end StableAdams.AlgebraicPermutativeCategories.RankLocal
