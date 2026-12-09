module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Special
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness of a Γ-space over `𝒩` from its grading fibers

For a Γ-space over `𝒩` (`GradedGamma`), the Segal map `E(𝐧) → E(𝟏)ⁿ` is the coproduct, over the grade vectors
`I ∈ ℕⁿ`, of the **fiber Segal maps** `E_I(𝐧) → ∏ᵢ E_{Iᵢ}(𝟏)` (the products of the fiber actions of the
projections `pᵢ`), followed by an isomorphism:

* `piSSet`, `piSSetLift`: degreewise products of families of simplicial sets;
* `vcoord I i = pᵢ I` (`vcoord_apply`: its value is `I(i+1)`), `vec1_ext`;
* `fiberSegal G n I`, `segalReassemble G n` (an isomorphism, `isIso_segalReassemble`), and
  **`segalMap_factor`**: `segalMap = gradedSigmaIso ≫ ∐_I fiberSegal ≫ segalReassemble`;
* **`isSpecial_of_fiberSegal`**: if every fiber Segal map is a weak equivalence, the Γ-space is special.
-/

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.PointNerve

section products

/-- The degreewise product of a family of simplicial sets. -/
def piSSet {ι : Type} (F : ι → SSet.{u}) : SSet.{u} where
  obj K := ∀ i, (F i).obj K
  map θ := TypeCat.ofHom fun x i => (F i).map θ (x i)
  map_id K := ConcreteCategory.hom_ext _ _ fun x => funext fun i => by simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => funext fun i => by simp

/-- The map into a degreewise product. -/
def piSSetLift {ι : Type} {A : SSet.{u}} {F : ι → SSet.{u}} (f : ∀ i, A ⟶ F i) : A ⟶ piSSet F where
  app K := TypeCat.ofHom fun x i => (f i).app K x
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    NatTrans.naturality_apply (f i) θ x

end products

section vectors

/-- The `i`-th coordinate `pᵢ I ∈ ℕ¹` of a grade vector. -/
abbrev vcoord {n : ℕ} (I : Vec n) (i : Fin n) : Vec 1 := MonoidGamma.push (FinPt.proj n i) I

theorem vcoord_apply {n : ℕ} (I : Vec n) (i : Fin n) : (vcoord I i).1 1 = I.1 i.succ := by
  rw [MonoidGamma.push_apply_ne _ _ (by decide)]
  have : Finset.univ.filter (fun t : Fin (n + 1) => (FinPt.proj n i).toFun t = 1) = {i.succ} := by
    ext t
    by_cases h : t = i.succ
    · simp [h, FinPt.proj]
    · simp [h, FinPt.proj]
  rw [this, Finset.sum_singleton]

/-- Grade vectors of length one are determined by their value at `1`. -/
theorem vec1_ext {a b : Vec 1} (h : a.1 1 = b.1 1) : a = b := by
  apply Subtype.ext
  funext j
  match j with
  | ⟨0, _⟩ => exact a.2.trans b.2.symm
  | ⟨1, _⟩ => exact h

/-- Grade vectors of length `n` are determined by their coordinates. -/
theorem vec_ext_vcoord {n : ℕ} {I I' : Vec n} (h : ∀ i, vcoord I i = vcoord I' i) : I = I' := by
  apply Subtype.ext
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact I.2.trans I'.2.symm
  · rw [← vcoord_apply, ← vcoord_apply, h i]

end vectors

variable (G : GradedGamma.{u}) (n : ℕ)

/-- **The fiber Segal map** `E_I(𝐧) → ∏ᵢ E_{pᵢ I}(𝟏)`. -/
def fiberSegal (I : Vec n) : G.fiber n I ⟶ piSSet fun i : Fin n => G.fiber 1 (vcoord I i) :=
  piSSetLift fun i => G.fiberAct (FinPt.proj n i) I

/-- The reassembly `∐_I ∏ᵢ E_{pᵢ I}(𝟏) → E(𝟏)ⁿ`. -/
def segalReassemble :
    StableAdams.ArithmeticFractureSquare.SimplicialModel.sigmaSSet (fun I : ULift.{u} (Vec n) => piSSet fun i : Fin n => G.fiber 1 (vcoord I.down i)) ⟶
      SSetPow (PtSSet.toSSet.obj (G.E.obj.obj (FinPt.of 1))) n where
  app _ := TypeCat.ofHom fun p i => (p.2 i).1
  naturality _ _ _ := rfl

/-- **The Segal map is the coproduct of the fiber Segal maps**, up to the grading and reassembly isomorphisms. -/
theorem segalMap_factor :
    G.E.segalMap n = (gradedSigmaIso G n).hom ≫
      StableAdams.ArithmeticFractureSquare.SimplicialModel.sigmaSSetMap (fun I : ULift.{u} (Vec n) => fiberSegal G n I.down) ≫ segalReassemble G n :=
  rfl

theorem segalReassemble_bijective (K : SimplexCategoryᵒᵖ) : Function.Bijective ((segalReassemble G n).app K) := by
  constructor
  · rintro ⟨⟨I⟩, y⟩ ⟨⟨I'⟩, y'⟩ h
    have hv : ∀ i, (y i).1 = (y' i).1 := fun i => congrFun h i
    have hI : I = I' := vec_ext_vcoord fun i => (y i).2.symm.trans ((congrArg _ (hv i)).trans (y' i).2)
    subst hI
    have : y = y' := funext fun i => Subtype.ext (hv i)
    subst this
    rfl
  · intro z
    let I : Vec n := ⟨fun j => if h : j = 0 then 0 else (G.grade 1 K (z (j.pred h))).1 1, by simp⟩
    have hI : ∀ i, G.grade 1 K (z i) = vcoord I i := fun i => vec1_ext (by
      rw [vcoord_apply]
      simp [I, Fin.succ_ne_zero])
    exact ⟨⟨⟨I⟩, fun i => ⟨z i, hI i⟩⟩, rfl⟩

instance isIso_segalReassemble : IsIso (segalReassemble G n) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K => ?_
  exact (isIso_iff_bijective _).2 (segalReassemble_bijective G n K)

/-- **A Γ-space over `𝒩` whose fiber Segal maps are weak equivalences is special.** -/
theorem isSpecial_of_fiberSegal (h : ∀ (n : ℕ) (I : Vec n), SSetW.IsWeakEquivalence (fiberSegal G n I)) :
    G.E.IsSpecial := fun n => by
  have hs : SSetW.IsWeakEquivalence
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.sigmaSSetMap (fun I : ULift.{u} (Vec n) => fiberSegal G n I.down)) :=
    StableAdams.ArithmeticFractureSquare.SimplicialModel.isWeakEquivalence_sigmaSSetMap
      (fun I : ULift.{u} (Vec n) => fiberSegal G n I.down) (fun I => h n I.down)
  have h1 := SSetW.isWeakEquivalence_of_isIso (gradedSigmaIso G n).hom
  have h3 := SSetW.isWeakEquivalence_of_isIso (segalReassemble G n)
  rw [segalMap_factor]
  exact h1.comp (hs.comp h3)

end StableAdams.ArithmeticFractureSquare.PointNerve
