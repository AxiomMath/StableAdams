module

public import StableAdams.AlgebraicTopology.Localization.Sphere.DegreeMap.SmashHomology
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology Set
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationDegree

variable (n : ℕ) [NeZero n] (X : CofSp) (q : ℤ)

abbrev sphereGroup := smashGroup X q (sT (TopCat.of (CubeSphere n)) (sphereBase n))
abbrev wedgeGroup := smashGroup X q (sT (TopCat.of (SphereWedge n)) (wedgeBase n))

theorem collapse_incl_same (j : Fin 2) (x : sphereGroup n X q) :
    smashMap X q (singMap (wedgeCollapse n j))
      (smashMap X q (singMap (wedgeIncl n j)) x) = x := by
  rw [← smashMap_comp, ← singMap_comp]
  have h : (⟨(wedgeCollapse n j).1.comp (wedgeIncl n j).1,
      (congrArg (wedgeCollapse n j).1 (wedgeIncl n j).2).trans (wedgeCollapse n j).2⟩ :
      PtMapSet (sphereBase n) (sphereBase n)) = ⟨ContinuousMap.id _, rfl⟩ :=
    Subtype.ext (ContinuousMap.ext (wedgeCollapse_incl_same n j))
  rw [h, singMap_id, smashMap_id]

theorem collapse_incl_other {j k : Fin 2} (hjk : k ≠ j) (x : sphereGroup n X q) :
    smashMap X q (singMap (wedgeCollapse n j))
      (smashMap X q (singMap (wedgeIncl n k)) x) = 0 := by
  rw [← smashMap_comp, ← singMap_comp]
  have h : (⟨(wedgeCollapse n j).1.comp (wedgeIncl n k).1,
      (congrArg (wedgeCollapse n j).1 (wedgeIncl n k).2).trans (wedgeCollapse n j).2⟩ :
      PtMapSet (sphereBase n) (sphereBase n)) = ⟨ContinuousMap.const _ _, rfl⟩ :=
    Subtype.ext (ContinuousMap.ext (wedgeCollapse_incl_other n hjk))
  erw [h, smashMap_const]

theorem collapse_sum (a : Fin 2 → sphereGroup n X q) (j : Fin 2) :
    smashMap X q (singMap (wedgeCollapse n j))
      (∑ k, smashMap X q (singMap (wedgeIncl n k)) (a k)) = a j := by
  rw [Fin.sum_univ_two, map_add]
  fin_cases j
  · exact (congrArg₂ (fun u v : sphereGroup n X q => u + v)
      (collapse_incl_same n X q 0 (a 0))
      (collapse_incl_other n X q (j := 0) (k := 1) (by decide) (a 1))).trans (add_zero _)
  · exact (congrArg₂ (fun u v : sphereGroup n X q => u + v)
      (collapse_incl_other n X q (j := 1) (k := 0) (by decide) (a 0))
      (collapse_incl_same n X q 1 (a 1))).trans (zero_add _)

theorem wedge_group_ext (a b : wedgeGroup n X q)
    (h : ∀ j, smashMap X q (singMap (wedgeCollapse n j)) a =
      smashMap X q (singMap (wedgeCollapse n j)) b) : a = b := by
  obtain ⟨a', ha⟩ := wedge_surjective n X q a
  obtain ⟨b', hb⟩ := wedge_surjective n X q b
  have he : ∀ j, a' j = b' j := fun j => by
    have hh := h j
    rw [← ha, ← hb, collapse_sum, collapse_sum] at hh
    exact hh
  rw [← ha, ← hb]
  simp_rw [he]

theorem collapse_pinch (c : Ioo (0 : ℝ) 1) (j : Fin 2) (x : sphereGroup n X q) :
    smashMap X q (singMap (wedgeCollapse n j))
      (smashMap X q (singMap (pinchAt n c)) x) = x := by
  let f : PtMapSet (sphereBase n) (sphereBase n) :=
    ⟨(wedgeCollapse n j).1.comp (pinchAt n c).1,
      (congrArg (wedgeCollapse n j).1 (pinchAt n c).2).trans (wedgeCollapse n j).2⟩
  have h := congrArg (fun φ => φ x)
    (smashMap_homotopic X q f ⟨ContinuousMap.id _, rfl⟩ (collapse_pinch_homotopic n c j))
  change smashMap X q (singMap
    ⟨(wedgeCollapse n j).1.comp (pinchAt n c).1, _⟩) x = _ at h
  rw [singMap_comp, smashMap_comp, singMap_id, smashMap_id] at h
  exact h

theorem pinch_diagonal (c : Ioo (0 : ℝ) 1) (x : sphereGroup n X q) :
    smashMap X q (singMap (pinchAt n c)) x =
      ∑ j, smashMap X q (singMap (wedgeIncl n j)) x := by
  apply wedge_group_ext n X q
  intro j
  rw [collapse_pinch, collapse_sum]

theorem fold_incl {Z : Type} [TopologicalSpace Z] {z : Z}
    (f : Fin 2 → PtMapSet (sphereBase n) z) (j : Fin 2) (x : sphereGroup n X q) :
    smashMap X q (singMap (wedgeFold n f))
      (smashMap X q (singMap (wedgeIncl n j)) x) =
        smashMap X q (singMap (f j)) x := by
  rw [← smashMap_comp, ← singMap_comp]
  congr 2

theorem concat_add {Z : Type} [TopologicalSpace Z] {z : Z}
    (c : Ioo (0 : ℝ) 1) (f g : PtMapSet (sphereBase n) z) (x : sphereGroup n X q) :
    smashMap X q (singMap (concatSphere n c f g)) x =
      smashMap X q (singMap f) x + smashMap X q (singMap g) x := by
  let a : Fin 2 → PtMapSet (sphereBase n) z := ![f, g]
  have hf : concatSphere n c f g =
      ⟨(wedgeFold n a).1.comp (pinchAt n c).1,
        (congrArg (wedgeFold n a).1 (pinchAt n c).2).trans (wedgeFold n a).2⟩ :=
    Subtype.ext (fold_pinch n c a).symm
  rw [hf, singMap_comp, smashMap_comp, pinch_diagonal, map_sum]
  simp_rw [fold_incl]
  exact Fin.sum_univ_two _

theorem pinch_nat_smul (s : ℕ) (x : sphereGroup n X q) :
    smashMap X q (singMap (pinchFold n (s : ℤ))) x = s • x := by
  induction s using Nat.twoStepInduction with
  | zero =>
    have h0 : pinchFold n (0 : ℤ) =
        (⟨ContinuousMap.const _ _, rfl⟩ : PtMapSet (sphereBase n) (sphereBase n)) := by
      apply Subtype.ext
      ext y
      induction y using Quot.ind with
      | mk t => rfl
    erw [h0, smashMap_const, zero_smul]
  | one =>
    have h1 : pinchFold n (1 : ℤ) =
        (⟨ContinuousMap.id _, rfl⟩ : PtMapSet (sphereBase n) (sphereBase n)) := by
      apply Subtype.ext
      ext y
      induction y using Quot.ind with
      | mk t => rfl
    erw [h1, singMap_id, smashMap_id, one_smul]
  | more s _ ih =>
    have he : pinchFold n ((s + 2 : ℕ) : ℤ) =
        concatSphere n (pinchSplit s) (pinchFold n ((s + 1 : ℕ) : ℤ))
          ⟨ContinuousMap.id _, rfl⟩ := by
      apply Subtype.ext
      ext y
      induction y using Quot.ind with
      | mk t => rfl
    rw [he, concat_add, ih, singMap_id, smashMap_id]
    exact (succ_nsmul x (s + 1)).symm

end StableAdams.LocalizedTwoSphere.LocalizationDegree
