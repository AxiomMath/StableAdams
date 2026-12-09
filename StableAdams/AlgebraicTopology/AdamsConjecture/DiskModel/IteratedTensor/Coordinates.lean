module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.IteratedEquivariance
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.Coordinates
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.ConeProductFormula
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual `(𝒟, GL)` tensor in coordinates: minimum label, concatenated vector

The analytic tensor of `(𝒟, GL)` (`DModel.tX`, the cone product) on complement points:

* `labOfN`, `vOfN`, `valN`, **`ptD_complN`**: a complement coordinate of `Dⁿ_s` (any `n`) as a `PtD`
  labelled point (generalizing the rank-one `ptD_compl`);
* **`tXAn_D_ptD`**: the analytic tensor of two complement points is the `PtD` point with label
  `labelMin (label₁) (label₂)` and coordinate vector the concatenation (`PtD.prod`);
* **`DPtHomeo_tXAn`**: hence in the coordinates `DPtHomeo` the tensor is the affine (end) point
  `Fin.append v₁ v₂` when the minimum label is constantly one, and otherwise the mixed point with the minimum label and
  the punctured vector `Fin.append v₁ v₂`.

This is the min-radius disk tensor of the actual model, in the coordinates in which the block family is defined.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {s : SimplexCategory} {n : ℕ}

/-- The label of a complement coordinate of `Dⁿ_s`. -/
def labOfN (c : DCompl n s) : s ⟶ SimplexCategory.mk 1 := Sum.elim (fun _ => labelOne s) (fun p => p.1.1) c

/-- The coordinate morphism of a complement coordinate of `Dⁿ_s`. -/
def vOfN (c : DCompl n s) : SpecC ⟶ AffA SpecC n :=
  Sum.elim (fun a => ((affHomeo n).symm a).1)
    (fun p => ((StableAdams.AlgebraicPermutativeCategories.punctHomeo n).symm p.2).1 ≫ (puncturedOpens SpecC n).ι) c

/-- The coordinate vector of a complement coordinate of `Dⁿ_s`. -/
def valN (c : DCompl n s) : Fin n → ℂ := Sum.elim id (fun p => (p.2 : Fin n → ℂ)) c

theorem vOfN_pA (c : DCompl n s) : vOfN c ≫ pA SpecC n = 𝟙 SpecC := by
  rcases c with a | ⟨l, v⟩
  · exact ((affHomeo n).symm a).2
  · exact ((StableAdams.AlgebraicPermutativeCategories.punctHomeo n).symm v).2

theorem affHomeo_vOfN (c : DCompl n s) : affHomeo n ⟨vOfN c, vOfN_pA c⟩ = valN c := by
  rcases c with a | ⟨l, v⟩
  · change affHomeo n ((affHomeo n).symm a) = a
    rw [Homeomorph.apply_symm_apply]
  · change affHomeo n (Pt.map (punctStr n) (puncturedOpens SpecC n).ι rfl ((StableAdams.AlgebraicPermutativeCategories.punctHomeo n).symm v)) =
      (v : Fin n → ℂ)
    rw [← StableAdams.AlgebraicPermutativeCategories.punctHomeo_incl, Homeomorph.apply_symm_apply]

theorem labOfN_last (c : DCompl n s) : (labOfN c).toOrderHom (Fin.last _) = 1 := by
  rcases c with a | ⟨l, v⟩
  · rfl
  · obtain ⟨i, hi⟩ := l.2 1
    have hm := (l.1.toOrderHom).monotone (Fin.le_last i)
    change l.1.toOrderHom (Fin.last _) = 1
    have h2 : l.1.toOrderHom (Fin.last _) ≤ 1 := Fin.le_last _
    exact le_antisymm h2 (hi ▸ hm)

/-- **A complement coordinate of `Dⁿ_s` as a labelled point** (any rank). -/
theorem ptD_complN (c : DCompl n s) :
    PtD n s (labOfN c) (vOfN c) (((DComplCoordHomeo n s).symm c).1 ≫ coprod.inr) := by
  rcases c with a | ⟨l, v⟩
  · exact Or.inl ⟨labelOne_isConst1 s, rfl⟩
  · obtain ⟨h0, h1⟩ := (surjective_iff_mixed l.1).1 l.2
    refine Or.inr ⟨((StableAdams.AlgebraicPermutativeCategories.punctHomeo n).symm v).1, rfl, ?_⟩
    change _ = _ ≫ lab n l.1
    rw [lab_mixed n h0 h1]
    change (((StableAdams.AlgebraicPermutativeCategories.punctHomeo n).symm v).1 ≫ Sigma.ι (fun _ : Mixed s => AffU SpecC n)
      ((mixedEquivSurj s).symm l) ≫ coprod.inr) ≫ coprod.inr = _
    simp only [Category.assoc]
    rfl

variable {i j : ℕ}

/-- A complement point of `D^{k}_s` as an analytic point of `(𝒟, GL)`. -/
abbrev dPt (k : ℕ) (s : SimplexCategory) (c : DCompl (k + 1) s) : GradedPermCat.XP PDGL (k + 1) (op s) :=
  (show (Dover SpecC (k + 1)).ptSimp.obj (op s) from (DPtHomeo (k + 1) s).symm (Sum.inr c))

lemma vOfN_compat (c : DCompl i s) (c' : DCompl j s) :
    vOfN c ≫ pA SpecC i = vOfN c' ≫ pA SpecC j := by rw [vOfN_pA, vOfN_pA]

/-- The concatenated coordinate morphism. -/
abbrev vCat (c : DCompl i s) (c' : DCompl j s) : SpecC ⟶ AffA SpecC (i + j) :=
  pullback.lift (vOfN c) (vOfN c') (vOfN_compat c c') ≫ concatHom SpecC i j

lemma vCat_pA (c : DCompl i s) (c' : DCompl j s) : vCat c c' ≫ pA SpecC (i + j) = 𝟙 SpecC := by
  rw [Category.assoc, lift_concat_over, vOfN_pA]

/-- **The analytic `(𝒟, GL)` tensor of complement points is the cone product `PtD` point.** -/
theorem tXAn_D_ptD (c : DCompl (i + 1) s) (c' : DCompl (j + 1) s) :
    PtD ((i + 1) + (j + 1)) s (labelMin (labOfN c) (labOfN c')) (vCat c c')
      (tXAn (dPt i s c) (dPt j s c')).1 := by
  have h := PtD.prod (ptD_complN c) (ptD_complN c')
    (Eq.trans (show (((DComplCoordHomeo (i + 1) s).symm c).1 ≫ coprod.inr) ≫ splitStr (σD SpecC (i + 1) s) =
        𝟙 SpecC from (dPt i s c).2)
      (show 𝟙 SpecC = (((DComplCoordHomeo (j + 1) s).symm c').1 ≫ coprod.inr) ≫ splitStr (σD SpecC (j + 1) s) from
        (dPt j s c').2.symm))
  exact h.of_eq (by rfl)

lemma valN_vCat (c : DCompl i s) (c' : DCompl j s) :
    affHomeo (i + j) ⟨vCat c c', vCat_pA c c'⟩ = Fin.append (valN c) (valN c') := by
  funext k
  rw [StableAdams.ArithmeticFractureSquare.DiskSphere.ptCoord_val, cd_concat]
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k
  · rw [Fin.append_left, Fin.append_left, ← affHomeo_vOfN c, StableAdams.ArithmeticFractureSquare.DiskSphere.ptCoord_val]
  · rw [Fin.append_right, Fin.append_right, ← affHomeo_vOfN c', StableAdams.ArithmeticFractureSquare.DiskSphere.ptCoord_val]

lemma not_const0_labelMin (c : DCompl i s) (c' : DCompl j s) : ¬ IsConst0 (labelMin (labOfN c) (labOfN c')) := by
  intro h
  have h2 := h (Fin.last _)
  have e : (labelMin (labOfN c) (labOfN c')).toOrderHom (Fin.last _) = 1 :=
    (labelMinN_apply_eq_one 1 ![labOfN c, labOfN c'] (Fin.last _)).2 (fun k => by
      fin_cases k
      · exact labOfN_last c
      · exact labOfN_last c')
  rw [e] at h2
  exact absurd h2 (by decide)

/-- **The actual `(𝒟, GL)` tensor in the `DPtHomeo` coordinates**: minimum label, concatenated vector. -/
theorem DPtHomeo_tXAn (c : DCompl (i + 1) s) (c' : DCompl (j + 1) s) :
    (IsConst1 (labelMin (labOfN c) (labOfN c')) ∧
        DPtHomeo ((i + 1) + (j + 1)) s
          (show (Dover SpecC ((i + 1) + (j + 1))).ptSimp.obj (op s) from tXAn (dPt i s c) (dPt j s c')) =
          Sum.inr (Sum.inl (Fin.append (valN c) (valN c')))) ∨
      ∃ (l : SurjLab s) (v : ({0}ᶜ : Set (Fin ((i + 1) + (j + 1)) → ℂ))),
        l.1 = labelMin (labOfN c) (labOfN c') ∧ (v : Fin ((i + 1) + (j + 1)) → ℂ) = Fin.append (valN c) (valN c') ∧
          DPtHomeo ((i + 1) + (j + 1)) s
          (show (Dover SpecC ((i + 1) + (j + 1))).ptSimp.obj (op s) from tXAn (dPt i s c) (dPt j s c')) = Sum.inr (Sum.inr (l, v)) := by
  rcases DPtHomeo_of_ptD _ _ (vCat c c') (vCat_pA c c') (not_const0_labelMin c c') (tXAn_D_ptD c c') with
    ⟨h1, he⟩ | ⟨l, v, hl, hv, he⟩
  · exact Or.inl ⟨h1, by rw [he, valN_vCat]⟩
  · exact Or.inr ⟨l, v, hl, hv.trans (valN_vCat c c'), he⟩

end StableAdams.ArithmeticFractureSquare.Coherent
