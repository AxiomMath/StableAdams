module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.Coordinates
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.SmashHomotopy
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLActionOnMappingCone
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.ExtremeDecompositions
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized `h_D` of the actual `(𝒟, GL)` tensor: the min-radius normalization of the concatenated cone vectors

* `tXAn_D_base_left/right`: the analytic `(𝒟, GL)` tensor is the basepoint as soon as one factor is;
* `radC`, `ptMC`, `xrMC_dPt`, `rad_ptMC`, `cvec`, `cvec_ptMC`: a complement point placed by `t` in the
  mapping-cone coordinate `xrMC`, its radius `τ(label)(t)` and its cone vector `rad • h = v`;
* `tensorSph`: the min-radius normalization `(x, y) ↦ min(r_x, r_y)⁻¹ • (cvec x ‖ cvec y)` (`∞` if a radius vanishes);
* **`dXr_tXR`**: for all `X ∈ |D^{i+1}(ℂ)^{an}|`, `Y ∈ |D^{j+1}(ℂ)^{an}|`,
  `h_D (X ⊗ Y) = tensorSph (xrMC X) (xrMC Y)` — the actual realized tensor followed by `h_D` is the common-minimum
  normalization of the concatenated cone vectors, on all points (tips, ends, interior).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {s : SimplexCategory} {i j n : ℕ}

/-- A coordinate point of `D^{k+1}_s` as an analytic point of `(𝒟, GL)`. -/
abbrev dPtG (k : ℕ) (s : SimplexCategory) (p : DCoord (k + 1) s) : GradedPermCat.XP PDGL (k + 1) (op s) :=
  (show (Dover SpecC (k + 1)).ptSimp.obj (op s) from (DPtHomeo (k + 1) s).symm p)

/-- An analytic point of `(𝒟, GL)` as a point of `D^{k+1}_s`. -/
abbrev asD {k : ℕ} {s : SimplexCategory} (z : GradedPermCat.XP PDGL (k + 1) (op s)) :
    (Dover SpecC (k + 1)).ptSimp.obj (op s) := z

lemma ptCompat (x : GradedPermCat.XP PDGL (i + 1) (op s)) (y : GradedPermCat.XP PDGL (j + 1) (op s)) :
    x.1 ≫ splitStr (σD SpecC (i + 1) s) = y.1 ≫ splitStr (σD SpecC (j + 1) s) :=
  Eq.trans (show x.1 ≫ splitStr (σD SpecC (i + 1) s) = 𝟙 SpecC from x.2)
    (show 𝟙 SpecC = y.1 ≫ splitStr (σD SpecC (j + 1) s) from y.2.symm)

lemma DConeHomeo_eq (w : (Dover SpecC n).ptSimp.obj (op s)) :
    DConeHomeo n s w = Sum.map id (Sum.map id (Prod.map (StableAdams.AlgebraicPermutativeCategories.labHomeo s) id)) (DPtHomeo n s w) := by
  rw [DConeHomeo, Homeomorph.trans_apply]
  rcases DPtHomeo n s w with _ | _ | _ <;> rfl

/-- The basepoint of `D^{k+1}_s` as an analytic point of `(𝒟, GL)`. -/
abbrev dBase (k : ℕ) (s : SimplexCategory) : GradedPermCat.XP PDGL (k + 1) (op s) :=
  (show (Dover SpecC (k + 1)).ptSimp.obj (op s) from (DPtHomeo (k + 1) s).symm (Sum.inl ()))

theorem tXAn_D_base_left (y : GradedPermCat.XP PDGL (j + 1) (op s)) :
    DPtHomeo ((i + 1) + (j + 1)) s
      (show (Dover SpecC ((i + 1) + (j + 1))).ptSimp.obj (op s) from tXAn (dBase i s) y) = Sum.inl () := by
  rw [← Homeomorph.eq_symm_apply]
  apply Subtype.ext
  rw [DPt_base_val]
  exact (lift_smashQ_of_left_assoc (dBase i s).1 y.1 (ptCompat _ _) (𝟙 SpecC)
    (by rw [Category.id_comp]; exact DPt_base_val) (coneProdApp s)).trans (by rw [Category.id_comp]; exact inl_coneProdApp _)

theorem tXAn_D_base_right (x : GradedPermCat.XP PDGL (i + 1) (op s)) :
    DPtHomeo ((i + 1) + (j + 1)) s
      (show (Dover SpecC ((i + 1) + (j + 1))).ptSimp.obj (op s) from tXAn x (dBase j s)) = Sum.inl () := by
  rw [← Homeomorph.eq_symm_apply]
  apply Subtype.ext
  rw [DPt_base_val]
  exact (lift_smashQ_of_right_assoc x.1 (dBase j s).1 (ptCompat _ _) (𝟙 SpecC)
    (by rw [Category.id_comp]; exact DPt_base_val) (coneProdApp s)).trans (by rw [Category.id_comp]; exact inl_coneProdApp _)

/-! ### Single complement points in the mapping-cone coordinate -/

/-- The radius `τ(label)(t)` of a complement point. -/
def radC (c : DCompl n s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : I := StableAdams.SimplicialSpaceRealization.tau (labOfN c) t

/-- The cone point of a complement point placed by `t`. -/
def ptMC (c : DCompl n s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : StableAdams.SimplicialSpaceRealization.MCone (punctIncl n) :=
  StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl n) s
    (Sum.inr (Sum.map id (Prod.map (StableAdams.AlgebraicPermutativeCategories.labHomeo s) id) c), t)

theorem DConeHomeo_inr (c : DCompl n s) :
    DConeHomeo n s ((DPtHomeo n s).symm (Sum.inr c)) = Sum.inr (Sum.map id (Prod.map (StableAdams.AlgebraicPermutativeCategories.labHomeo s) id) c) := by
  rw [DConeHomeo, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  rcases c with a | ⟨l, v⟩ <;> rfl

theorem xrMC_dPt (c : DCompl (i + 1) s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    xrMC i (dglBlock.mkR s (dPtG i s (Sum.inr c)) t) = ptMC c t := by
  rw [xrMC_mkR]
  exact congrArg (fun z => StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl (i + 1)) s (z, t)) (DConeHomeo_inr c)

theorem rad_ptMC (c : DCompl n s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : rad (n := n) (ptMC c t) = radC c t := by
  rcases c with a | ⟨l, v⟩
  · exact (tau_lab1 t).symm
  · rfl

/-- The cone vector `rad • h` of a cone point. -/
def cvec (x : StableAdams.SimplicialSpaceRealization.MCone (iota n)) : Fin n → ℂ := (((rad x : ℝ)) : ℂ) • finPt (coneSph x)

theorem cvec_ptMC (c : DCompl n s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) (h : (radC c t : ℝ) ≠ 0) :
    cvec (ptMC c t) = valN c := by
  unfold cvec
  rw [rad_ptMC]
  rcases c with a | ⟨l, v⟩
  · have h1 : (radC (Sum.inl a : DCompl n s) t : ℝ) = 1 := by
      show ((StableAdams.SimplicialSpaceRealization.tau (labelOne s) t : I) : ℝ) = 1
      rw [show labelOne s = lab1 s from rfl, tau_lab1]; rfl
    rw [h1]
    show ((1 : ℝ) : ℂ) • finPt ((a : V n) : OnePoint (V n)) = a
    rw [finPt_coe, Complex.ofReal_one, one_smul]
  · have hτ : ((StableAdams.SimplicialSpaceRealization.tau l.1 t : I) : ℝ) ≠ 0 := h
    show (((StableAdams.SimplicialSpaceRealization.tau l.1 t : I) : ℝ) : ℂ) • finPt (hU (n := n) (v, StableAdams.SimplicialSpaceRealization.tau l.1 t)) = (v : Fin n → ℂ)
    rw [show hU (n := n) (v, StableAdams.SimplicialSpaceRealization.tau l.1 t) =
        ↑((((StableAdams.SimplicialSpaceRealization.tau l.1 t : I) : ℝ)⁻¹ : ℂ) • (v : V n)) from ite_eq_right_iff.2 fun h' => absurd h' hτ,
      finPt_coe, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hτ), one_smul]

/-! ### The min-radius normalization -/

open Classical in
/-- **The min-radius normalization of two cone points**. -/
def tensorSph (x : StableAdams.SimplicialSpaceRealization.MCone (iota (i + 1))) (y : StableAdams.SimplicialSpaceRealization.MCone (iota (j + 1))) :
    OnePoint (Fin ((i + 1) + (j + 1)) → ℂ) :=
  if (rad x : ℝ) = 0 ∨ (rad y : ℝ) = 0 then OnePoint.infty
  else ↑((((min (rad x : ℝ) (rad y : ℝ))⁻¹ : ℝ) : ℂ) • Fin.append (cvec x) (cvec y))

lemma tau_const1 {c : s ⟶ SimplexCategory.mk 1} (h : IsConst1 c) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    StableAdams.SimplicialSpaceRealization.tau c t = 1 := by
  have e : c = lab1 s := label_ext fun r => by
    constructor
    · intro _; rfl
    · intro _; exact h r
  rw [e, tau_lab1]

/-- **The realized `h_D` of the actual `(𝒟, GL)` tensor is the min-radius normalization**, on all points. -/
theorem dXr_tXR (X : dglBlock.Xr (i + 1)) (Y : dglBlock.Xr (j + 1)) :
    dXr (i + 1 + j) (dglBlock.tXR (i + 1) (j + 1) X Y) = tensorSph (xrMC i X) (xrMC j Y) := by
  obtain ⟨s, t, x, y, rfl, rfl⟩ := BlockPres.common2 (B := dglBlock) X Y
  rw [BlockPres.tXR_mk, dXr_eq_coneSph_xrMC]
  obtain ⟨p, rfl⟩ : ∃ p, x = dPtG i s p := ⟨DPtHomeo (i + 1) s x, ((DPtHomeo (i + 1) s).symm_apply_apply x).symm⟩
  obtain ⟨q, rfl⟩ : ∃ q, y = dPtG j s q := ⟨DPtHomeo (j + 1) s y, ((DPtHomeo (j + 1) s).symm_apply_apply y).symm⟩
  have hbase : ∀ (z : GradedPermCat.XP PDGL ((i + 1) + (j + 1)) (op s)),
      DPtHomeo ((i + 1) + (j + 1)) s (asD (k := i + 1 + j) z) = Sum.inl () →
        coneSph (n := i + 1 + j + 1) (xrMC (i + 1 + j) (dglBlock.mkR s z t)) = OnePoint.infty := fun z hz => by
    rw [xrMC_mkR]
    have e : DConeHomeo (i + 1 + j + 1) s (asD (k := i + 1 + j) z) = Sum.inl () := by
      rw [DConeHomeo_eq]; erw [hz]; rfl
    erw [e]
    rfl
  have hb0 : ∀ {k : ℕ}, (rad (n := k + 1) (xrMC k (dglBlock.mkR s (dPtG k s (Sum.inl ())) t)) : ℝ) = 0 :=
    fun {k} => by
      rw [xrMC_mkR]
      have e : DConeHomeo (k + 1) s (asD (dPtG k s (Sum.inl ()))) = Sum.inl () := by
        rw [DConeHomeo_eq, Homeomorph.apply_symm_apply]; rfl
      erw [e]
      rfl
  rcases p with ⟨⟩ | c
  · rw [hbase _ (tXAn_D_base_left (i := i) _)]; unfold tensorSph; simp only [hb0, true_or, ↓reduceIte]
  rcases q with ⟨⟩ | c'
  · rw [hbase _ (tXAn_D_base_right (j := j) _)]; unfold tensorSph; simp only [hb0, or_true, ↓reduceIte]
  rw [xrMC_dPt (i := i) c t, xrMC_dPt (i := j) c' t]; unfold tensorSph; rw [rad_ptMC, rad_ptMC]
  have hmin : StableAdams.SimplicialSpaceRealization.tau (labelMin (labOfN c) (labOfN c')) t = min (radC c t) (radC c' t) :=
    tau_labelMin _ _ t
  have hT : coneSph (n := i + 1 + j + 1) (xrMC (i + 1 + j) (dglBlock.mkR s (tXAn (P := PDGL) (i := i + 1) (j := j + 1) (dPt i s c) (dPt j s c')) t)) =
      coneSph (n := i + 1 + j + 1) (StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl _) s
        (Sum.map id (Sum.map id (Prod.map (StableAdams.AlgebraicPermutativeCategories.labHomeo s) id))
          (DPtHomeo ((i + 1) + (j + 1)) s (asD (k := i + 1 + j) (tXAn (P := PDGL) (i := i + 1) (j := j + 1) (dPt i s c) (dPt j s c')))), t)) := by
    rw [xrMC_mkR]
    exact congrArg (fun z => coneSph (n := i + 1 + j + 1) (StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl _) s (z, t)))
      (DConeHomeo_eq (asD (k := i + 1 + j) _))
  change coneSph (n := i + 1 + j + 1) (xrMC (i + 1 + j) (dglBlock.mkR s (tXAn (P := PDGL) (i := i + 1) (j := j + 1) (dPt i s c) (dPt j s c')) t)) = _
  rw [hT]
  rcases DPtHomeo_tXAn c c' with ⟨h1, he⟩ | ⟨l, v, hl, hv, he⟩
  · have h1' : min (radC c t) (radC c' t) = 1 := by rw [← hmin, tau_const1 h1]
    have hc1 : radC c t = 1 := le_antisymm (radC c t).2.2 (h1' ▸ min_le_left _ _)
    have hc2 : radC c' t = 1 := le_antisymm (radC c' t).2.2 (h1' ▸ min_le_right _ _)
    have hne : ¬ ((radC c t : ℝ) = 0 ∨ (radC c' t : ℝ) = 0) := by
      rw [hc1, hc2]; simp
    simp only [hne, ↓reduceIte]
    rw [cvec_ptMC c t (by rw [hc1]; simp), cvec_ptMC c' t (by rw [hc2]; simp), hc1, hc2]
    erw [he]
    show ((Fin.append (valN c) (valN c') : Fin ((i + 1) + (j + 1)) → ℂ) : OnePoint (Fin ((i + 1) + (j + 1)) → ℂ)) = _
    simp
  · erw [he]
    show hU (n := i + 1 + j + 1) (v, StableAdams.SimplicialSpaceRealization.tau l.1 t) = _
    rw [hl, hmin]
    by_cases hz : (radC c t : ℝ) = 0 ∨ (radC c' t : ℝ) = 0
    · simp only [hz, ↓reduceIte]
      have : ((min (radC c t) (radC c' t) : I) : ℝ) = 0 := by
        rcases hz with hz | hz
        · exact le_antisymm (by rw [← hz]; exact min_le_left _ _) (min (radC c t) (radC c' t)).2.1
        · exact le_antisymm (by rw [← hz]; exact min_le_right _ _) (min (radC c t) (radC c' t)).2.1
      exact ite_eq_left_iff.2 fun h' => absurd this h'
    · simp only [hz, ↓reduceIte]
      push Not at hz
      have hm : ((min (radC c t) (radC c' t) : I) : ℝ) ≠ 0 := by
        rw [show ((min (radC c t) (radC c' t) : I) : ℝ) = min (radC c t : ℝ) (radC c' t : ℝ) from rfl]
        rcases min_choice (radC c t : ℝ) (radC c' t : ℝ) with h | h <;> rw [h]
        · exact hz.1
        · exact hz.2
      rw [show hU (n := i + 1 + j + 1) (v, min (radC c t) (radC c' t)) =
          ↑((((min (radC c t) (radC c' t) : I) : ℝ)⁻¹ : ℂ) • (v : V (i + 1 + j + 1))) from ite_eq_right_iff.2 fun h' => absurd h' hm,
        cvec_ptMC c t hz.1, cvec_ptMC c' t hz.2, hv, Complex.ofReal_inv]
      rfl

end StableAdams.ArithmeticFractureSquare.Coherent
