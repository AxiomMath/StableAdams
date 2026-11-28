module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.GLAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.Functoriality
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ZigzagToDGL
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal iterated cone product `τ̃ : E^{m+1} → D^{m+1}` in coordinates

* `tau_labelMin`, **`tau_labelMinN`**: the interval coordinate of the minimum of labels is the minimum of the interval
  coordinates (`1`-sets of labels `[s] → [1]` are nested up-sets);
* `eLab`, `eVec`, `PtD_eCoord`: the factors of `E^{m+1}_s` (complement coordinates of `D^1_s`) as `PtD` data;
* **`iterTau_DPtHomeo`**: on the analytic tuple point `y` of `E^{m+1}_s`, the actual `sphereTauHom`
  (`iterTau`, through `iterTau_pt`) has `DPtHomeo` coordinates `tauCoord y`: the end with the concatenated
  vector when every factor is at its end, otherwise the label `min_j c_j` with the concatenated vector;
* **`dSph_tau_mk`**: hence the realized `h_D ∘ τ̃` on a generator `(y, t)` is `μ⁻¹ · (y_1, …, y_{m+1})` with
  `μ = min_j τ_j(t)` (`∞` when `μ = 0`).
-/

open Topology StableAdams.ArithmeticFractureSquare.CompactTest
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories unitInterval GradedPermCat SplitSimplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {s : SimplexCategory}

lemma label_up {a : s ⟶ SimplexCategory.mk 1} {i j : Fin (s.len + 1)} (hij : i ≤ j)
    (hi : a.toOrderHom i = 1) : a.toOrderHom j = 1 := by
  have h : a.toOrderHom i ≤ a.toOrderHom j := a.toOrderHom.monotone hij
  rw [hi] at h
  exact le_antisymm (Fin.le_last _) h

/-- The `1`-sets of two labels are nested. -/
lemma label_nested (a b : s ⟶ SimplexCategory.mk 1) :
    (∀ i, a.toOrderHom i = 1 → b.toOrderHom i = 1) ∨ (∀ i, b.toOrderHom i = 1 → a.toOrderHom i = 1) := by
  by_contra h
  push Not at h
  obtain ⟨⟨i, hai, hbi⟩, ⟨j, hbj, haj⟩⟩ := h
  rcases le_total i j with hij | hji
  · exact haj (label_up hij hai)
  · exact hbi (label_up hji hbj)

lemma massI_mono {t : StableAdams.SimplicialSpaceRealization.Δ.{0} s} {S T : Finset (Fin (s.len + 1))} (h : S ⊆ T) :
    (StableAdams.SimplicialSpaceRealization.massI t S : ℝ) ≤ StableAdams.SimplicialSpaceRealization.massI t T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => StableAdams.SimplicialSpaceRealization.coord_nonneg t i

lemma tau_le_of_sub {a b : s ⟶ SimplexCategory.mk 1} (h : ∀ i, a.toOrderHom i = 1 → b.toOrderHom i = 1)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : StableAdams.SimplicialSpaceRealization.tau a t ≤ StableAdams.SimplicialSpaceRealization.tau b t :=
  massI_mono fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h i hi

lemma labelMin_of_sub {a b : s ⟶ SimplexCategory.mk 1} (h : ∀ i, a.toOrderHom i = 1 → b.toOrderHom i = 1) :
    labelMin a b = a :=
  label_ext fun r => by
    rw [labelMin_apply, fin2_min_eq_one]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', h r h'⟩⟩

/-- **The interval coordinate of the minimum of two labels is the minimum of the interval coordinates.** -/
theorem tau_labelMin (a b : s ⟶ SimplexCategory.mk 1) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    StableAdams.SimplicialSpaceRealization.tau (labelMin a b) t = min (StableAdams.SimplicialSpaceRealization.tau a t) (StableAdams.SimplicialSpaceRealization.tau b t) := by
  rcases label_nested a b with h | h
  · rw [labelMin_of_sub h, min_eq_left (tau_le_of_sub h t)]
  · have e : labelMin a b = labelMin b a := label_ext fun r => by
      rw [labelMin_apply, labelMin_apply, fin2_min_eq_one, fin2_min_eq_one, and_comm]
    rw [e, labelMin_of_sub h, min_eq_right (tau_le_of_sub h t)]

/-- **The interval coordinate of `labelMinN` is the minimum over the factors.** -/
theorem tau_labelMinN : ∀ (m : ℕ) (c : Fin (m + 1) → (s ⟶ SimplexCategory.mk 1)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s),
    StableAdams.SimplicialSpaceRealization.tau (labelMinN m c) t = Finset.univ.inf' Finset.univ_nonempty fun j => StableAdams.SimplicialSpaceRealization.tau (c j) t
  | 0, c, t => by simp [labelMinN]
  | m + 1, c, t => by
    rw [labelMinN, tau_labelMin, tau_labelMinN m]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun j _ => ?_
      induction j using Fin.lastCases with
      | last => exact min_le_right _ _
      | cast i => exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    · exact le_min (Finset.le_inf' _ _ fun i _ => Finset.inf'_le _ (Finset.mem_univ _))
        (Finset.inf'_le _ (Finset.mem_univ _))


/-! ### The factors of `E^{m+1}` in coordinates -/

/-- The constant-one label. -/
def lab1 (s : SimplexCategory) : s ⟶ SimplexCategory.mk 1 :=
  SimplexCategory.Hom.mk (OrderHom.const _ 1)

lemma isConst1_lab1 : IsConst1 (lab1 s) := fun _ => rfl

/-- The label of a complement coordinate of `D^1_s`: constant one at the end, the given label otherwise. -/
def eLab : DCompl 1 s → (s ⟶ SimplexCategory.mk 1)
  | .inl _ => lab1 s
  | .inr (l, _) => l.1

/-- The complex coordinate of a complement coordinate of `D^1_s`. -/
def eVec : DCompl 1 s → ℂ
  | .inl a => a 0
  | .inr (_, v) => (v : Fin 1 → ℂ) 0

/-- The affine coordinate morphism of a complement coordinate. -/
def eV : DCompl 1 s → (SpecC ⟶ AffA SpecC 1)
  | .inl a => ((affHomeo 1).symm a).1
  | .inr (_, v) => ((punctHomeo 1).symm v).1 ≫ (puncturedOpens SpecC 1).ι

lemma PtD_eCoord (y : DCompl 1 s) : PtD 1 s (eLab y) (eV y) ((DPtHomeo 1 s).symm (.inr y)).1 := by
  rcases y with a | ⟨l, v⟩
  · exact Or.inl ⟨isConst1_lab1, DPt_end_val a⟩
  · exact Or.inr ⟨((punctHomeo 1).symm v).1, rfl, DPt_mixed_val l v⟩

lemma ptCoord_val {n : ℕ} (W : SpecC ⟶ AffA SpecC n) (hW : W ≫ affStr n = 𝟙 _) (k : Fin n) :
    affHomeo n ⟨W, hW⟩ k = (Scheme.ΓSpecIso (.of ℂ)).hom (cd W k) := by
  rw [affHomeo, affPtCoordHomeomorph_apply]; rfl

lemma eV_str (y : DCompl 1 s) : eV y ≫ affStr 1 = 𝟙 _ := by
  rcases y with a | ⟨l, v⟩
  · exact ((affHomeo 1).symm a).2
  · exact (Category.assoc _ _ _).trans ((punctHomeo 1).symm v).2

lemma eVec_cd (y : DCompl 1 s) : (Scheme.ΓSpecIso (.of ℂ)).hom (cd (eV y) 0) = eVec y := by
  rw [← ptCoord_val _ (eV_str y)]
  rcases y with a | ⟨l, v⟩
  · show affHomeo 1 ((affHomeo 1).symm a) 0 = a 0
    rw [Homeomorph.apply_symm_apply]
  · have h := punctHomeo_incl 1 ((punctHomeo 1).symm v)
    rw [Homeomorph.apply_symm_apply] at h
    show _ = ((v : Fin 1 → ℂ)) 0
    rw [h]
    rfl

/-! ### The iterated cone product in coordinates -/

variable {m : ℕ}

lemma eLab_last (y : DCompl 1 s) : (eLab y).toOrderHom (Fin.last _) = 1 := by
  rcases y with a | ⟨l, v⟩
  · rfl
  · obtain ⟨i, hi⟩ := l.2 1
    exact label_up (Fin.le_last i) hi

lemma labelMinN_last (y : Fin (m + 1) → DCompl 1 s) :
    (labelMinN m (fun j => eLab (y j))).toOrderHom (Fin.last _) = 1 :=
  (labelMinN_apply_eq_one m _ _).2 fun j => eLab_last (y j)

lemma not_const0_labelMinN (y : Fin (m + 1) → DCompl 1 s) : ¬ IsConst0 (labelMinN m (fun j => eLab (y j))) :=
  fun h => absurd ((h (Fin.last _)).symm.trans (labelMinN_last y)) (by decide)

lemma exists_mixed (y : Fin (m + 1) → DCompl 1 s) (h : ¬ IsConst1 (labelMinN m (fun j => eLab (y j)))) :
    ∃ k l v, y k = .inr (l, v) := by
  by_contra hc
  push Not at hc
  apply h
  intro r
  refine (labelMinN_apply_eq_one m _ r).2 fun j => ?_
  rcases hy : y j with a | ⟨l, v⟩
  · rfl
  · exact absurd hy (hc j l v)

/-- The concatenated coordinate vector. -/
def tauVec (y : Fin (m + 1) → DCompl 1 s) : Fin (m + 1) → ℂ := fun k => eVec (y k)

lemma tauVec_ne (y : Fin (m + 1) → DCompl 1 s) (h : ¬ IsConst1 (labelMinN m (fun j => eLab (y j)))) :
    tauVec y ∈ ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := by
  obtain ⟨k, l, v, hk⟩ := exists_mixed y h
  intro h0
  have h1 : tauVec y k = 0 := congrFun h0 k
  rw [tauVec, hk] at h1
  apply v.2
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact h1

/-- **The coordinates of `τ̃(y)`**: the end with the concatenated vector if every factor is at its end, otherwise the
minimum label with the concatenated vector. -/
def tauCoord (y : Fin (m + 1) → DCompl 1 s) : DCoord (m + 1) s := by
  classical
  exact if h : IsConst1 (labelMinN m (fun j => eLab (y j))) then .inr (.inl (tauVec y))
    else .inr (.inr (⟨labelMinN m (fun j => eLab (y j)),
      (surjective_iff_mixed _).2 ⟨not_const0_labelMinN y, h⟩⟩, ⟨tauVec y, tauVec_ne y h⟩))

/-- The complement factors of the tuple point, as `T`-points of `D^1_s`. -/
lemma tuple_factor (y : Fin (m + 1) → DCompl 1 s) (j : Fin (m + 1)) :
    liftN (𝟙 SpecC) m (fun j => ((DComplCoordHomeo 1 s).symm (y j)).1) (fun j => ((DComplCoordHomeo 1 s).symm (y j)).2) ≫
        (sphereSplitD SpecC 1).prj s m j ≫ coprod.inr =
      ((DPtHomeo 1 s).symm (.inr (y j))).1 := by
  rw [← Category.assoc, liftN_prj, DPtHomeo_symm_inr, splitPtHomeomorph_inr]

/-- **The iterated cone product `τ̃` on analytic points, in coordinates**: on the complement tuple `y` of
`E^{m+1}_s`, `τ̃(y)` has the coordinates `tauCoord y` (minimum label, concatenated vector). -/
theorem iterTau_DPtHomeo (y : Fin (m + 1) → DCompl 1 s) :
    DPtHomeo (m + 1) s (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from
      fXAn (sphereTauHom SpecC) (show PEN.XP (m + 1) (op s) from (EPowHomeo s m).symm (.inr y))) = tauCoord y := by
  set xx := liftN (𝟙 SpecC) m (fun j => ((DComplCoordHomeo 1 s).symm (y j)).1)
    (fun j => ((DComplCoordHomeo 1 s).symm (y j)).2) with hxx
  have hp : ((EPowHomeo s m).symm (.inr y)).1 = xx ≫ coprod.inr := by
    rw [EPowHomeo_symm_inr]; exact (SplitSimplicial.powPtCoord_symm_tuple _ _ _ _)
  obtain ⟨W, hW, hcd, hPtD⟩ := iterTau_pt m xx (fun j => eLab (y j)) (fun j => eV (y j))
    (fun j => PtD.of_eq (PtD_eCoord (y j)) (tuple_factor y j).symm)
  have hWs : W ≫ affStr (m + 1) = 𝟙 _ := hW.trans (liftN_p _ _ _)
  have hWv : affHomeo (m + 1) ⟨W, hWs⟩ = tauVec y := by
    funext k
    rw [ptCoord_val, hcd k, eVec_cd]
    rfl
  rw [← (DPtHomeo (m + 1) s).apply_symm_apply (tauCoord y)]
  congr 1
  apply Subtype.ext
  show ((EPowHomeo s m).symm (.inr y)).1 ≫ ((iterTau SpecC m).app s).hom = _
  have hp' : ((EPowHomeo s m).symm (.inr y)).1 ≫ ((iterTau SpecC m).app s).hom =
      xx ≫ coprod.inr ≫ ((iterTau SpecC m).app s).hom := by
    rw [← Category.assoc]; exact congrArg (· ≫ ((iterTau SpecC m).app s).hom) hp
  refine hp'.trans ?_
  unfold tauCoord
  split_ifs with h
  · rw [DPt_end_val]
    have e : ((affHomeo (m + 1)).symm (tauVec y)).1 = W := by
      rw [← hWv, Homeomorph.symm_apply_apply]
    rw [e]
    rcases hPtD with ⟨_, e'⟩ | ⟨X, hX, e'⟩
    · exact e'
    · refine e'.trans ?_
      rw [KU, lab_const1 _ h, ← Category.assoc, hX]; rfl
  · rw [DPt_mixed_val]
    rcases hPtD with ⟨h1, _⟩ | ⟨X, hX, e'⟩
    · exact absurd h1 h
    · refine e'.trans ?_
      have hXs : X ≫ punctStr (m + 1) = 𝟙 _ := by
        rw [punctStr, ← Category.assoc, hX]; exact hWs
      have e : ((punctHomeo (m + 1)).symm ⟨tauVec y, tauVec_ne y h⟩).1 = X := by
        have : punctHomeo (m + 1) ⟨X, hXs⟩ = ⟨tauVec y, tauVec_ne y h⟩ := by
          apply Subtype.ext
          rw [punctHomeo_incl]
          refine Eq.trans ?_ hWv
          congr 1
          exact Subtype.ext hX
        rw [← this, Homeomorph.symm_apply_apply]
      rw [e]

/-! ### The realized `h_D ∘ τ̃` on generators -/

lemma tau_lab1 (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : StableAdams.SimplicialSpaceRealization.tau (lab1 s) t = 1 := by
  apply Subtype.ext
  show ∑ i ∈ Finset.univ.filter (fun i => (lab1 s).toOrderHom i = 1), StableAdams.SimplicialSpaceRealization.coord t i = 1
  rw [show (Finset.univ.filter fun i => (lab1 s).toOrderHom i = 1) = Finset.univ from
    Finset.filter_true_of_mem fun i _ => rfl]
  exact StableAdams.SimplicialSpaceRealization.sum_coord t

/-- The common interval coordinate `μ = min_j τ_j` of the factors. -/
def muE (y : Fin (m + 1) → DCompl 1 s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : I :=
  Finset.univ.inf' Finset.univ_nonempty fun j => StableAdams.SimplicialSpaceRealization.tau (eLab (y j)) t

/-- **The realized `h_D ∘ τ̃` on a generator**: `(y, t) ↦ μ⁻¹ · (y_1, …, y_{m+1})` (`∞` when `μ = 0`). -/
theorem dSph_tau_mk (y : Fin (m + 1) → DCompl 1 s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    dSph (m + 1) (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s
      (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from
        fXAn (sphereTauHom SpecC) (show PEN.XP (m + 1) (op s) from (EPowHomeo s m).symm (.inr y))) t)) =
      if (muE y t : ℝ) = 0 then OnePoint.infty else ((((muE y t : ℝ)⁻¹ : ℂ) • tauVec y : Fin (m + 1) → ℂ) : OnePoint _) := by
  rw [dSph_mk]
  show coneSph (StableAdams.SimplicialSpaceRealization.fwdFun (punctIncl (m + 1)) s (Sum.map id (Sum.map id (Prod.map (labHomeo s) id))
    (DPtHomeo (m + 1) s _), t)) = _
  rw [iterTau_DPtHomeo]
  have hmu : muE y t = StableAdams.SimplicialSpaceRealization.tau (labelMinN m fun j => eLab (y j)) t := (tau_labelMinN m _ t).symm
  unfold tauCoord
  by_cases h : IsConst1 (labelMinN m fun j => eLab (y j))
  · have hL : labelMinN m (fun j => eLab (y j)) = lab1 s :=
      label_ext fun r => ⟨fun _ => isConst1_lab1 r, fun _ => h r⟩
    have e1 : muE y t = 1 := by rw [hmu, hL, tau_lab1]
    have h1 : ((muE y t : I) : ℝ) ≠ 0 := by rw [e1]; exact one_ne_zero
    simp only [h, ↓reduceDIte, h1, ↓reduceIte]
    show ((tauVec y : Fin (m + 1) → ℂ) : OnePoint (Fin (m + 1) → ℂ)) = _
    rw [e1]
    simp
  · simp only [h, ↓reduceDIte]
    show hU (⟨tauVec y, _⟩, StableAdams.SimplicialSpaceRealization.tau (labelMinN m fun j => eLab (y j)) t) = _
    rw [← hmu]
    rfl

end StableAdams.ArithmeticFractureSquare.DiskSphere
