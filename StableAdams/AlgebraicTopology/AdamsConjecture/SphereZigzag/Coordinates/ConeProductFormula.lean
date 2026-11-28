module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ZigzagToDGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The iterated cone product `τ : E^{m+1} → D^{m+1}` in analytic coordinates

* **`DPtHomeo_of_ptD`**: a complex point of `D^n_s` described by the `PtD` predicate (label `c`, not
  constantly zero, coordinate vector `W`) has `DPtHomeo` coordinates: the affine point `W` if `c` is constantly one,
  and otherwise the mixed point with label `c` and punctured vector `W`;
* `labOf`, `vOf`, `valOf`, `ptD_compl`: the complement coordinates of a factor `D^1_s` as labelled points;
* **`DPtHomeo_tau`**: the actual analytic `τ = fXAn (sphereTauHom SpecC)` on the point of `E^{m+1}_s` with tuple
  `y` is the point of `D^{m+1}_s` with label `labelMinN (labOf ∘ y)` and coordinate vector `(valOf (y k))_k`
  (`iterTau_pt`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {n : ℕ} {s : SimplexCategory}

/-- **`PtD` points in `DPtHomeo` coordinates.** -/
theorem DPtHomeo_of_ptD (z : (Dover SpecC n).ptSimp.obj (op s)) (c : s ⟶ SimplexCategory.mk 1)
    (W : SpecC ⟶ AffA SpecC n) (hW : W ≫ pA SpecC n = 𝟙 SpecC) (h0 : ¬ IsConst0 c) (h : PtD n s c W z.1) :
    (IsConst1 c ∧ DPtHomeo n s z = Sum.inr (Sum.inl (affHomeo n ⟨W, hW⟩))) ∨
      ∃ (l : SurjLab s) (v : ({0}ᶜ : Set (Fin n → ℂ))), l.1 = c ∧ (v : Fin n → ℂ) = affHomeo n ⟨W, hW⟩ ∧
        DPtHomeo n s z = Sum.inr (Sum.inr (l, v)) := by
  have hAff : IsConst1 c → z.1 = W ≫ inA n s ≫ coprod.inr → DPtHomeo n s z = Sum.inr (Sum.inl (affHomeo n ⟨W, hW⟩)) := by
    intro _ hz
    rw [← Homeomorph.eq_symm_apply]
    apply Subtype.ext
    rw [hz, DPtHomeo_symm_end, coneCoordHomeo_end, Homeomorph.symm_apply_apply]
  rcases h with ⟨h1, hz⟩ | ⟨X, hX, hz⟩
  · exact Or.inl ⟨h1, hAff h1 hz⟩
  · by_cases h1 : IsConst1 c
    · refine Or.inl ⟨h1, hAff h1 ?_⟩
      rw [hz, KU, lab_const1 n h1, ← hX, Category.assoc]
    · have hXp : X ≫ punctStr n = 𝟙 SpecC := by
        change X ≫ (puncturedOpens SpecC n).ι ≫ affStr n = _
        rw [← Category.assoc, hX]; exact hW
      let u : Pt (punctStr n) := ⟨X, hXp⟩
      let l : SurjLab s := mixedEquivSurj s ⟨c, h0, h1⟩
      refine Or.inr ⟨l, StableAdams.AlgebraicPermutativeCategories.punctHomeo n u, rfl, ?_, ?_⟩
      · rw [StableAdams.AlgebraicPermutativeCategories.punctHomeo_incl]
        congr 1
        exact Subtype.ext hX
      · rw [← Homeomorph.eq_symm_apply]
        apply Subtype.ext
        rw [hz, DPtHomeo_symm_mixed, coneCoordHomeo_mixed, Homeomorph.symm_apply_apply, KU, lab_mixed n h0 h1]
        rfl

/-! ### The factors of `E^{m+1}` as labelled points -/

/-- The label of a complement coordinate of `D^1_s`. -/
def labOf (c : DCompl 1 s) : s ⟶ SimplexCategory.mk 1 := Sum.elim (fun _ => labelOne s) (fun p => p.1.1) c

/-- The coordinate morphism of a complement coordinate of `D^1_s`. -/
def vOf (c : DCompl 1 s) : SpecC ⟶ AffA SpecC 1 :=
  Sum.elim (fun a => ((affHomeo 1).symm a).1)
    (fun p => ((StableAdams.AlgebraicPermutativeCategories.punctHomeo 1).symm p.2).1 ≫ (puncturedOpens SpecC 1).ι) c

/-- The coordinate value of a complement coordinate of `D^1_s`. -/
def valOf (c : DCompl 1 s) : ℂ := Sum.elim (fun a => a 0) (fun p => (p.2 : Fin 1 → ℂ) 0) c

theorem vOf_pA (c : DCompl 1 s) : vOf c ≫ pA SpecC 1 = 𝟙 SpecC := by
  rcases c with a | ⟨l, v⟩
  · exact ((affHomeo 1).symm a).2
  · exact ((StableAdams.AlgebraicPermutativeCategories.punctHomeo 1).symm v).2

theorem affHomeo_vOf (c : DCompl 1 s) : affHomeo 1 ⟨vOf c, vOf_pA c⟩ 0 = valOf c := by
  rcases c with a | ⟨l, v⟩
  · change affHomeo 1 ((affHomeo 1).symm a) 0 = a 0
    rw [Homeomorph.apply_symm_apply]
  · change affHomeo 1 (Pt.map (punctStr 1) (puncturedOpens SpecC 1).ι rfl ((StableAdams.AlgebraicPermutativeCategories.punctHomeo 1).symm v)) 0 =
      (v : Fin 1 → ℂ) 0
    rw [← StableAdams.AlgebraicPermutativeCategories.punctHomeo_incl, Homeomorph.apply_symm_apply]

theorem labOf_last (c : DCompl 1 s) : (labOf c).toOrderHom (Fin.last _) = 1 := by
  rcases c with a | ⟨l, v⟩
  · rfl
  · obtain ⟨i, hi⟩ := l.2 1
    have hm := (l.1.toOrderHom).monotone (Fin.le_last i)
    change l.1.toOrderHom (Fin.last _) = 1
    have h2 : l.1.toOrderHom (Fin.last _) ≤ 1 := Fin.le_last _
    exact le_antisymm h2 (hi ▸ hm)

/-- **A complement coordinate of `D^1_s` as a labelled point.** -/
theorem ptD_compl (c : DCompl 1 s) :
    PtD 1 s (labOf c) (vOf c) (((DComplCoordHomeo 1 s).symm c).1 ≫ coprod.inr) := by
  rcases c with a | ⟨l, v⟩
  · exact Or.inl ⟨labelOne_isConst1 s, rfl⟩
  · obtain ⟨h0, h1⟩ := (surjective_iff_mixed l.1).1 l.2
    refine Or.inr ⟨((StableAdams.AlgebraicPermutativeCategories.punctHomeo 1).symm v).1, rfl, ?_⟩
    change _ = _ ≫ lab 1 l.1
    rw [lab_mixed 1 h0 h1]
    change (((StableAdams.AlgebraicPermutativeCategories.punctHomeo 1).symm v).1 ≫ Sigma.ι (fun _ : Mixed s => AffU SpecC 1)
      ((mixedEquivSurj s).symm l) ≫ coprod.inr) ≫ coprod.inr = _
    simp only [Category.assoc]
    rfl

/-! ### The iterated cone product in coordinates -/

theorem not_isConst0_labelMinN (m : ℕ) (y : Fin (m + 1) → DCompl 1 s) :
    ¬ IsConst0 (labelMinN m fun j => labOf (y j)) := by
  intro h
  have h1 := (labelMinN_apply_eq_one m (fun j => labOf (y j)) (Fin.last _)).2 fun j => labOf_last (y j)
  have h2 := h (Fin.last _)
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- **The realized-level input: `τ` on a complex point of `E^{m+1}_s` in coordinates.** On the tuple `y` of
complement coordinates it is the point with label `min_j c_j` and coordinate vector `(val y_k)_k`. -/
theorem DPtHomeo_tau (m : ℕ) (y : Fin (m + 1) → DCompl 1 s) :
    let z := GradedPermCat.fXAn (sphereTauHom SpecC)
      (show GradedPermCat.XP PEN (m + 1) (op s) from (EPowHomeo s m).symm (Sum.inr y))
    (IsConst1 (labelMinN m fun j => labOf (y j)) ∧
        DPtHomeo (m + 1) s z = Sum.inr (Sum.inl fun k => valOf (y k))) ∨
      ∃ (l : SurjLab s) (v : ({0}ᶜ : Set (Fin (m + 1) → ℂ))), l.1 = labelMinN m (fun j => labOf (y j)) ∧
        (v : Fin (m + 1) → ℂ) = (fun k => valOf (y k)) ∧ DPtHomeo (m + 1) s z = Sum.inr (Sum.inr (l, v)) := by
  intro z
  set X' := SplitSimplicial.liftN (𝟙 SpecC) m (fun j => ((DComplCoordHomeo 1 s).symm (y j)).1)
    (fun j => ((DComplCoordHomeo 1 s).symm (y j)).2) with hX'
  have hx : ((EPowHomeo s m).symm (Sum.inr y)).1 = X' ≫ coprod.inr :=
    (sphereSplitD SpecC 1).powPtCoord_symm_tuple s m _
  have hfx : z.1 = X' ≫ coprod.inr ≫ ((iterTau SpecC m).app s).hom := by
    change ((EPowHomeo s m).symm (Sum.inr y)).1 ≫ _ = _
    rw [hx]
    exact Category.assoc _ _ _
  obtain ⟨W, hWp, hWc, hP⟩ := iterTau_pt m X' (fun j => labOf (y j)) (fun j => vOf (y j)) (fun j => by
    have e : X' ≫ (sphereSplitD SpecC 1).prj s m j = ((DComplCoordHomeo 1 s).symm (y j)).1 :=
      SplitSimplicial.liftN_prj m _ _ j
    exact (ptD_compl (y j)).of_eq (by rw [← e]; exact Category.assoc _ _ _))
  have hW : W ≫ pA SpecC (m + 1) = 𝟙 SpecC := hWp.trans (SplitSimplicial.liftN_p _ _ _)
  have hv : affHomeo (m + 1) ⟨W, hW⟩ = fun k => valOf (y k) := by
    funext k
    rw [← affHomeo_vOf, affHomeo, affHomeo, affPtCoordHomeomorph_apply, affPtCoordHomeomorph_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (cd W k) = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (cd (vOf (y k)) 0)
    rw [hWc]
  have hz : PtD (m + 1) s (labelMinN m fun j => labOf (y j)) W z.1 := hfx ▸ hP
  rcases DPtHomeo_of_ptD z _ W hW (not_isConst0_labelMinN m y) hz with ⟨h1, he⟩ | ⟨l, v, hl, hv', he⟩
  · exact Or.inl ⟨h1, by rw [he, hv]⟩
  · exact Or.inr ⟨l, v, hl, hv'.trans hv, he⟩

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
