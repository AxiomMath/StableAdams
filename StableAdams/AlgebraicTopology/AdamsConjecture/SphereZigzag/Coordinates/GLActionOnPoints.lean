module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetractionDefs
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.DPoints
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic coordinate action of `GL_n` on `D^n`

* `glPt_entry`: the matrix of a complex point of `G_n` has entries the values of the coordinate functions;
* `actPtA`, **`affHomeo_actPtA`**: on complex points of `𝔸^n`, the scheme action `actA` is the row action
  `v ↦ v ᵥ* g`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial StableAdams.AlgebraicPermutativeCategories
  StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {n : ℕ}

theorem glPt_entry (g : Pt (glStr SpecC n)) (i j : Fin n) :
    (glPtMulEquiv n g : Matrix (Fin n) (Fin n) ℂ) i j =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((g.1 ≫ (glOpens SpecC n).ι).appTop
        (AffineSpace.coord SpecC (i, j))) :=
  rfl

/-- The scheme action on complex points of `𝔸^n`. -/
def actPtA (v : Pt (affStr n)) (g : Pt (glStr SpecC n)) : Pt (affStr n) :=
  ⟨pullback.lift v.1 g.1 (v.2.trans g.2.symm) ≫ actA SpecC n, by
    rw [Category.assoc, actA_over, pullback.lift_fst_assoc]; exact v.2⟩

/-- **The row action on coordinates.** -/
theorem affHomeo_actPtA (v : Pt (affStr n)) (g : Pt (glStr SpecC n)) :
    affHomeo n (actPtA v g) = Matrix.vecMul (affHomeo n v) (glPtMulEquiv n g : Matrix (Fin n) (Fin n) ℂ) := by
  funext r
  rw [affHomeo, affPtCoordHomeomorph_apply, affPtCoordHomeomorph_apply]
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (cd (pullback.lift v.1 g.1 (v.2.trans g.2.symm) ≫ actA SpecC n) r) = _
  rw [cd_actA]
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [glPt_entry]
  rfl

/-- The scheme action on complex points of `U_n`. -/
def actPtU (u : Pt (punctStr n)) (g : Pt (glStr SpecC n)) : Pt (punctStr n) :=
  ⟨pullback.lift u.1 g.1 (u.2.trans g.2.symm) ≫ StableAdams.AlgebraicPermutativeCategories.actU SpecC n, by
    change _ ≫ (puncturedOpens SpecC n).ι ≫ affStr n = _
    rw [Category.assoc, actU_ι_assoc, lift_pbMap_assoc, actA_over, pullback.lift_fst_assoc, Category.assoc]
    exact u.2⟩

theorem incl_actPtU (u : Pt (punctStr n)) (g : Pt (glStr SpecC n)) :
    Pt.map (punctStr n) (puncturedOpens SpecC n).ι rfl (actPtU u g) =
      actPtA (Pt.map (punctStr n) (puncturedOpens SpecC n).ι rfl u) g := by
  apply Subtype.ext
  change (pullback.lift u.1 g.1 _ ≫ StableAdams.AlgebraicPermutativeCategories.actU SpecC n) ≫ (puncturedOpens SpecC n).ι = pullback.lift (u.1 ≫ _) g.1 _ ≫ _
  rw [Category.assoc, actU_ι, lift_pbMap_assoc]
  congr 1

/-- **The row action on punctured coordinates.** -/
theorem punctHomeo_actPtU (u : Pt (punctStr n)) (g : Pt (glStr SpecC n)) :
    ((punctHomeo n (actPtU u g) : ({0}ᶜ : Set (Fin n → ℂ))) : Fin n → ℂ) =
      Matrix.vecMul (punctHomeo n u : Fin n → ℂ) (glPtMulEquiv n g : Matrix (Fin n) (Fin n) ℂ) := by
  rw [punctHomeo_incl, punctHomeo_incl, incl_actPtU, affHomeo_actPtA]

/-! ### The analytic action of `(𝒟, GL)` on `D^n` -/

variable (m : ℕ) (s : SimplexCategory)

theorem actAn_val (x : GradedPermCat.XP PDGL (m + 1) (op s)) (g : GradedPermCat.GP PDGL (m + 1)) :
    (GradedPermCat.actAn x g).1 = pullback.lift x.1 g.1 (x.2.trans g.2.symm) ≫ actD SpecC (m + 1) s :=
  rfl

variable {m s}

theorem vecMul_units_ne {k : ℕ} (M : MatrixUnits k) {v : Fin k → ℂ} (hv : v ≠ 0) :
    Matrix.vecMul v (M : Matrix (Fin k) (Fin k) ℂ) ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun w => Matrix.vecMul w ((M⁻¹ : MatrixUnits k) : Matrix (Fin k) (Fin k) ℂ)) h
  simpa [Matrix.vecMul_vecMul, Units.mul_inv] using this

/-- The coordinate action on `* ⊔ ℂ^n ⊔ (SurjLab s × (ℂ^n ∖ 0))`: fix the basepoint and the label, multiply
the vector on the right. -/
def dActC {k : ℕ} (M : MatrixUnits k) : DCoord k s → DCoord k s :=
  Sum.map id (Sum.map (fun a => Matrix.vecMul a (M : Matrix (Fin k) (Fin k) ℂ))
    (fun p => (p.1, ⟨Matrix.vecMul (p.2 : Fin k → ℂ) (M : Matrix (Fin k) (Fin k) ℂ), vecMul_units_ne M p.2.2⟩)))

/-- **The actual analytic `(𝒟, GL)` action in cone coordinates.** -/
theorem DPtHomeo_actAn (x : GradedPermCat.XP PDGL (m + 1) (op s)) (g : GradedPermCat.GP PDGL (m + 1)) :
    DPtHomeo (m + 1) s (GradedPermCat.actAn x g) = dActC (glPtMulEquiv (m + 1) g) (DPtHomeo (m + 1) s x) := by
  generalize hp : DPtHomeo (m + 1) s x = p
  have hx : x.1 = ((DPtHomeo (m + 1) s).symm p).1 := by
    rw [← hp]; exact congrArg Subtype.val ((DPtHomeo (m + 1) s).symm_apply_apply x).symm
  rw [← (DPtHomeo (m + 1) s).apply_symm_apply (dActC _ p)]
  refine congrArg (DPtHomeo (m + 1) s) (Subtype.ext ?_)
  obtain ⟨x1, hx1⟩ := x
  change x1 = _ at hx
  subst hx
  rw [actAn_val]
  rcases p with ⟨⟩ | a | ⟨l, v⟩
  · have h := actD_inl (s := s) (𝟙 SpecC) g.1 g.2.symm
    simp only [Category.id_comp] at h
    change pullback.lift (coneCoordHomeo (punctStr (m + 1)) (affStr (m + 1)) s (Sum.inl ())).1 g.1 _ ≫ _ =
      (coneCoordHomeo (punctStr (m + 1)) (affStr (m + 1)) s (Sum.inl ())).1
    simp only [coneCoordHomeo_base]
    exact h
  · have e : (affHomeo (m + 1)).symm (Matrix.vecMul a (glPtMulEquiv (m + 1) g : Matrix _ _ ℂ)) =
        actPtA ((affHomeo (m + 1)).symm a) g := by
      apply (affHomeo (m + 1)).injective
      rw [Homeomorph.apply_symm_apply]
      exact ((affHomeo_actPtA _ _).trans (by rw [Homeomorph.apply_symm_apply])).symm
    change pullback.lift (coneCoordHomeo (punctStr (m + 1)) (affStr (m + 1)) s
        (Sum.inr (Sum.inl ((affHomeo (m + 1)).symm a)))).1 g.1 _ ≫ _ =
      (coneCoordHomeo (punctStr (m + 1)) (affStr (m + 1)) s
        (Sum.inr (Sum.inl ((affHomeo (m + 1)).symm (Matrix.vecMul a (glPtMulEquiv (m + 1) g : Matrix _ _ ℂ)))))).1
    simp only [coneCoordHomeo_end, e]
    exact coneAct_V _ _ _ _ _ s _ g.1 _
  · have e : (punctHomeo (m + 1)).symm ⟨Matrix.vecMul (v : Fin (m + 1) → ℂ) (glPtMulEquiv (m + 1) g : Matrix _ _ ℂ),
        vecMul_units_ne (glPtMulEquiv (m + 1) g) v.2⟩ = actPtU ((punctHomeo (m + 1)).symm v) g := by
      apply (punctHomeo (m + 1)).injective
      apply Subtype.ext
      rw [Homeomorph.apply_symm_apply]
      exact ((punctHomeo_actPtU _ _).trans (by rw [Homeomorph.apply_symm_apply])).symm
    change pullback.lift (coneCoordHomeo (punctStr (m + 1)) (affStr (m + 1)) s
        (Sum.inr (Sum.inr (l, (punctHomeo (m + 1)).symm v)))).1 g.1 _ ≫ _ =
      (coneCoordHomeo (punctStr (m + 1)) (affStr (m + 1)) s
        (Sum.inr (Sum.inr (l, (punctHomeo (m + 1)).symm ⟨Matrix.vecMul (v : Fin (m + 1) → ℂ)
          (glPtMulEquiv (m + 1) g : Matrix _ _ ℂ), vecMul_units_ne (glPtMulEquiv (m + 1) g) v.2⟩)))).1
    simp only [coneCoordHomeo_mixed, e]
    exact coneAct_U _ _ _ _ _ _ _ _ _ _

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
