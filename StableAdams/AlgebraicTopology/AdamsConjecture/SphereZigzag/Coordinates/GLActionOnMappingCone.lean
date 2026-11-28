module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.ConeToSphere
public import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.BorelGeneralLinear
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLActionOnPoints
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized `(𝒟, GL)` action on the mapping-cone coordinate

* `xrMC`: `dglBlock.Xr (m + 1) ≃ₜ M(ℂ^{m+1} ∖ 0 ↪ ℂ^{m+1})` (`toMSmash` and the one-factor smash);
* `xrMC_mkR`: on a coend generator `[y, t]` it is the cone point of `y` placed by `t`;
* `linU`, `linA`, `mcLin`: the right multiplication `v ↦ v ᵥ* M` on `ℂ^k ∖ 0`, `ℂ^k` and the mapping cone;
* **`xrMC_actR`**: the realized action `actR` corresponds to `mcLin (glPtMulEquiv g)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.SimplicialSpaceRealization Matrix OnePoint

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {k : ℕ} (M : MatrixUnits k)

/-- `v ↦ v ᵥ* M` on `ℂ^k ∖ 0`. -/
def linU : C(Upunct k, Upunct k) :=
  ⟨fun v => ⟨Matrix.vecMul (v : Fin k → ℂ) (M : Matrix (Fin k) (Fin k) ℂ), vecMul_units_ne M v.2⟩,
    (Continuous.matrix_vecMul continuous_subtype_val continuous_const).subtype_mk _⟩

/-- `v ↦ v ᵥ* M` on `ℂ^k`. -/
def linA : C(Fin k → ℂ, Fin k → ℂ) :=
  ⟨fun v => Matrix.vecMul v (M : Matrix (Fin k) (Fin k) ℂ), Continuous.matrix_vecMul continuous_id continuous_const⟩

/-- The mapping-cone map of `v ↦ v ᵥ* M`. -/
def mcLin : C(MCone (punctIncl k), MCone (punctIncl k)) :=
  mcMap' (linU M) (linA M) fun _ => rfl

variable (m : ℕ)

/-- `dglBlock.Xr (m + 1) ≃ₜ M(ℂ^{m+1} ∖ 0 ↪ ℂ^{m+1})`. -/
def xrMC : dglBlock.Xr (m + 1) ≃ₜ MCone (punctIncl (m + 1)) :=
  (dglBlock.toMSmash (m + 1)).trans (smashOneHomeo (mcBase : MCone (punctIncl (m + 1))))

theorem xrMC_mkR (s : SimplexCategory) (y : GradedPermCat.XP PDGL (m + 1) (op s)) (t : Δ.{0} s) :
    xrMC m (dglBlock.mkR s y t) = fwdFun (punctIncl (m + 1)) s (DConeHomeo (m + 1) s y, t) := by
  change smashOneHomeo _ (fwdS _ s ((dglIso (m + 1)).hom.app (op s) y, t)) = _
  change smashOneHomeo _ (fwdS _ s (singleHomeo s (DConeHomeo (m + 1) s y), t)) = _
  rw [singleHomeo_apply, fwdS_smashOf]
  rfl

/-- **The realized action is the linear cone map.** -/
theorem xrMC_actR (x : dglBlock.Xr (m + 1)) (g : GradedPermCat.GP PDGL (m + 1)) :
    xrMC m (dglBlock.actR (m + 1) x g) = mcLin (glPtMulEquiv (m + 1) g) (xrMC m x) := by
  obtain ⟨s, t, y, rfl⟩ := BlockPres.common1 (B := dglBlock) x
  rw [BlockPres.actR_mk, xrMC_mkR, xrMC_mkR]
  change fwdFun _ s (Sum.map id (Sum.map id (Prod.map (labHomeo s) id)) (DPtHomeo (m + 1) s (GradedPermCat.actAn y g)), t) =
    mcLin _ (fwdFun _ s (Sum.map id (Sum.map id (Prod.map (labHomeo s) id)) (DPtHomeo (m + 1) s y), t))
  rw [DPtHomeo_actAn]
  generalize DPtHomeo (m + 1) s y = p
  rcases p with ⟨⟩ | a | ⟨l, v⟩ <;> rfl

/-! ### The equivariant `𝒟 → 𝕊` comparison -/

/-- The transpose of an invertible matrix. -/
def trU {k : ℕ} (M : MatrixUnits k) : MatGL (Fin k) :=
  ⟨(M : Matrix (Fin k) (Fin k) ℂ)ᵀ, ((M⁻¹ : MatrixUnits k) : Matrix (Fin k) (Fin k) ℂ)ᵀ,
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

/-- The mapping-cone form of the comparison `M(ℂ^{m+1} ∖ 0 ↪ ℂ^{m+1}) → ℂ^{m+1} ∪ {∞}`. -/
def mcToCS (z : MCone (punctIncl (m + 1))) : CS (Fin (m + 1)) := eucCS m (dToS (punctMCHomeo (m + 1) z))

theorem xrToCS_eq (x : dglBlock.Xr (m + 1)) : xrToCS m x = mcToCS m (xrMC m x) := rfl

theorem mcToCS_base : mcToCS m (mcBase : MCone (punctIncl (m + 1))) = ∞ := by
  change eucCS m (dToS (mcBase : MC (EuclideanSpace ℂ (Fin (m + 1))))) = ∞
  rw [dToS_base]; rfl

theorem mcToCS_mcA (a : Fin (m + 1) → ℂ) : mcToCS m (mcA a : MCone (punctIncl (m + 1))) = (a : CS (Fin (m + 1))) := by
  change eucCS m (dToS (mcA ((EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm a) : MC (EuclideanSpace ℂ (Fin (m + 1))))) = _
  rw [dToS_mcA]; rfl

theorem mcToCS_mcU (u : Upunct (m + 1)) (t : unitInterval) (ht : (t : ℝ) ≠ 0) :
    mcToCS m (mcU u t : MCone (punctIncl (m + 1))) =
      (((((t : ℝ)⁻¹ : ℂ) • (u : Fin (m + 1) → ℂ)) : Fin (m + 1) → ℂ) : CS (Fin (m + 1))) := by
  change eucCS m (dToS (mcU (punctHomeo (m + 1) u) t : MC (EuclideanSpace ℂ (Fin (m + 1))))) = _
  rw [dToS_mcU _ t ht]
  change ((EuclideanSpace.equiv (Fin (m + 1)) ℂ ((t : ℝ)⁻¹ • ((EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm u)) :
    Fin (m + 1) → ℂ) : CS (Fin (m + 1))) = _
  congr 1
  funext i
  simp [Complex.real_smul]

/-- **The `𝒟 → 𝕊` comparison is equivariant on mapping cones**: `v ↦ v ᵥ* M` goes to `Mᵀ`. -/
theorem mcToCS_mcLin (M : MatrixUnits (m + 1)) (z : MCone (punctIncl (m + 1))) :
    mcToCS m (mcLin M z) = compactAct (trU M) (mcToCS m z) := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep z
  rcases p with ⟨⟩ | a | ⟨u, t⟩
  · change mcToCS m mcBase = compactAct (trU M) (mcToCS m mcBase)
    rw [mcToCS_base, compactAct_infty]
  · change mcToCS m (mcA (Matrix.vecMul a _)) = compactAct (trU M) (mcToCS m (mcA a))
    rw [mcToCS_mcA, mcToCS_mcA, compactAct_coe]
    change (((Matrix.vecMul a (M : Matrix _ _ ℂ)) : Fin (m + 1) → ℂ) : CS (Fin (m + 1))) =
      ((((M : Matrix _ _ ℂ)ᵀ *ᵥ a) : Fin (m + 1) → ℂ) : CS (Fin (m + 1)))
    rw [Matrix.mulVec_transpose]
  · by_cases ht : (t : ℝ) = 0
    · have h0 : t = 0 := Subtype.ext ht
      subst h0
      change mcToCS m (mcU (linU M u) 0) = compactAct (trU M) (mcToCS m (mcU u 0))
      rw [mcU_zero, mcU_zero, mcToCS_base, compactAct_infty]
    · change mcToCS m (mcU (linU M u) t) = compactAct (trU M) (mcToCS m (mcU u t))
      rw [mcToCS_mcU _ _ _ ht, mcToCS_mcU _ _ _ ht, compactAct_coe]
      change ((((t : ℝ)⁻¹ : ℂ) • Matrix.vecMul (u : Fin (m + 1) → ℂ) (M : Matrix _ _ ℂ) : Fin (m + 1) → ℂ) :
        CS (Fin (m + 1))) = ((((M : Matrix _ _ ℂ)ᵀ *ᵥ (((t : ℝ)⁻¹ : ℂ) • (u : Fin (m + 1) → ℂ))) : Fin (m + 1) → ℂ) :
          CS (Fin (m + 1)))
      rw [Matrix.mulVec_smul, Matrix.mulVec_transpose]

/-- **The realized `(𝒟, GL)` action and the compactified standard representation**:
`xrToCS (x · g) = Mᵀ · xrToCS x`. -/
theorem xrToCS_actR (x : dglBlock.Xr (m + 1)) (g : GradedPermCat.GP PDGL (m + 1)) :
    xrToCS m (dglBlock.actR (m + 1) x g) = compactAct (trU (glPtMulEquiv (m + 1) g)) (xrToCS m x) := by
  rw [xrToCS_eq, xrMC_actR, mcToCS_mcLin, ← xrToCS_eq]

/-- The inverse transpose `M ↦ (Mᵀ)⁻¹`, a group endomorphism of `GL_k(ℂ)`. -/
def psiT (k : ℕ) : MatrixUnits k →* MatrixUnits k where
  toFun M := (trU M)⁻¹
  map_one' := by
    apply inv_eq_one.2
    apply Units.ext
    exact Matrix.transpose_one
  map_mul' M N := by
    rw [← _root_.mul_inv_rev]
    congr 1
    apply Units.ext
    exact Matrix.transpose_mul _ _

theorem psiT_involutive {k : ℕ} (M : MatrixUnits k) : psiT k (psiT k M) = M := by
  apply Units.ext
  change ((((trU ((trU M)⁻¹))⁻¹ : MatGL (Fin k))) : Matrix (Fin k) (Fin k) ℂ) = M
  change ((((M⁻¹ : MatrixUnits k)⁻¹ : MatrixUnits k)ᵀᵀ : Matrix (Fin k) (Fin k) ℂ)) = M
  rw [inv_inv, Matrix.transpose_transpose]

theorem continuous_psiT (k : ℕ) : Continuous (psiT k) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Continuous.matrix_transpose (Units.continuous_val.comp continuous_inv))
  · exact Continuous.matrix_transpose Units.continuous_val

/-- **The realized `(𝒟, GL)` coordinate and the `𝕊` model**: `xrToCS` intertwines the realized action
with the compactified standard representation `csGL` along the inverse transpose. -/
theorem xrToCS_actR_csGL (x : dglBlock.Xr (m + 1)) (g : GradedPermCat.GP PDGL (m + 1)) :
    xrToCS m (dglBlock.actR (m + 1) x g) = (csGL (m + 1)).act (xrToCS m x) (psiT (m + 1) (glPtMulEquiv (m + 1) g)) := by
  rw [xrToCS_actR]
  change _ = compactAct ((psiT (m + 1) (glPtMulEquiv (m + 1) g))⁻¹) (xrToCS m x)
  change _ = compactAct ((trU (glPtMulEquiv (m + 1) g))⁻¹⁻¹) (xrToCS m x)
  rw [inv_inv]

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
