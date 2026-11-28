module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLFactor
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.HomotopyEquiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `(E, N)` factors against the spheres, through the literal `τ̃`

* `glPt_monoInc`: the image of an analytic point of `N_{m+1}` (component `σ`) under the literal `τ̃` labels
  (`monoInc`) has matrix `monoGL σ t` (`monoComp_points`, `monoGL_map`);
* `monoGL_mem`, `glTI_mem`, **`glG_tau_mem`**: hence `g ↦ (M_{τ̃ g}ᵀ)⁻¹` lands in the monomial group `N_i`, in
  every rank; `nG i : N_i(ℂ)^{an} →* N_i` (`nG_val`);
* `sphE i = sphD i ∘ τ̃`: the `(E, N)` factor `h_E = h_D ∘ τ̃`; **`sphE_actR`**: it intertwines the realized
  `N_i` action with `sphN` through `nG` (every rank); `sphE_ptR`;
* **`sphEHE`**: `sphE i` is a homotopy equivalence in every rank (`tauXrHE`, `dXrHE`).

By construction `sphE = sphD ∘ τ̃` on spaces and `nG` is `glG ∘ τ̃` on labels, so the factor square against
`rigidMap` (identity on spheres, `N ⊂ GL` on labels) commutes strictly.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory
  ContinuousMap StableAdams.PolarDeformationRetraction MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {m : ℕ}

/-- The matrix of the image of an analytic point of `N_{m+1}` under the literal `τ̃` labels (`monoInc`) is the
monomial matrix of its component. -/
theorem glPt_monoInc (σ : Equiv.Perm (Fin (m + 1))) (a : Pt (torStr SpecC (m + 1))) :
    ∃ t, (glPtMulEquiv (m + 1) (fGAn (sphereTauHom SpecC)
      (show PEN.GP (m + 1) from NPtHomeomorph (m + 1) ⟨σ, a⟩)) : GL (Fin (m + 1)) ℂ) = monoGL σ t := by
  have e : ptHomEquiv (GLn SpecC (m + 1)) (fGAn (sphereTauHom SpecC)
      (show PEN.GP (m + 1) from NPtHomeomorph (m + 1) ⟨σ, a⟩)) =
      (Over.homMk a.1 a.2 : 𝟙_ (Over SpecC) ⟶ TorOver SpecC (m + 1)) ≫ monoComp σ := by
    ext1
    show (a.1 ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens SpecC (m + 1) : Scheme.{0})) σ) ≫
      (Sigma.desc fun σ => (monoComp (B := SpecC) σ).left) = a.1 ≫ (monoComp σ).left
    rw [Category.assoc, Sigma.ι_desc]
  have h2 : (glPtMulEquiv (m + 1) (fGAn (sphereTauHom SpecC)
      (show PEN.GP (m + 1) from NPtHomeomorph (m + 1) ⟨σ, a⟩)) : GL (Fin (m + 1)) ℂ) =
      Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.toRingHom
        (monoGL σ (torEquiv _ (Over.homMk a.1 a.2 : 𝟙_ (Over SpecC) ⟶ TorOver SpecC (m + 1)))) := by
    show (Units.mapEquiv _) (glEquiv _ (ptHomEquiv (GLn SpecC (m + 1)) _)) = _
    rw [e, monoComp_points]
    rfl
  exact ⟨_, h2.trans (monoGL_map _ σ _)⟩

lemma monoGL_mem (σ : Equiv.Perm (Fin (m + 1))) (t : Fin (m + 1) → ℂˣ) :
    monoGL σ t ∈ monomial (Fin (m + 1)) :=
  ⟨σ, fun i j hij => by
    show (if i = σ j then (t j : ℂ) else 0) = 0
    exact ite_eq_right_iff.2 fun h => absurd h hij⟩

lemma glTI_mem {k : ℕ} {M : GL (Fin k) ℂ} (h : M ∈ monomial (Fin k)) : glTI k M ∈ monomial (Fin k) := by
  obtain ⟨τ, hτ⟩ := (monomial (Fin k)).inv_mem h
  refine ⟨τ⁻¹, fun i j hij => ?_⟩
  show (((M⁻¹ : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ)).transpose i j = 0
  rw [Matrix.transpose_apply]
  refine hτ j i fun h' => hij ?_
  rw [h']; exact (Equiv.symm_apply_apply τ i).symm

/-- **The literal `τ̃` labels land in the monomial group**: `glG (fGAn τ̃ g) ∈ N_i` for every analytic point `g`
of `N_i`, in every rank. -/
theorem glG_tau_mem : ∀ i (g : PEN.GP i), glG i (fGAn (sphereTauHom SpecC) g) ∈ monomial (Fin i)
  | 0, _ => (monomial (Fin 0)).one_mem
  | m + 1, g => by
    obtain ⟨⟨σ, a⟩, hq⟩ := (NPtHomeomorph (m + 1)).surjective g
    obtain ⟨t, ht⟩ := glPt_monoInc σ a
    have hg : g = NPtHomeomorph (m + 1) ⟨σ, a⟩ := hq.symm
    subst hg
    show glTI (m + 1) (glPtMulEquiv (m + 1) _) ∈ _
    rw [ht]
    exact glTI_mem (monoGL_mem σ t)

/-- The analytic labels `N_i(ℂ)^{an} → N_i ⊂ GL_i(ℂ)` through the literal `τ̃` (`monoInc`) and `g ↦ (M_gᵀ)⁻¹`. -/
def nG (i : ℕ) : PEN.GP i →* monomial (Fin i) :=
  ((glG i).comp (fGHom (sphereTauHom SpecC) i)).codRestrict _ (glG_tau_mem i)

theorem nG_val (i : ℕ) (g : PEN.GP i) : ((nG i g : monomial (Fin i)) : MatrixUnits i) =
    glG i (fGAn (sphereTauHom SpecC) g) := rfl

/-- **The `(E, N)` factor** `|Eⁱ(ℂ)^{an}| → 𝕊^i`: `h_E = h_D ∘ τ̃` (literal `τ̃`). -/
def sphE (i : ℕ) : C(enBlock.Xr i, SphT i) :=
  (sphD i).comp ⟨BlockPres.fXr (sphereTauHom SpecC) enBlock dglBlock i, BlockPres.continuous_fXr _ _⟩

/-- **`sphE` intertwines the realized `N_i` action with `sphN`** through `nG`, in every rank. -/
theorem sphE_actR (i : ℕ) (x : enBlock.Xr i) (g : PEN.GP i) :
    sphE i (enBlock.actR i x g) = (sphN i).act (sphE i x) (nG i g) := by
  show sphD i (BlockPres.fXr _ enBlock dglBlock i (enBlock.actR i x g)) = _
  rw [BlockPres.fXr_actR, sphD_actR, sphN_compat]
  rfl

theorem sphE_ptR (i : ℕ) : sphE i (enBlock.ptR i) = sphBase i := by
  show sphD i (BlockPres.fXr _ enBlock dglBlock i (enBlock.ptR i)) = _
  rw [BlockPres.fXr_ptR, sphD_ptR]

/-- **`sphE i` is a homotopy equivalence** for every rank (`tauXrHE` then `dXrHE` in positive rank; points in rank
zero). -/
def sphEHE : ∀ i, ContinuousMap.HomotopyEquiv (enBlock.Xr i) (SphT i)
  | 0 =>
    haveI : Subsingleton (enBlock.Xr 0) := enBlock.subsingleton_Xr_zero
    haveI : Subsingleton (SphT 0) := inferInstanceAs (Subsingleton PUnit)
    (homeoOfSubsingleton (enBlock.ptR 0) PUnit.unit).toHomotopyEquiv
  | m + 1 => (tauXrHE m).trans (dXrHE m)

theorem sphEHE_toFun : ∀ i (x : enBlock.Xr i), (sphEHE i).toFun x = sphE i x
  | 0, _ => rfl
  | _ + 1, _ => rfl

end StableAdams.ArithmeticFractureSquare.DiskSphere
