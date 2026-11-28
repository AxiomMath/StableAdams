module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLLevelHomotopyEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.NormalizerHigherLabels
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The E-side comparison `cmpEHFun` and the literal `τ̃` bar map are rational homology isomorphisms

* `gammaC`, **`torCoordE`**: complex points of the torus are `(ℂˣ)ⁿ`; **`glPt_monoInc_eq`**: the literal `τ̃` labels of
  the analytic point `(σ, a)` of `N_{m+1}` are the monomial matrix `monoGL σ (torCoordE a)`;
* `nGN`, `nGN_val`, `nGN_injective`, `nG_succ_injective`, **`nG_succ_surjective`**, `nG_bijective`: the analytic
  labels `nG = (·ᵀ)⁻¹ ∘ τ̃ : N_i(ℂ)^{an} → N_i` are bijective onto the monomial group, every rank;
* `isClosed_monomial`, local compactness / σ-compactness instances, **`isOpenMap_nG_succ`** (Mathlib's open mapping
  theorem for σ-compact groups), `nGE`, `continuous_nGE_symm`: `nG` is an isomorphism of topological groups;
* the E-side analogues: `labInvE`, `labHomeoE` (`N_J(ℂ)^{an} ≅ N^I × N_I^+`, forward `labEH`), `obEHE` (the
  E-side rigid locus `≃ₕ X_S^I × N_I^+`, forward `obEH`, through `sphEHE`), **`quasiIso_cmpEHFun`**;
* `quasiIso_chainComplexMap_rigidMap`, **`quasiIso_tauFun`**: by `tau_rigidMap_square`, `isIso_rigidMap` and
  2-out-of-3, the singular nerve map of the literal `τ̃` functor (`tauΦ I S = map (tauFun I S).nerveMap`) is a rational
  homology isomorphism for every `n`, `I`, `S`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory
  StableAdams.PolarDeformationRetraction MonoidalCategory CartesianMonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {m : ℕ}

/-- The ring identification `Γ(Spec ℂ) ≅ ℂ`. -/
abbrev gammaC : Γ(SpecC, ⊤) ≃+* ℂ := (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv

/-- **Torus coordinates**: complex points of the torus `T_n` are `(ℂˣ)ⁿ`. -/
def torCoordE (k : ℕ) : Pt (torStr SpecC k) ≃ (Fin k → ℂˣ) :=
  (ptHomEquiv (TorOver SpecC k)).trans ((torEquiv _).trans
    (Equiv.piCongrRight fun _ => (Units.mapEquiv gammaC.toMulEquiv).toEquiv))

/-- The literal `τ̃` labels on an analytic point `(σ, a)` of `N_{m+1}`: the monomial matrix of `σ` and the torus
coordinates of `a`. -/
theorem glPt_monoInc_eq (σ : Equiv.Perm (Fin (m + 1))) (a : Pt (torStr SpecC (m + 1))) :
    (glPtMulEquiv (m + 1) (fGAn (sphereTauHom SpecC)
      (show PEN.GP (m + 1) from NPtHomeomorph (m + 1) ⟨σ, a⟩)) : GL (Fin (m + 1)) ℂ) =
      monoGL σ (torCoordE (m + 1) a) := by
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
  exact h2.trans (monoGL_map _ σ _)

lemma glTI_glTI (k : ℕ) (M : GL (Fin k) ℂ) : glTI k (glTI k M) = M := (glTI k).symm_apply_apply M

lemma nG_succ_val (g : PEN.GP (m + 1)) :
    ((nG (m + 1) g : monomial (Fin (m + 1))) : GL (Fin (m + 1)) ℂ) =
      glTI (m + 1) (glPtMulEquiv (m + 1) (fGAn (sphereTauHom SpecC) g)) := rfl

/-- `nG` in the coordinates `N_{m+1}(ℂ)^{an} ≅ ∐_σ T_{m+1}(ℂ)^{an}`. -/
def nGN (x : Σ _ : Equiv.Perm (Fin (m + 1)), Pt (torStr SpecC (m + 1))) : monomial (Fin (m + 1)) :=
  nG (m + 1) (show PEN.GP (m + 1) from NPtHomeomorph (m + 1) x)

lemma nGN_val (σ : Equiv.Perm (Fin (m + 1))) (a : Pt (torStr SpecC (m + 1))) :
    ((nGN ⟨σ, a⟩ : monomial (Fin (m + 1))) : GL (Fin (m + 1)) ℂ) = glTI (m + 1) (monoGL σ (torCoordE (m + 1) a)) :=
  (nG_succ_val _).trans (congrArg (glTI (m + 1)) (glPt_monoInc_eq σ a))

theorem nGN_injective : Function.Injective (nGN (m := m)) := by
  rintro ⟨σ, a⟩ ⟨σ', a'⟩ h
  have h1 := congrArg (fun x : monomial (Fin (m + 1)) => (x : GL (Fin (m + 1)) ℂ)) h
  simp only [nGN_val] at h1
  obtain ⟨rfl, ht⟩ := (monoGL_eq_iff _ _ _ _).1 ((glTI (m + 1)).injective h1)
  rw [(torCoordE _).injective ht]

lemma nG_eq_nGN (g : PEN.GP (m + 1)) : nG (m + 1) g = nGN ((NPtHomeomorph (m + 1)).symm g) :=
  congrArg (nG (m + 1)) ((NPtHomeomorph (m + 1)).apply_symm_apply g).symm

theorem nG_succ_injective : Function.Injective (nG (m + 1)) := fun g g' h =>
  (NPtHomeomorph (m + 1)).symm.injective (nGN_injective ((nG_eq_nGN g).symm.trans (h.trans (nG_eq_nGN g'))))

theorem nG_succ_surjective : Function.Surjective (nG (m + 1)) := by
  intro M
  obtain ⟨σ, hσ⟩ := glTI_mem M.2
  let t : Fin (m + 1) → ℂˣ := fun j => Units.mk0 _ (hσ.apply_ne_zero _ j)
  have hN : glTI (m + 1) (M : GL (Fin (m + 1)) ℂ) = monoGL σ t := by
    refine Units.ext (((supportedOn_iff_eq_monomialMatrix σ _).1 hσ).trans ?_)
    rfl
  refine ⟨show PEN.GP (m + 1) from NPtHomeomorph (m + 1) ⟨σ, (torCoordE (m + 1)).symm t⟩, Subtype.ext ?_⟩
  refine (nGN_val σ _).trans ?_
  rw [Equiv.apply_symm_apply, ← hN, glTI_glTI]

instance secondCountable_torPt (k : ℕ) : SecondCountableTopology (Pt (torStr SpecC k)) :=
  (isOpenEmbedding_torPtEmb k).isEmbedding.secondCountableTopology

instance secondCountable_NPt (k : ℕ) : SecondCountableTopology (Pt (NStr SpecC k)) :=
  (NPtHomeomorph k).symm.isEmbedding.secondCountableTopology

theorem isClosed_monomial (k : ℕ) : IsClosed ((monomial (Fin k) : Set (GL (Fin k) ℂ))) := by
  have : ((monomial (Fin k) : Set (GL (Fin k) ℂ))) =
      ⋃ σ : Equiv.Perm (Fin k), ⋂ i, ⋂ j, ⋂ (_ : i ≠ σ j),
        {M : GL (Fin k) ℂ | (M : Matrix (Fin k) (Fin k) ℂ) i j = 0} := by
    ext M
    simp only [Set.mem_iUnion, Set.mem_iInter]
    rfl
  rw [this]
  exact isClosed_iUnion_of_finite fun σ => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

instance locallyCompact_matrix (k : ℕ) : LocallyCompactSpace (Matrix (Fin k) (Fin k) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → ℂ))

instance locallyCompact_monomial (k : ℕ) : LocallyCompactSpace (monomial (Fin k)) :=
  (isClosed_monomial k).isClosedEmbedding_subtypeVal.locallyCompactSpace

instance sigmaCompact_PEN (k : ℕ) : SigmaCompactSpace (PEN.GP (k + 1)) :=
  inferInstanceAs (SigmaCompactSpace (Pt (NStr SpecC (k + 1))))

theorem isOpenMap_nG_succ : IsOpenMap (nG (m + 1)) :=
  MonoidHom.isOpenMap_of_sigmaCompact (nG (m + 1)) nG_succ_surjective (continuous_nG _)

instance subsingleton_PENGP_zero : Subsingleton (PEN.GP 0) := PE.subsingleton_G_zero

instance subsingleton_monomial_zero : Subsingleton (monomial (Fin 0)) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

theorem nG_bijective : ∀ i, Function.Bijective (nG i)
  | 0 => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  | _ + 1 => ⟨nG_succ_injective, nG_succ_surjective⟩

/-- **The literal `τ̃` labels as a group isomorphism** `N_i(ℂ)^{an} ≃* N_i` (the monomial group), every rank. -/
def nGE (i : ℕ) : PEN.GP i ≃* monomial (Fin i) := MulEquiv.ofBijective (nG i) (nG_bijective i)

theorem nGE_apply (i : ℕ) (g : PEN.GP i) : nGE i g = nG i g := rfl

theorem continuous_nGE_symm : ∀ i, Continuous (nGE i).symm
  | 0 => (continuous_const (y := (1 : PEN.GP 0))).congr fun _ => Subsingleton.elim _ _
  | m + 1 => ((Equiv.ofBijective (nG (m + 1)) (nG_bijective (m + 1))).toHomeomorphOfContinuousOpen
      (continuous_nG _) isOpenMap_nG_succ).symm.continuous

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

lemma castMN_nG_symm {a b : ℕ} (h1 : a = b) (h2 : b = a) (M : monomial (Fin b)) :
    castMN h1 (nG a ((nGE a).symm (castMN h2 M))) = M := by
  subst h1
  rw [← nGE_apply, MulEquiv.apply_symm_apply]
  rfl

lemma nGE_symm_castMN {a b : ℕ} (h1 : a = b) (h2 : b = a) (g : PEN.GP a) :
    (nGE a).symm (castMN h2 (castMN h1 (nG a g))) = g := by
  subst h1
  rw [← nGE_apply]
  exact (nGE a).symm_apply_apply g

/-- A monomial matrix as a unit of the analytic `N` labels. -/
def unitN (i : ℕ) (M : monomial (Fin i)) : UnitsV (PE.G i) :=
  Units.map (nGE i).symm.toMonoidHom (toUnits M)

lemma unitN_val (i : ℕ) (M : monomial (Fin i)) : UnitsV.val _ (unitN i M) = (nGE i).symm M := rfl

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- **The inverse of the E-side higher labels** `N_I^+ → N_I^+(ℂ)^{an}`. -/
def labInvE (k : NPlus n (Iv I)) : GPlus PE.G (extGrade (gradeOf (vecI I))) :=
  show ∀ T : HigherSubsets n, UnitsV (PE.G (gradeSum (extGrade (gradeOf (vecI I))) T.1)) from
    fun T => unitN _ (castMN (gradeSum_eq_muI I T).symm (k (higherEquiv T)))

lemma labPlusE_labInvE_aux (k : NPlus n (Iv I)) (T : HIdx n) (T' : HigherSubsets n) (hT : higherEquiv T' = T)
    (h1 : gradeSum (extGrade (gradeOf (vecI I))) T'.1 = StableAdams.ConnectiveComplexKTheory.muI (Iv I) T)
    (h2 : StableAdams.ConnectiveComplexKTheory.muI (Iv I) (higherEquiv T') = gradeSum (extGrade (gradeOf (vecI I))) T'.1) :
    castMN h1 (nG _ ((nGE _).symm (castMN h2 (k (higherEquiv T'))))) = k T := by
  subst hT
  exact castMN_nG_symm h1 h2 _

theorem labPlusE_labInvE (k : NPlus n (Iv I)) : labPlusE I (labInvE I k) = k :=
  funext fun T => labPlusE_labInvE_aux I k T (higherEquiv.symm T) (Equiv.apply_symm_apply _ _) _ _

lemma labInvE_labPlusE_aux (h : GPlus PE.G (extGrade (gradeOf (vecI I)))) (T' T'' : HigherSubsets n)
    (hT : T'' = T')
    (h1 : gradeSum (extGrade (gradeOf (vecI I))) T''.1 = StableAdams.ConnectiveComplexKTheory.muI (Iv I) (higherEquiv T'))
    (h2 : StableAdams.ConnectiveComplexKTheory.muI (Iv I) (higherEquiv T') = gradeSum (extGrade (gradeOf (vecI I))) T'.1) :
    (nGE _).symm (castMN h2 (castMN h1 (nG _ (UnitsV.val _
      ((show ∀ T : HigherSubsets n, UnitsV (PE.G (gradeSum (extGrade (gradeOf (vecI I))) T.1)) from h) T''))))) =
      UnitsV.val _ ((show ∀ T : HigherSubsets n, UnitsV (PE.G (gradeSum (extGrade (gradeOf (vecI I))) T.1))
        from h) T') := by
  subst hT
  exact nGE_symm_castMN h1 h2 _

theorem labInvE_labPlusE (h : GPlus PE.G (extGrade (gradeOf (vecI I)))) : labInvE I (labPlusE I h) = h :=
  funext fun T' => Units.ext (labInvE_labPlusE_aux I h T' (higherEquiv.symm (higherEquiv T'))
    (Equiv.symm_apply_apply _ _) _ _)

theorem continuous_labInvE {W : Type} [TopologicalSpace W] [UCompactlyGeneratedSpace.{0} W]
    (q : W → NPlus n (Iv I)) (hq : Continuous q) : Continuous fun w => labInvE I (q w) := by
  refine continuous_toKPi _ fun T => ?_
  refine (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff W _ _ (TopologicalSpace.induced Units.val inferInstance) _ _).1 ?_
  refine continuous_induced_rng.2 ?_
  exact (continuous_nGE_symm _).comp ((continuous_castMN _).comp ((continuous_apply _).comp hq))

/-! ### The E-side labels as a homeomorphism -/

/-- The inverse of the E-side labels `(z, k) ↦ ((nG⁻¹ z_t)_t, labInvE k)`. -/
def labInvEH (m : (∀ t, (rigidFam n (Iv I) (Sv S)).H t) × NPlus n (Iv I)) : MPE I :=
  show _ × _ from
    (show KPi fun s : JJ n => PE.G (gradeOf (vecI I) s) from
      liftJ (F := fun s => PE.G (gradeOf (vecI I) s)) fun t => (nGE (Iv I t)).symm (m.1 t), labInvE I m.2)

theorem labInvEH_labEH (m : MPE I) : labInvEH I S (labEH I S m) = m := by
  refine Prod.ext ?_ (labInvE_labPlusE I _)
  funext s
  obtain ⟨t, rfl⟩ := (eSucc n).surjective s
  refine (liftJ_eSucc (F := fun s => PE.G (gradeOf (vecI I) s))
    (fun t => (nGE (Iv I t)).symm ((labEH I S m).1 t)) t).trans ?_
  exact (congrArg (nGE (Iv I t)).symm (nGE_apply _ _).symm).trans ((nGE _).symm_apply_apply _)

theorem labEH_labInvEH (m : (∀ t, (rigidFam n (Iv I) (Sv S)).H t) × NPlus n (Iv I)) :
    labEH I S (labInvEH I S m) = m := by
  refine Prod.ext ?_ (labPlusE_labInvE I _)
  funext t
  refine (congrArg (nG (Iv I t)) (liftJ_eSucc (F := fun s => PE.G (gradeOf (vecI I) s))
    (fun t => (nGE (Iv I t)).symm (m.1 t)) t)).trans ?_
  exact (nGE_apply _ _).symm.trans ((nGE _).apply_symm_apply (m.1 t))

theorem continuous_labInvEH : Continuous (labInvEH I S) := by
  have := (rigidN n (Iv I) (Sv S)).cgG
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (_ × _) _).1 (Continuous.prodMk ?_ ?_)
  · refine continuous_toKPi _ fun s => ?_
    exact continuous_liftJ (F := fun s => PE.G (gradeOf (vecI I) s)) _
      (fun t => (continuous_nGE_symm _).comp ((continuous_apply t).comp continuous_fst)) s
  · exact continuous_labInvE I _ continuous_snd

/-- **The E-side labels are a homeomorphism** `N_J(ℂ)^{an} ≅ N^I × N_I^+` (forward map `labEH`). -/
def labHomeoE : MPE I ≃ₜ (∀ t, (rigidFam n (Iv I) (Sv S)).H t) × NPlus n (Iv I) where
  toFun := labEH I S
  invFun := labInvEH I S
  left_inv := labInvEH_labEH I S
  right_inv := labEH_labInvEH I S
  continuous_toFun := continuous_labEH I S
  continuous_invFun := continuous_labInvEH I S
/-! ### The E-side space as a homotopy equivalence -/

/-- The target object space `X_S^I × N_I^+` of `rigidN`. -/
abbrev YE : Type := (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × NPlus n (Iv I)

/-- The singleton coordinates of the homotopy inverse: `sphE⁻¹` (`sphEHE` inverse) on `S`, the basepoint off `S`. -/
def gxE (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) : enBlock.Xr (Iv I t) :=
  if t ∈ Sv S then (sphEHE (Iv I t)).invFun (z t).1 else enBlock.ptR (Iv I t)

lemma rigid_liftJE (v : ∀ t : Fin n, enBlock.Xr (Iv I t)) (k : GPlus PE.G (extGrade (gradeOf (vecI I))))
    (hv : ∀ t, t ∉ Sv S → v t = enBlock.ptR (Iv I t)) :
    RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier))
      (show _ × _ from (show KPi fun s : JJ n => PE.X (gradeOf (vecI I) s) from
        liftJ (F := fun s => PE.X (gradeOf (vecI I) s)) v, k)) := by
  intro s hs
  obtain ⟨t, rfl⟩ := (eSucc n).surjective s
  exact (liftJ_eSucc (F := fun s => PE.X (gradeOf (vecI I) s)) v t).trans (hv t fun h => hs (succ_mem_up.2 h))

lemma gxE_notMem (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) (ht : t ∉ Sv S) :
    gxE I S z t = enBlock.ptR (Iv I t) := by
  simp [gxE, ht]

/-- The coordinate point of the inverse. -/
def gE0 (q : YE I S) : {y : YP PE n (gradeOf (vecI I)) // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} :=
  ⟨_, rigid_liftJE I S (gxE I S q.1) (labInvE I q.2) (gxE_notMem I S q.1)⟩

theorem continuous_gxE (t : Fin n) : Continuous fun q : YE I S => gxE I S q.1 t := by
  by_cases ht : t ∈ Sv S
  · simp only [gxE, ht]
    exact (sphEHE (Iv I t)).invFun.continuous.comp (continuous_subtype_val.comp ((continuous_apply t).comp continuous_fst))
  · simp only [gxE, ht]
    exact continuous_const

theorem continuous_gE0 : Continuous (gE0 I S) := by
  have := (rigidN n (Iv I) (Sv S)).cgX
  refine Continuous.subtype_mk ?_ _
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (_ × _) _).1 (Continuous.prodMk ?_ ?_)
  · exact continuous_toKPi _ fun s =>
      continuous_liftJ (F := fun s => PE.X (gradeOf (vecI I) s)) _ (continuous_gxE I S) s
  · exact continuous_labInvE I _ continuous_snd

/-- **The homotopy inverse** `X_S^I × N_I^+ → |O_I^E|_S` in coordinates. -/
def gE : C(YE I S, YSE I S) :=
  ⟨fun q => (gE0 I S q : YSE I S), by
    have := (rigidN n (Iv I) (Sv S)).cgX
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (YE I S)
      {y : YP PE n (gradeOf (vecI I)) // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} (gE0 I S)).1
      (continuous_gE0 I S)⟩

/-- The forward map `obEH` as a continuous map. -/
def fE : C(YSE I S, YE I S) := ⟨obEH I S, continuous_obEH I S⟩

/-- The singleton coordinates of a point of the E-side rigid locus. -/
abbrev yxE (y : YSE I S) (t : Fin n) : enBlock.Xr (Iv I t) :=
  yx PE n _ (show {y // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).1 (eSucc n t)

lemma yxE_notMem (y : YSE I S) (t : Fin n) (ht : t ∉ Sv S) : yxE I S y t = enBlock.ptR (Iv I t) :=
  (show {y // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).2 (eSucc n t)
    (fun h' => ht (succ_mem_up.1 h'))

theorem continuous_yxE (t : Fin n) : Continuous fun y : YSE I S => yxE I S y t :=
  (continuous_kpi_apply (eSucc n t)).comp (continuous_kprod_fst.comp (continuous_subtype_val.comp continuous_kspace_val))

lemma ysE_ext {a b : {y : YP PE n (gradeOf (vecI I)) // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y}}
    (h1 : ∀ t, yx PE n _ a.1 (eSucc n t) = yx PE n _ b.1 (eSucc n t))
    (h2 : yh PE n _ a.1 = yh PE n _ b.1) : a = b :=
  Subtype.ext (Prod.ext (funext fun s => by obtain ⟨t, rfl⟩ := (eSucc n).surjective s; exact h1 t) h2)

/-- The singleton coordinates of the homotopy `gE ∘ fE ≃ id`: the left homotopy of `sphEHE` on `S`, constant off
`S`. -/
def hxE (σ : unitInterval) (y : YSE I S) (t : Fin n) : enBlock.Xr (Iv I t) :=
  if t ∈ Sv S then (sphEHE (Iv I t)).left_inv.some (σ, yxE I S y t) else yxE I S y t

lemma hxE_notMem (σ : unitInterval) (y : YSE I S) (t : Fin n) (ht : t ∉ Sv S) :
    hxE I S σ y t = enBlock.ptR (Iv I t) := by
  simp only [hxE, ht]
  exact yxE_notMem I S y t ht

/-- The points of the homotopy `gE ∘ fE ≃ id`. -/
def LH0E (p : YSE I S × unitInterval) :
    {y : YP PE n (gradeOf (vecI I)) // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} :=
  ⟨_, rigid_liftJE I S (hxE I S p.2 p.1)
    (yh PE n _ (show {y // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} from p.1).1)
    (hxE_notMem I S p.2 p.1)⟩

theorem continuous_hxE (t : Fin n) : Continuous fun p : YSE I S × unitInterval => hxE I S p.2 p.1 t := by
  by_cases ht : t ∈ Sv S
  · simp only [hxE, ht]
    exact (sphEHE (Iv I t)).left_inv.some.continuous.comp
      (continuous_snd.prodMk ((continuous_yxE I S t).comp continuous_fst))
  · simp only [hxE, ht]
    exact (continuous_yxE I S t).comp continuous_fst

theorem continuous_LH0E : Continuous fun p : YSE I S × unitInterval => (show YSE I S from LH0E I S p) := by
  have := StableAdams.ArithmeticFractureSquare.Bar.uCompactlyGeneratedSpace_prod_I (YSE I S)
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (YSE I S × unitInterval)
    {y : YP PE n (gradeOf (vecI I)) // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} (LH0E I S)).1 ?_
  refine Continuous.subtype_mk ?_ _
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (_ × _) _).1 (Continuous.prodMk ?_ ?_)
  · exact continuous_toKPi _ fun s =>
      continuous_liftJ (F := fun s => PE.X (gradeOf (vecI I) s)) _ (continuous_hxE I S) s
  · exact continuous_kprod_snd.comp ((continuous_subtype_val.comp continuous_kspace_val).comp continuous_fst)

/-- **The homotopy `gE ∘ fE ≃ id`** on the E-side rigid locus. -/
def LHE : ((gE I S).comp (fE I S)).Homotopy (ContinuousMap.id (YSE I S)) where
  toFun p := (LH0E I S (p.2, p.1) : YSE I S)
  continuous_toFun := (continuous_LH0E I S).comp continuous_swap
  map_zero_left y := by
    refine ysE_ext I S (fun t => ?_) (labInvE_labPlusE I _).symm
    show liftJ (F := fun s => PE.X (gradeOf (vecI I) s)) (hxE I S 0 y) (eSucc n t) =
      liftJ (F := fun s => PE.X (gradeOf (vecI I) s)) (gxE I S (obE I S y)) (eSucc n t)
    refine (liftJ_eSucc (n := n) (F := fun s => PE.X (gradeOf (vecI I) s)) _ t).trans ?_
    refine Eq.trans ?_ (liftJ_eSucc (n := n) (F := fun s => PE.X (gradeOf (vecI I) s)) _ t).symm
    by_cases ht : t ∈ Sv S
    · simp only [hxE, gxE, ht, ite_true, ContinuousMap.Homotopy.apply_zero]
      show (sphEHE (Iv I t)).invFun ((sphEHE (Iv I t)).toFun (yxE I S y t)) = _
      rw [sphEHE_toFun]
      rfl
    · rw [hxE_notMem I S 0 y t ht]
      exact (gxE_notMem I S _ t ht).symm
  map_one_left y := by
    refine ysE_ext I S (fun t => ?_) rfl
    show liftJ (F := fun s => PE.X (gradeOf (vecI I) s)) (hxE I S 1 y) (eSucc n t) = yxE I S y t
    refine (liftJ_eSucc (n := n) (F := fun s => PE.X (gradeOf (vecI I) s)) _ t).trans ?_
    by_cases ht : t ∈ Sv S
    · simp only [hxE, ht, ite_true, ContinuousMap.Homotopy.apply_one]
      rfl
    · simp only [hxE, ht]
      rfl

/-- The singleton coordinates of the homotopy `fE ∘ gE ≃ id`: the right homotopy of `sphEHE` on `S`, constant off
`S`. -/
def hzE (σ : unitInterval) (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) : (rigidFam n (Iv I) (Sv S)).X t :=
  if ht : t ∈ Sv S then ⟨(sphEHE (Iv I t)).right_inv.some (σ, (z t).1), memS I S t ht _⟩ else z t

lemma hzE_pos (σ : unitInterval) (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) (ht : t ∈ Sv S) :
    (hzE I S σ z t).1 = (sphEHE (Iv I t)).right_inv.some (σ, (z t).1) :=
  congrArg Subtype.val (dite_eq_left_of_eq_true (eq_true ht))

lemma hzE_neg (σ : unitInterval) (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) (ht : t ∉ Sv S) :
    hzE I S σ z t = z t :=
  dite_eq_right_of_eq_false (eq_false ht)

theorem continuous_hzE (t : Fin n) : Continuous fun p : unitInterval × YE I S => hzE I S p.1 p.2.1 t := by
  by_cases ht : t ∈ Sv S
  · have h : (fun p : unitInterval × YE I S => hzE I S p.1 p.2.1 t) = fun p =>
        (⟨(sphEHE (Iv I t)).right_inv.some (p.1, (p.2.1 t).1), memS I S t ht _⟩ : (rigidFam n (Iv I) (Sv S)).X t) :=
      funext fun p => Subtype.ext (hzE_pos I S _ _ t ht)
    rw [h]
    exact ((sphEHE (Iv I t)).right_inv.some.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp ((continuous_apply t).comp (continuous_fst.comp continuous_snd))))).subtype_mk _
  · have h : (fun p : unitInterval × YE I S => hzE I S p.1 p.2.1 t) = fun p => p.2.1 t :=
      funext fun p => hzE_neg I S _ _ t ht
    rw [h]
    exact (continuous_apply t).comp (continuous_fst.comp continuous_snd)

/-- **The homotopy `fE ∘ gE ≃ id`** on `X_S^I × N_I^+`. -/
def RHE : ((fE I S).comp (gE I S)).Homotopy (ContinuousMap.id (YE I S)) where
  toFun p := (fun t => hzE I S p.1 p.2.1 t, p.2.2)
  continuous_toFun := (continuous_pi (continuous_hzE I S)).prodMk (continuous_snd.comp continuous_snd)
  map_zero_left q := by
    refine Prod.ext (funext fun t => Subtype.ext ?_) (labPlusE_labInvE I _).symm
    show (hzE I S 0 q.1 t).1 = sphE (Iv I t) (liftJ (n := n) (F := fun s => PE.X (gradeOf (vecI I) s))
      (gxE I S q.1) (eSucc n t))
    refine Eq.trans ?_ (congrArg (sphE (Iv I t))
      (liftJ_eSucc (n := n) (F := fun s => PE.X (gradeOf (vecI I) s)) (gxE I S q.1) t)).symm
    by_cases ht : t ∈ Sv S
    · rw [hzE_pos I S _ _ t ht, ContinuousMap.Homotopy.apply_zero]
      simp only [gxE, ht, ite_true]
      show (sphEHE (Iv I t)).toFun ((sphEHE (Iv I t)).invFun (q.1 t).1) = _
      rw [sphEHE_toFun]
    · rw [hzE_neg I S _ _ t ht, gxE_notMem I S _ t ht, sph_notMem I S q.1 t ht, sphE_ptR]
  map_one_left q := by
    refine Prod.ext (funext fun t => ?_) rfl
    by_cases ht : t ∈ Sv S
    · exact Subtype.ext ((hzE_pos I S _ _ t ht).trans (ContinuousMap.Homotopy.apply_one _ _))
    · exact hzE_neg I S _ _ t ht

/-- **The E-side rigid locus is homotopy equivalent to `X_S^I × N_I^+`** through `obEH`. -/
def obEHE : ContinuousMap.HomotopyEquiv (YSE I S) (YE I S) where
  toFun := fE I S
  invFun := gE I S
  left_inv := ⟨LHE I S⟩
  right_inv := ⟨RHE I S⟩


/-- **The E-side comparison is a rational homology isomorphism**: for every `n`, `I` and `S`,
`(cmpEHFun I S).singNerveMap : B(|O_I^E|_S, N_J(ℂ)^{an}) ⟶ B(X_S^I × N_I^+, N^I × N_I^+)` is a quasi-isomorphism of
rational singular chains. -/
theorem quasiIso_cmpEHFun :
    QuasiIso (SSet.chainComplexMap (cmpEHFun I S).singNerveMap StableAdams.ConnectiveComplexKTheory.ratCoeff) :=
  quasiIso_actHomFunctorM (actER I S) (rigidN n (Iv I) (Sv S)) (obEHR I S)
    ((continuous_obEH I S).comp (fibSHomeo enBlock enGroupConds (vecI I) (up (nz S.carrier))).continuous)
    (labEH I S) (continuous_labEH I S) (obEHR_act I S)
    ((fibSHomeo enBlock enGroupConds (vecI I) (up (nz S.carrier))).toHomotopyEquiv.trans (obEHE I S))
    (fun _ => rfl) (labHomeoE I S) (fun _ => rfl)



theorem quasiIso_chainComplexMap_rigidMap :
    QuasiIso (SSet.chainComplexMap (rigidMap n (Iv I) (Sv S)) StableAdams.ConnectiveComplexKTheory.ratCoeff) := by
  rw [quasiIso_iff]
  intro N
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_rigidMap n (Iv I) (Sv S) N

/-- **The literal `τ̃` map of singular action bars is a rational homology isomorphism**, for every `n`, `I`, `S`
(2-out-of-3 in `tau_rigidMap_square` with `quasiIso_cmpDHFun`, `quasiIso_cmpEHFun` and `isIso_rigidMap`). -/
theorem quasiIso_tauFun :
    QuasiIso (SSet.chainComplexMap (tauFun I S).singNerveMap StableAdams.ConnectiveComplexKTheory.ratCoeff) := by
  have hD := quasiIso_cmpDHFun I S
  have hE := quasiIso_cmpEHFun I S
  have hR := quasiIso_chainComplexMap_rigidMap I S
  have hsq := congrArg (fun f => SSet.chainComplexMap f StableAdams.ConnectiveComplexKTheory.ratCoeff) (tau_rigidMap_square I S)
  simp only [Functor.map_comp] at hsq
  have hER : QuasiIso (SSet.chainComplexMap (cmpEHFun I S).singNerveMap StableAdams.ConnectiveComplexKTheory.ratCoeff ≫
      SSet.chainComplexMap (rigidMap n (Iv I) (Sv S)) StableAdams.ConnectiveComplexKTheory.ratCoeff) := inferInstance
  have hcomp : QuasiIso (SSet.chainComplexMap (tauFun I S).singNerveMap StableAdams.ConnectiveComplexKTheory.ratCoeff ≫
      SSet.chainComplexMap (cmpDHFun I S).singNerveMap StableAdams.ConnectiveComplexKTheory.ratCoeff) := by
    rw [hsq]
    exact hER
  exact quasiIso_of_comp_right _ (SSet.chainComplexMap (cmpDHFun I S).singNerveMap StableAdams.ConnectiveComplexKTheory.ratCoeff)

end StableAdams.ArithmeticFractureSquare.DiskSphere
