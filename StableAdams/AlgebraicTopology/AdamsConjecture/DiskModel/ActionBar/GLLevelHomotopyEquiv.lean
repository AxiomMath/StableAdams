module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLHigherLabels
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomologyInvariance
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The D-side comparison `cmpDHFun` is a rational homology isomorphism of singular action bars

* `kMap`, `kHomotopy`, **`kHomotopyEquiv`** (generic): k-ification preserves homotopy equivalences;
* `actLevelHE`, `actLevelHE_apply`, **`quasiIso_actHomFunctorM`** (generic): for an equivariant pair `(f, φ)` of
  monoid actions with `f` a homotopy equivalence of spaces and `φ` a homeomorphism, every nerve level
  `X ×_k Gᵖ → Y ×_k Hᵖ` is a homotopy equivalence, so the singular bars are rationally isomorphic;
* `continuous_glPtMulEquiv_symm`, **`glGE`** (`glGE_apply`, `continuous_glGE_symm`): the analytic labels
  `GL_i(ℂ)^{an} ≃* GL_i(ℂ)` with continuous inverse, all ranks; `unitGL`, `labInvD`, `labPlusD_labInvD`,
  `labInvD_labPlusD`, `continuous_labInvD`: the inverse of the higher labels;
* `liftJ` (`liftJ_eSucc`, `continuous_liftJ`): reindexing along `eSucc : Fin n ≃ JJ n`;
* `labInvDH`, **`labHomeoD`**: the D-side labels `G_J(ℂ)^{an} ≅ GL^I × GL_I^+` (forward `labDH`);
* `gxD`, `gD`, `LHD`, `RHD`, **`obDHE`**: the D-side rigid locus `Y_S ≃ₕ X_S^I × GL_I^+` (forward `obDH`), the inverse
  `sphD⁻¹` on `S` and the basepoint off `S`, the homotopies from `sphDHE` on `S` and constant off `S`;
* **`quasiIso_cmpDHFun`**: `(cmpDHFun I S).singNerveMap` is a rational homology isomorphism for every `n`, `I`, `S`.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

section kgen

open ContinuousMap

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The k-ification of a continuous map. -/
def kMap (f : C(X, Y)) : C(KSpace X, KSpace Y) :=
  ⟨fun x => show KSpace Y from f (show X from x), (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace X) Y _).1 (f.continuous.comp continuous_kspace_val)⟩

/-- The k-ification of a homotopy (`I × kX ≅ (kX × I)` is compactly generated). -/
def kHomotopy {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) : (kMap f₀).Homotopy (kMap f₁) where
  toFun p := show KSpace Y from H (p.1, show X from p.2)
  continuous_toFun := by
    have := StableAdams.ArithmeticFractureSquare.Bar.uCompactlyGeneratedSpace_prod_I (KSpace X)
    have h : Continuous fun q : KSpace X × unitInterval => (show KSpace Y from H (q.2, show X from q.1)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace X × unitInterval) Y _).1
        (H.continuous.comp (continuous_snd.prodMk (continuous_kspace_val.comp continuous_fst)))
    exact h.comp continuous_swap
  map_zero_left x := H.apply_zero (show X from x)
  map_one_left x := H.apply_one (show X from x)

/-- **k-ification preserves homotopy equivalences.** -/
def kHomotopyEquiv (e : X ≃ₕ Y) : KSpace X ≃ₕ KSpace Y where
  toFun := kMap e.toFun
  invFun := kMap e.invFun
  left_inv := ⟨kHomotopy e.left_inv.some⟩
  right_inv := ⟨kHomotopy e.right_inv.some⟩

end kgen
section levels

open ContinuousMap
open scoped Simplicial

variable {G H : Type} [Monoid G] [TopologicalSpace G] [Monoid H] [TopologicalSpace H]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (α : ContRightAction X G) (β : ContRightAction Y H)

/-- The level homotopy equivalence `X ×_k Gᵖ ≃ₕ Y ×_k Hᵖ` of an equivariant pair `(f ≃ₕ, φ ≃ₜ)`. -/
def actLevelHE (e : X ≃ₕ Y) (ψ : G ≃ₜ H) (p : ℕ) :
    ContinuousMap.HomotopyEquiv (α.actionCat.internalNerve.obj (op ⦋p⦌))
      (β.actionCat.internalNerve.obj (op ⦋p⦌)) :=
  (α.levelHomeomorph p).toHomotopyEquiv.trans
    ((kHomotopyEquiv (e.prodCongr (HomotopyEquiv.piCongrRight fun _ : Fin p => ψ.toHomotopyEquiv))).trans
      (β.levelHomeomorph p).symm.toHomotopyEquiv)

theorem actLevelHE_apply (f : X → Y) (hf : Continuous f) (φ : G →* H) (hφ : Continuous φ)
    (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) (e : X ≃ₕ Y) (he : ∀ x, e x = f x)
    (ψ : G ≃ₜ H) (hψ : ∀ g, ψ g = φ g) (p : ℕ) :
    ⇑(actLevelHE α β e ψ p).toFun =
      ⇑((actHomFunctorM α β f hf φ hφ hfφ).nerveMap.app (op ⦋p⦌)) := by
  funext F
  apply (β.levelHomeomorph p).injective
  change β.ofLevel (β.toLevel (e (α.ofLevel F).1, fun i => ψ ((α.ofLevel F).2 i))) =
    β.ofLevel ((actHomFunctorM α β f hf φ hφ hfφ).levelMap p F)
  rw [β.ofLevel_toLevel]
  exact Prod.ext (he _) (funext fun i => hψ _)

/-- **Rational invariance of action bars under an equivariant pair** `(f, φ)` with `f` a homotopy equivalence of
spaces and `φ` a homeomorphism (generic, monoid labels). -/
theorem quasiIso_actHomFunctorM (f : X → Y) (hf : Continuous f) (φ : G →* H) (hφ : Continuous φ)
    (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) (e : X ≃ₕ Y) (he : ∀ x, e x = f x)
    (ψ : G ≃ₜ H) (hψ : ∀ g, ψ g = φ g) :
    QuasiIso (SSet.chainComplexMap (actHomFunctorM α β f hf φ hφ hfφ).singNerveMap StableAdams.ConnectiveComplexKTheory.ratCoeff) :=
  StableAdams.ConnectiveComplexKTheory.quasiIso_singNerveMap_of_level_homotopyEquiv' _ (fun p => actLevelHE α β e ψ p)
    (fun p => actLevelHE_apply α β f hf φ hφ hfφ e he ψ hψ p)

end levels

theorem continuous_glPtMulEquiv_symm (k : ℕ) :
    Continuous fun M : GL (Fin k) ℂ => (glPtMulEquiv k).symm M := by
  refine (isOpenEmbedding_glPtEmb k).isInducing.continuous_iff.2 ?_
  refine continuous_pi fun ij => ?_
  have : (fun M : GL (Fin k) ℂ => glPtEmb k ((glPtMulEquiv k).symm M) ij) =
      fun M => ((M : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) ij.1 ij.2 := by
    funext M
    rw [← glPt_val_apply, MulEquiv.apply_symm_apply]
  rw [Function.comp_def, this]
  exact Units.continuous_val.matrix_elem ij.1 ij.2

instance subsingleton_PDGP_zero : Subsingleton (PDGL.GP 0) := PD.subsingleton_G_zero

instance subsingleton_matrixUnits_zero : Subsingleton (MatrixUnits 0) :=
  ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩

/-- **The analytic labels as a group isomorphism** `GL_i(ℂ)^{an} ≃* GL_i(ℂ)`, `g ↦ (M_gᵀ)⁻¹`. -/
def glGE : ∀ i, PDGL.GP i ≃* MatrixUnits i
  | 0 => { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
           right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _ }
  | m + 1 => (glPtMulEquiv (m + 1)).trans (glTI (m + 1))

theorem glGE_apply : ∀ i (g : PDGL.GP i), glGE i g = glG i g
  | 0, _ => Subsingleton.elim _ _
  | _ + 1, _ => rfl

theorem continuous_glGE_symm : ∀ i, Continuous (glGE i).symm
  | 0 => continuous_const
  | m + 1 => by
    have h : ∀ M, (glGE (m + 1)).symm M = (glPtMulEquiv (m + 1)).symm (glTI (m + 1) M) := fun _ => rfl
    rw [show ((glGE (m + 1)).symm : MatrixUnits (m + 1) → PDGL.GP (m + 1)) =
      fun M => (glPtMulEquiv (m + 1)).symm (glTI (m + 1) M) from funext h]
    exact (continuous_glPtMulEquiv_symm (m + 1)).comp (continuous_glTI (m + 1))
lemma castMU_glG_symm {a b : ℕ} (h1 : a = b) (h2 : b = a) (M : MatrixUnits b) :
    castMU h1 (glG a ((glGE a).symm (castMU h2 M))) = M := by
  subst h1
  rw [← glGE_apply, MulEquiv.apply_symm_apply]
  rfl

lemma glGE_symm_castMU {a b : ℕ} (h1 : a = b) (h2 : b = a) (g : PDGL.GP a) :
    (glGE a).symm (castMU h2 (castMU h1 (glG a g))) = g := by
  subst h1
  rw [← glGE_apply]
  exact (glGE a).symm_apply_apply g

/-- A matrix unit as a unit of the analytic labels. -/
def unitGL (i : ℕ) (M : MatrixUnits i) : UnitsV (PD.G i) :=
  Units.map (glGE i).symm.toMonoidHom (toUnits M)

lemma unitGL_val (i : ℕ) (M : MatrixUnits i) : UnitsV.val _ (unitGL i M) = (glGE i).symm M := rfl

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- **The inverse of the higher labels** `GL_I^+ → G_I^+`. -/
def labInvD (k : GLPlus n (Iv I)) : GPlus PD.G (extGrade (gradeOf (vecI I))) :=
  show ∀ T : HigherSubsets n, UnitsV (PD.G (gradeSum (extGrade (gradeOf (vecI I))) T.1)) from
    fun T => unitGL _ (castMU (gradeSum_eq_muI I T).symm (k (higherEquiv T)))

lemma labPlusD_labInvD_aux (k : GLPlus n (Iv I)) (T : HIdx n) (T' : HigherSubsets n) (hT : higherEquiv T' = T)
    (h1 : gradeSum (extGrade (gradeOf (vecI I))) T'.1 = StableAdams.ConnectiveComplexKTheory.muI (Iv I) T)
    (h2 : StableAdams.ConnectiveComplexKTheory.muI (Iv I) (higherEquiv T') = gradeSum (extGrade (gradeOf (vecI I))) T'.1) :
    castMU h1 (glG _ ((glGE _).symm (castMU h2 (k (higherEquiv T'))))) = k T := by
  subst hT
  exact castMU_glG_symm h1 h2 _

theorem labPlusD_labInvD (k : GLPlus n (Iv I)) : labPlusD I (labInvD I k) = k :=
  funext fun T => labPlusD_labInvD_aux I k T (higherEquiv.symm T) (Equiv.apply_symm_apply _ _) _ _

lemma labInvD_labPlusD_aux (h : GPlus PD.G (extGrade (gradeOf (vecI I)))) (T' T'' : HigherSubsets n)
    (hT : T'' = T')
    (h1 : gradeSum (extGrade (gradeOf (vecI I))) T''.1 = StableAdams.ConnectiveComplexKTheory.muI (Iv I) (higherEquiv T'))
    (h2 : StableAdams.ConnectiveComplexKTheory.muI (Iv I) (higherEquiv T') = gradeSum (extGrade (gradeOf (vecI I))) T'.1) :
    (glGE _).symm (castMU h2 (castMU h1 (glG _ (UnitsV.val _
      ((show ∀ T : HigherSubsets n, UnitsV (PD.G (gradeSum (extGrade (gradeOf (vecI I))) T.1)) from h) T''))))) =
      UnitsV.val _ ((show ∀ T : HigherSubsets n, UnitsV (PD.G (gradeSum (extGrade (gradeOf (vecI I))) T.1))
        from h) T') := by
  subst hT
  exact glGE_symm_castMU h1 h2 _

theorem labInvD_labPlusD (h : GPlus PD.G (extGrade (gradeOf (vecI I)))) : labInvD I (labPlusD I h) = h :=
  funext fun T' => Units.ext (labInvD_labPlusD_aux I h T' (higherEquiv.symm (higherEquiv T'))
    (Equiv.symm_apply_apply _ _) _ _)

theorem continuous_labInvD {W : Type} [TopologicalSpace W] [UCompactlyGeneratedSpace.{0} W]
    (q : W → GLPlus n (Iv I)) (hq : Continuous q) : Continuous fun w => labInvD I (q w) := by
  refine continuous_toKPi _ fun T => ?_
  refine (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff W _ _ (TopologicalSpace.induced Units.val inferInstance) _ _).1 ?_
  refine continuous_induced_rng.2 ?_
  exact (continuous_glGE_symm _).comp ((continuous_castMU _).comp ((continuous_apply _).comp hq))
/-! ### Reindexing `JJ n ≃ Fin n` -/

/-- A family over `Fin n`, transported to the nonzero indices `JJ n` along `eSucc`. -/
def liftJ {F : JJ n → Type} (v : ∀ t : Fin n, F (eSucc n t)) : ∀ s, F s :=
  fun s => (eSucc n).apply_symm_apply s ▸ v ((eSucc n).symm s)

lemma liftJ_aux {F : JJ n → Type} (v : ∀ t : Fin n, F (eSucc n t)) (t u : Fin n) (hu : u = t)
    (h : eSucc n u = eSucc n t) : (h ▸ v u : F (eSucc n t)) = v t := by
  subst hu; rfl

@[simp] lemma liftJ_eSucc {F : JJ n → Type} (v : ∀ t : Fin n, F (eSucc n t)) (t : Fin n) :
    liftJ v (eSucc n t) = v t :=
  liftJ_aux v t _ ((eSucc n).symm_apply_apply t) ((eSucc n).apply_symm_apply _)

lemma continuous_liftJ {F : JJ n → Type} [∀ s, TopologicalSpace (F s)] {W : Type} [TopologicalSpace W]
    (v : W → ∀ t : Fin n, F (eSucc n t)) (hv : ∀ t, Continuous fun w => v w t) (s : JJ n) :
    Continuous fun w => liftJ (v w) s := by
  obtain ⟨t, rfl⟩ := (eSucc n).surjective s
  simp only [liftJ_eSucc]
  exact hv t
/-! ### The D-side labels as a homeomorphism -/

/-- The inverse of the D-side labels `(z, k) ↦ ((glG⁻¹ z_t)_t, labInvD k)`. -/
def labInvDH (m : (∀ t, (rigidFam n (Iv I) (Sv S)).G t) × GLPlus n (Iv I)) : MPD I :=
  show _ × _ from
    (show KPi fun s : JJ n => PD.G (gradeOf (vecI I) s) from
      liftJ (F := fun s => PD.G (gradeOf (vecI I) s)) fun t => (glGE (Iv I t)).symm (m.1 t), labInvD I m.2)

theorem labInvDH_labDH (m : MPD I) : labInvDH I S (labDH I S m) = m := by
  refine Prod.ext ?_ (labInvD_labPlusD I _)
  funext s
  obtain ⟨t, rfl⟩ := (eSucc n).surjective s
  refine (liftJ_eSucc (F := fun s => PD.G (gradeOf (vecI I) s))
    (fun t => (glGE (Iv I t)).symm ((labDH I S m).1 t)) t).trans ?_
  exact (congrArg (glGE (Iv I t)).symm (glGE_apply _ _).symm).trans ((glGE _).symm_apply_apply _)

theorem labDH_labInvDH (m : (∀ t, (rigidFam n (Iv I) (Sv S)).G t) × GLPlus n (Iv I)) :
    labDH I S (labInvDH I S m) = m := by
  refine Prod.ext ?_ (labPlusD_labInvD I _)
  funext t
  refine (congrArg (glG (Iv I t)) (liftJ_eSucc (F := fun s => PD.G (gradeOf (vecI I) s))
    (fun t => (glGE (Iv I t)).symm (m.1 t)) t)).trans ?_
  exact (glGE_apply _ _).symm.trans ((glGE _).apply_symm_apply (m.1 t))

theorem continuous_labInvDH : Continuous (labInvDH I S) := by
  have := (rigidGL n (Iv I) (Sv S)).cgG
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (_ × _) _).1 (Continuous.prodMk ?_ ?_)
  · refine continuous_toKPi _ fun s => ?_
    exact continuous_liftJ (F := fun s => PD.G (gradeOf (vecI I) s)) _
      (fun t => (continuous_glGE_symm _).comp ((continuous_apply t).comp continuous_fst)) s
  · exact continuous_labInvD I _ continuous_snd

/-- **The D-side labels are a homeomorphism** `G_J(ℂ)^{an} ≅ GL^I × GL_I^+` (forward map `labDH`). -/
def labHomeoD : MPD I ≃ₜ (∀ t, (rigidFam n (Iv I) (Sv S)).G t) × GLPlus n (Iv I) where
  toFun := labDH I S
  invFun := labInvDH I S
  left_inv := labInvDH_labDH I S
  right_inv := labDH_labInvDH I S
  continuous_toFun := continuous_labDH I S
  continuous_invFun := continuous_labInvDH I S
/-! ### The D-side space as a homotopy equivalence -/

/-- The target object space `X_S^I × GL_I^+` of `rigidGL`. -/
abbrev YD : Type := (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × GLPlus n (Iv I)

/-- The singleton coordinates of the homotopy inverse: `sphD⁻¹` on `S`, the basepoint off `S`. -/
def gxD (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) : dglBlock.Xr (Iv I t) :=
  if t ∈ Sv S then (sphDHE (Iv I t)).invFun (z t).1 else dglBlock.ptR (Iv I t)

lemma rigid_liftJ (v : ∀ t : Fin n, dglBlock.Xr (Iv I t)) (k : GPlus PD.G (extGrade (gradeOf (vecI I))))
    (hv : ∀ t, t ∉ Sv S → v t = dglBlock.ptR (Iv I t)) :
    RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier))
      (show _ × _ from (show KPi fun s : JJ n => PD.X (gradeOf (vecI I) s) from
        liftJ (F := fun s => PD.X (gradeOf (vecI I) s)) v, k)) := by
  intro s hs
  obtain ⟨t, rfl⟩ := (eSucc n).surjective s
  exact (liftJ_eSucc (F := fun s => PD.X (gradeOf (vecI I) s)) v t).trans (hv t fun h => hs (succ_mem_up.2 h))

lemma gxD_notMem (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) (ht : t ∉ Sv S) :
    gxD I S z t = dglBlock.ptR (Iv I t) := by
  simp [gxD, ht]

/-- The coordinate point of the inverse. -/
def gD0 (q : YD I S) : {y : YP PD n (gradeOf (vecI I)) // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} :=
  ⟨_, rigid_liftJ I S (gxD I S q.1) (labInvD I q.2) (gxD_notMem I S q.1)⟩

theorem continuous_gxD (t : Fin n) : Continuous fun q : YD I S => gxD I S q.1 t := by
  by_cases ht : t ∈ Sv S
  · simp only [gxD, ht]
    exact (sphDHE (Iv I t)).invFun.continuous.comp (continuous_subtype_val.comp ((continuous_apply t).comp continuous_fst))
  · simp only [gxD, ht]
    exact continuous_const

theorem continuous_gD0 : Continuous (gD0 I S) := by
  have := (rigidGL n (Iv I) (Sv S)).cgX
  refine Continuous.subtype_mk ?_ _
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (_ × _) _).1 (Continuous.prodMk ?_ ?_)
  · exact continuous_toKPi _ fun s =>
      continuous_liftJ (F := fun s => PD.X (gradeOf (vecI I) s)) _ (continuous_gxD I S) s
  · exact continuous_labInvD I _ continuous_snd

/-- **The homotopy inverse** `X_S^I × GL_I^+ → |O_I|_S` in coordinates. -/
def gD : C(YD I S, YSD I S) :=
  ⟨fun q => (gD0 I S q : YSD I S), by
    have := (rigidGL n (Iv I) (Sv S)).cgX
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (YD I S)
      {y : YP PD n (gradeOf (vecI I)) // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} (gD0 I S)).1
      (continuous_gD0 I S)⟩

/-- The forward map `obDH` as a continuous map. -/
def fD : C(YSD I S, YD I S) := ⟨obDH I S, continuous_obDH I S⟩

/-- The singleton coordinates of a point of the D-side rigid locus. -/
abbrev yxD (y : YSD I S) (t : Fin n) : dglBlock.Xr (Iv I t) :=
  yx PD n _ (show {y // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).1 (eSucc n t)

lemma yxD_notMem (y : YSD I S) (t : Fin n) (ht : t ∉ Sv S) : yxD I S y t = dglBlock.ptR (Iv I t) :=
  (show {y // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).2 (eSucc n t)
    (fun h' => ht (succ_mem_up.1 h'))

theorem continuous_yxD (t : Fin n) : Continuous fun y : YSD I S => yxD I S y t :=
  (continuous_kpi_apply (eSucc n t)).comp (continuous_kprod_fst.comp (continuous_subtype_val.comp continuous_kspace_val))

lemma ysD_ext {a b : {y : YP PD n (gradeOf (vecI I)) // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y}}
    (h1 : ∀ t, yx PD n _ a.1 (eSucc n t) = yx PD n _ b.1 (eSucc n t))
    (h2 : yh PD n _ a.1 = yh PD n _ b.1) : a = b :=
  Subtype.ext (Prod.ext (funext fun s => by obtain ⟨t, rfl⟩ := (eSucc n).surjective s; exact h1 t) h2)

lemma sph_notMem (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) (ht : t ∉ Sv S) :
    (z t).1 = sphBase (Iv I t) := by
  have h := (z t).2
  simp only [sphSet, ht, decide_false] at h
  exact h

/-- The singleton coordinates of the homotopy `gD ∘ fD ≃ id`: the left homotopy of `sphDHE` on `S`, constant off
`S`. -/
def hxD (σ : unitInterval) (y : YSD I S) (t : Fin n) : dglBlock.Xr (Iv I t) :=
  if t ∈ Sv S then (sphDHE (Iv I t)).left_inv.some (σ, yxD I S y t) else yxD I S y t

lemma hxD_notMem (σ : unitInterval) (y : YSD I S) (t : Fin n) (ht : t ∉ Sv S) :
    hxD I S σ y t = dglBlock.ptR (Iv I t) := by
  simp only [hxD, ht]
  exact yxD_notMem I S y t ht

/-- The points of the homotopy `gD ∘ fD ≃ id`. -/
def LH0 (p : YSD I S × unitInterval) :
    {y : YP PD n (gradeOf (vecI I)) // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} :=
  ⟨_, rigid_liftJ I S (hxD I S p.2 p.1)
    (yh PD n _ (show {y // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} from p.1).1)
    (hxD_notMem I S p.2 p.1)⟩

theorem continuous_hxD (t : Fin n) : Continuous fun p : YSD I S × unitInterval => hxD I S p.2 p.1 t := by
  by_cases ht : t ∈ Sv S
  · simp only [hxD, ht]
    exact (sphDHE (Iv I t)).left_inv.some.continuous.comp
      (continuous_snd.prodMk ((continuous_yxD I S t).comp continuous_fst))
  · simp only [hxD, ht]
    exact (continuous_yxD I S t).comp continuous_fst

theorem continuous_LH0 : Continuous fun p : YSD I S × unitInterval => (show YSD I S from LH0 I S p) := by
  have := StableAdams.ArithmeticFractureSquare.Bar.uCompactlyGeneratedSpace_prod_I (YSD I S)
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (YSD I S × unitInterval)
    {y : YP PD n (gradeOf (vecI I)) // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} (LH0 I S)).1 ?_
  refine Continuous.subtype_mk ?_ _
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (_ × _) _).1 (Continuous.prodMk ?_ ?_)
  · exact continuous_toKPi _ fun s =>
      continuous_liftJ (F := fun s => PD.X (gradeOf (vecI I) s)) _ (continuous_hxD I S) s
  · exact continuous_kprod_snd.comp ((continuous_subtype_val.comp continuous_kspace_val).comp continuous_fst)

/-- **The homotopy `gD ∘ fD ≃ id`** on the D-side rigid locus. -/
def LHD : ((gD I S).comp (fD I S)).Homotopy (ContinuousMap.id (YSD I S)) where
  toFun p := (LH0 I S (p.2, p.1) : YSD I S)
  continuous_toFun := (continuous_LH0 I S).comp continuous_swap
  map_zero_left y := by
    refine ysD_ext I S (fun t => ?_) (labInvD_labPlusD I _).symm
    show liftJ (F := fun s => PD.X (gradeOf (vecI I) s)) (hxD I S 0 y) (eSucc n t) =
      liftJ (F := fun s => PD.X (gradeOf (vecI I) s)) (gxD I S (obD I S y)) (eSucc n t)
    refine (liftJ_eSucc (n := n) (F := fun s => PD.X (gradeOf (vecI I) s)) _ t).trans ?_
    refine Eq.trans ?_ (liftJ_eSucc (n := n) (F := fun s => PD.X (gradeOf (vecI I) s)) _ t).symm
    by_cases ht : t ∈ Sv S
    · simp only [hxD, gxD, ht, ite_true, ContinuousMap.Homotopy.apply_zero]
      show (sphDHE (Iv I t)).invFun ((sphDHE (Iv I t)).toFun (yxD I S y t)) = _
      rw [sphDHE_toFun]
      rfl
    · rw [hxD_notMem I S 0 y t ht]
      exact (gxD_notMem I S _ t ht).symm
  map_one_left y := by
    refine ysD_ext I S (fun t => ?_) rfl
    show liftJ (F := fun s => PD.X (gradeOf (vecI I) s)) (hxD I S 1 y) (eSucc n t) = yxD I S y t
    refine (liftJ_eSucc (n := n) (F := fun s => PD.X (gradeOf (vecI I) s)) _ t).trans ?_
    by_cases ht : t ∈ Sv S
    · simp only [hxD, ht, ite_true, ContinuousMap.Homotopy.apply_one]
      rfl
    · simp only [hxD, ht]
      rfl

lemma memS (t : Fin n) (ht : t ∈ Sv S) (x : SphT (Iv I t)) : x ∈ sphSet (Iv I t) (decide (t ∈ Sv S)) := by
  rw [decide_eq_true ht]; exact Set.mem_univ _

/-- The singleton coordinates of the homotopy `fD ∘ gD ≃ id`: the right homotopy of `sphDHE` on `S`, constant off
`S`. -/
def hzD (σ : unitInterval) (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) : (rigidFam n (Iv I) (Sv S)).X t :=
  if ht : t ∈ Sv S then ⟨(sphDHE (Iv I t)).right_inv.some (σ, (z t).1), memS I S t ht _⟩ else z t

lemma hzD_pos (σ : unitInterval) (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) (ht : t ∈ Sv S) :
    (hzD I S σ z t).1 = (sphDHE (Iv I t)).right_inv.some (σ, (z t).1) :=
  congrArg Subtype.val (dite_eq_left_of_eq_true (eq_true ht))

lemma hzD_neg (σ : unitInterval) (z : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) (ht : t ∉ Sv S) :
    hzD I S σ z t = z t :=
  dite_eq_right_of_eq_false (eq_false ht)

theorem continuous_hzD (t : Fin n) : Continuous fun p : unitInterval × YD I S => hzD I S p.1 p.2.1 t := by
  by_cases ht : t ∈ Sv S
  · have h : (fun p : unitInterval × YD I S => hzD I S p.1 p.2.1 t) = fun p =>
        (⟨(sphDHE (Iv I t)).right_inv.some (p.1, (p.2.1 t).1), memS I S t ht _⟩ : (rigidFam n (Iv I) (Sv S)).X t) :=
      funext fun p => Subtype.ext (hzD_pos I S _ _ t ht)
    rw [h]
    exact ((sphDHE (Iv I t)).right_inv.some.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp ((continuous_apply t).comp (continuous_fst.comp continuous_snd))))).subtype_mk _
  · have h : (fun p : unitInterval × YD I S => hzD I S p.1 p.2.1 t) = fun p => p.2.1 t :=
      funext fun p => hzD_neg I S _ _ t ht
    rw [h]
    exact (continuous_apply t).comp (continuous_fst.comp continuous_snd)

/-- **The homotopy `fD ∘ gD ≃ id`** on `X_S^I × GL_I^+`. -/
def RHD : ((fD I S).comp (gD I S)).Homotopy (ContinuousMap.id (YD I S)) where
  toFun p := (fun t => hzD I S p.1 p.2.1 t, p.2.2)
  continuous_toFun := (continuous_pi (continuous_hzD I S)).prodMk (continuous_snd.comp continuous_snd)
  map_zero_left q := by
    refine Prod.ext (funext fun t => Subtype.ext ?_) (labPlusD_labInvD I _).symm
    show (hzD I S 0 q.1 t).1 = sphD (Iv I t) (liftJ (n := n) (F := fun s => PD.X (gradeOf (vecI I) s))
      (gxD I S q.1) (eSucc n t))
    refine Eq.trans ?_ (congrArg (sphD (Iv I t))
      (liftJ_eSucc (n := n) (F := fun s => PD.X (gradeOf (vecI I) s)) (gxD I S q.1) t)).symm
    by_cases ht : t ∈ Sv S
    · rw [hzD_pos I S _ _ t ht, ContinuousMap.Homotopy.apply_zero]
      simp only [gxD, ht, ite_true]
      show (sphDHE (Iv I t)).toFun ((sphDHE (Iv I t)).invFun (q.1 t).1) = _
      rw [sphDHE_toFun]
    · rw [hzD_neg I S _ _ t ht, gxD_notMem I S _ t ht, sph_notMem I S q.1 t ht, sphD_ptR]
  map_one_left q := by
    refine Prod.ext (funext fun t => ?_) rfl
    by_cases ht : t ∈ Sv S
    · exact Subtype.ext ((hzD_pos I S _ _ t ht).trans (ContinuousMap.Homotopy.apply_one _ _))
    · exact hzD_neg I S _ _ t ht

/-- **The D-side rigid locus is homotopy equivalent to `X_S^I × GL_I^+`** through `obDH`. -/
def obDHE : ContinuousMap.HomotopyEquiv (YSD I S) (YD I S) where
  toFun := fD I S
  invFun := gD I S
  left_inv := ⟨LHD I S⟩
  right_inv := ⟨RHD I S⟩

/-- **The D-side comparison is a rational homology isomorphism**: for every `n`, `I` and `S`,
`(cmpDHFun I S).singNerveMap : B(|O_I|_S, G_J(ℂ)^{an}) ⟶ B(X_S^I × GL_I^+, GL^I × GL_I^+)` is a quasi-isomorphism of
rational singular chains. -/
theorem quasiIso_cmpDHFun :
    QuasiIso (SSet.chainComplexMap (cmpDHFun I S).singNerveMap StableAdams.ConnectiveComplexKTheory.ratCoeff) :=
  quasiIso_actHomFunctorM (actDR I S) (rigidGL n (Iv I) (Sv S)) (obDHR I S)
    ((continuous_obDH I S).comp (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier))).continuous)
    (labDH I S) (continuous_labDH I S) (obDHR_act I S)
    ((fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier))).toHomotopyEquiv.trans (obDHE I S))
    (fun _ => rfl) (labHomeoD I S) (fun _ => rfl)

end StableAdams.ArithmeticFractureSquare.DiskSphere
