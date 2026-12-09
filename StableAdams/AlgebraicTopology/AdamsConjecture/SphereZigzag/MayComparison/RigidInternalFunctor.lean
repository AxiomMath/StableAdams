module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.InternalFunctor
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.ActionCategory
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.IsoOfHomeomorph
import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.WeakHausdorff
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized rigid sections as continuous internal functors

For a block presentation with group conditions, value-unit inversion and pointed labels
(unconditional for the realized `(E, N)` and `(D, GL)` systems, `RealizedPointed`), and a pointed
subset `S`:

* `OIQS S`: the `S`-rigid locus of `|O_I|` (singleton coordinates outside `S` are basepoints), k-ified;
* `realActS`: the realized action of `G_J` restricted to it (target closure from pointed labels);
* `fiberFunctorS`: `|O_I|_S ⋊ G_J ≅ (X^J ×_k G_J^+)_S ⋊ G_J` (homeomorphic on objects and arrows);
* **`realRigidK`**: the continuous internal functor `|O_I|_S ⋊ G_J ⟶ 𝒜_J^S(𝐧)` (forward rigid
  section, kified subspace topologies), `realRigidK_obMap` (`= oIToMay`), `realRigidK_morMap`
  (`= oIArrM`), and **`isIso_realRigidK_nerve`**.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels (B.RR hG)) (S : RigidSubset (Fin (n + 1)) 0)

/-- The `S`-rigid locus of `|O_I|`, k-ified. -/
abbrev OIQS : Type := KSpace {y : OIQ P I // RigidY (B.RR hG) n (gradeOf I) S (B.oIFiber hG I y)}

/-- The rigid locus of `|O_I|` (before k-ification). -/
abbrev OIS0 : Type := {y : OIQ P I // RigidY (B.RR hG) n (gradeOf I) S (B.oIFiber hG I y)}

/-- The rigid coordinate locus (before k-ification). -/
abbrev YS0 : Type := {y : YP (B.RR hG) n (gradeOf I) // RigidY (B.RR hG) n (gradeOf I) S y}

/-- `|O_I|_S ≅ (X^J ×_k G_J^+)_S` before k-ification. -/
def subHomeo : OIS0 B hG I S ≃ₜ YS0 B hG I S :=
  (B.oIFiber hG I).subtype fun _ => Iff.rfl

/-- `|O_I|_S ≃ₜ (X^J ×_k G_J^+)_S`. -/
def fibSHomeo : OIQS B hG I S ≃ₜ YS (B.RR hG) n (gradeOf I) S where
  toFun y := show YS0 B hG I S from subHomeo B hG I S (show OIS0 B hG I S from y)
  invFun y := show OIS0 B hG I S from (subHomeo B hG I S).symm (show YS0 B hG I S from y)
  left_inv y := (subHomeo B hG I S).symm_apply_apply (show OIS0 B hG I S from y)
  right_inv y := (subHomeo B hG I S).apply_symm_apply (show YS0 B hG I S from y)
  continuous_toFun := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨_, (subHomeo B hG I S).continuous⟩
  continuous_invFun := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨_, (subHomeo B hG I S).symm.continuous⟩

variable (hWY : IsWeakHausdorff (YP (B.RR hG) n (gradeOf I))) (hWM : IsWeakHausdorff (MP (B.RR hG) n (gradeOf I)))

/-- The realized rigid action, transported from the coordinate rigid action `gAct`. -/
def actS (y : OIQS B hG I S) (m : MJ B hG I) : OIQS B hG I S :=
  (fibSHomeo B hG I S).symm (gAct (B.RR hG) n (gradeOf I) S hpt (fibSHomeo B hG I S y) m)

theorem actS_one (y : OIQS B hG I S) : actS B hG I hpt S y 1 = y := by
  apply (fibSHomeo B hG I S).injective
  rw [actS, Homeomorph.apply_symm_apply]
  exact Subtype.ext (Prod.ext (funext fun t => (B.RR hG).act_one _ _) (funext fun T => mul_one _))

theorem actS_mul (y : OIQS B hG I S) (g h : MJ B hG I) :
    actS B hG I hpt S y (g * h) = actS B hG I hpt S (actS B hG I hpt S y g) h := by
  apply (fibSHomeo B hG I S).injective
  rw [actS, actS, actS, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact Subtype.ext (Prod.ext (funext fun t => (B.RR hG).act_mul _ _ _ _) (funext fun T => (mul_assoc _ _ _).symm))

theorem fibSHomeo_val (z : OIQS B hG I S) :
    (show YS0 B hG I S from fibSHomeo B hG I S z).1 = B.oIFiber hG I (show OIS0 B hG I S from z).1 := rfl

/-- The rigid action is the realized action on underlying points. -/
theorem actS_val (y : OIQS B hG I S) (m : MJ B hG I) :
    (show OIS0 B hG I S from actS B hG I hpt S y m).1 = actM B hG (show OIS0 B hG I S from y).1 m := by
  apply (B.oIFiber hG I).injective
  rw [oIFiber_actM, ← fibSHomeo_val, actS, Homeomorph.apply_symm_apply]
  rfl

/-- The underlying pair. -/
def pairQ (p : KSpace (OIQS B hG I S × MJ B hG I)) : KSpace (OIQ P I × MJ B hG I) :=
  show OIQ P I × MJ B hG I from ((show OIS0 B hG I S from (show OIQS B hG I S × MJ B hG I from p).1).1,
    (show OIQS B hG I S × MJ B hG I from p).2)

theorem continuous_pairQ : Continuous (pairQ B hG I S) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (OIQ P I × MJ B hG I) _).1
    ((continuous_subtype_val.comp (continuous_kspace_val.comp (continuous_fst.comp continuous_kspace_val))).prodMk
      (continuous_snd.comp continuous_kspace_val))

include hV in
theorem continuous_actS :
    Continuous fun p : KSpace (OIQS B hG I S × MJ B hG I) =>
      actS B hG I hpt S (show OIQS B hG I S × MJ B hG I from p).1 (show OIQS B hG I S × MJ B hG I from p).2 := by
  have h1 : Continuous fun p : KSpace (OIQS B hG I S × MJ B hG I) =>
      actM B hG (show OIQ P I × MJ B hG I from pairQ B hG I S p).1 (show OIQ P I × MJ B hG I from pairQ B hG I S p).2 :=
    (realAct B hG I hV).continuous_act.comp (continuous_pairQ B hG I S)
  have hval : Continuous fun p : KSpace (OIQS B hG I S × MJ B hG I) =>
      (show OIS0 B hG I S from actS B hG I hpt S (show OIQS B hG I S × MJ B hG I from p).1
        (show OIQS B hG I S × MJ B hG I from p).2).1 :=
    h1.congr fun p => (actS_val B hG I hpt S _ _).symm
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (OIS0 B hG I S) _).1 (hval.subtype_mk _)

/-- **The realized rigid action** of `G_J` on `|O_I|_S`. -/
def realActS : ContRightAction (OIQS B hG I S) (MJ B hG I) where
  act := actS B hG I hpt S
  act_one := actS_one B hG I hpt S
  act_mul := actS_mul B hG I hpt S
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_injective (gCoord (B.RR hG) n (gradeOf I) S hpt hWY hWM).whX
    (fibSHomeo B hG I S).continuous (fibSHomeo B hG I S).injective
  whG := hWM
  continuous_mul := (gCoord (B.RR hG) n (gradeOf I) S hpt hWY hWM).continuous_mul
  continuous_act := continuous_actS B hG I hV hpt S

/-- Arrows. -/
def fibSMor : KSpace (OIQS B hG I S × MJ B hG I) ≃ₜ KSpace (YS (B.RR hG) n (gradeOf I) S × MJ B hG I) where
  toFun p := show YS (B.RR hG) n (gradeOf I) S × MJ B hG I from
    (fibSHomeo B hG I S (show OIQS B hG I S × MJ B hG I from p).1, (show OIQS B hG I S × MJ B hG I from p).2)
  invFun p := show OIQS B hG I S × MJ B hG I from
    ((fibSHomeo B hG I S).symm (show YS (B.RR hG) n (gradeOf I) S × MJ B hG I from p).1,
      (show YS (B.RR hG) n (gradeOf I) S × MJ B hG I from p).2)
  left_inv p := Prod.ext ((fibSHomeo B hG I S).symm_apply_apply _) rfl
  right_inv p := Prod.ext ((fibSHomeo B hG I S).apply_symm_apply _) rfl
  continuous_toFun := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _
    (YS (B.RR hG) n (gradeOf I) S × MJ B hG I) _).1
    (((fibSHomeo B hG I S).continuous.comp (continuous_fst.comp continuous_kspace_val)).prodMk
      (continuous_snd.comp continuous_kspace_val))
  continuous_invFun := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (OIQS B hG I S × MJ B hG I) _).1
    (((fibSHomeo B hG I S).symm.continuous.comp (continuous_fst.comp continuous_kspace_val)).prodMk
      (continuous_snd.comp continuous_kspace_val))

/-- **The rigid fibre isomorphism** `|O_I|_S ⋊ G_J ≅ (X^J ×_k G_J^+)_S ⋊ G_J`. -/
def fiberFunctorS : ContArrowFunctor (realActS B hG I hV hpt S hWY hWM).actionCat
    (gCoord (B.RR hG) n (gradeOf I) S hpt hWY hWM).actionCat where
  obMap := fibSHomeo B hG I S
  morMap := fibSMor B hG I S
  continuous_obMap := (fibSHomeo B hG I S).continuous
  continuous_morMap := (fibSMor B hG I S).continuous
  src_morMap _ := rfl
  tgt_morMap p := ((fibSHomeo B hG I S).apply_symm_apply (gAct (B.RR hG) n (gradeOf I) S hpt
    (fibSHomeo B hG I S (show OIQS B hG I S × MJ B hG I from p).1) (show OIQS B hG I S × MJ B hG I from p).2)).symm
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- **The realized rigid section as a continuous internal functor** `|O_I|_S ⋊ G_J ⟶ 𝒜_J^S(𝐧)`. -/
def realRigidK : ContArrowFunctor (realActS B hG I hV hpt S hWY hWM).actionCat (rigidMay (B.RR hG) n (gradeOf I) S) :=
  (fiberFunctorS B hG I hV hpt S hWY hWM).comp
    (inverseOf (mayCoordFunctor hV hpt hWY hWM) (obHomeo hV) (morHomeo hV hpt) (fun _ => rfl) (fun _ => rfl))

theorem realRigidK_obMap (y : OIQS B hG I S) :
    (show rigidSet (B.RR hG) n (gradeOf I) S from (realRigidK B hG I hV hpt S hWY hWM).obMap y).1 =
      B.oIToMay hG I hV (show OIS0 B hG I S from y).1 := by
  change ((B.RR hG).gradedObHomeomorph n hV).symm ⟨gradeOf I, (show YS0 B hG I S from fibSHomeo B hG I S y).1⟩ = _
  rw [fibSHomeo_val]
  rfl

theorem realRigidK_morMap (p : KSpace (OIQS B hG I S × MJ B hG I)) :
    (show subMor (mayCat (B.RR hG) n) (rigidSet (B.RR hG) n (gradeOf I) S) from
        (realRigidK B hG I hV hpt S hWY hWM).morMap p).1 =
      oIArrM B hG hV (show OIS0 B hG I S from (show OIQS B hG I S × MJ B hG I from p).1).1
        (show OIQS B hG I S × MJ B hG I from p).2 := by
  change ((B.RR hG).gradedMorHomeomorph n hV).symm ⟨gradeOf I, show (B.RR hG).MorPiece (gradeOf I) from
    ((show YS0 B hG I S from fibSHomeo B hG I S (show OIQS B hG I S × MJ B hG I from p).1).1,
      (show OIQS B hG I S × MJ B hG I from p).2)⟩ = _
  rw [fibSHomeo_val]
  rfl

/-- **The realized rigid section is a singular-nerve isomorphism.** -/
theorem isIso_realRigidK_nerve : IsIso (realRigidK B hG I hV hpt S hWY hWM).singNerveMap :=
  isIso_singNerveMap_of_homeomorph _ ((fibSHomeo B hG I S).trans (obHomeo hV).symm)
    ((fibSMor B hG I S).trans (morHomeo hV hpt).symm) (fun _ => rfl) (fun _ => rfl)

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
