module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.RigidReset
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.InverseImageLift
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Graded topological permutative categories as fixed-smash action data

For a graded topological permutative category `P` with **constant symmetry labels**
(`P.ConstantSymmetry`) and **pointed labels** (`PointedLabels P`: every label fixes the basepoint),
`P.toFixedSmash hC hpt : FixedSmashData` is the continuous fixed-smash action data with the
**same** underlying permutative category, `Vᵢ = Xⁱ`, `Mᵢ = Gᵢ`, the same basepoints, actions,
tensors and coordinate homeomorphisms, and fixed symmetry labels `sᵢⱼ` the constant labels. The
stronger separation and HEP conditions of `GradedTPC` are forgotten, not used. Compact generation of
each `Xⁱ` is derived from that of `Ob ≅ ∐ Xⁱ` (`cgX`).

* `toFixedSmash_toPermCat`: the underlying permutative categories agree by `rfl`, so forward May
  objects, May arrows and their reindexing are literally the same in both models;
* `grade_toFixedSmash`, `obEquiv_toFixedSmash`: grades and coordinates agree;
* `gradeI_of_rank`: a May object of singleton rank `I` lies in `FwdOb (toFixedSmash) (extGrade I)`.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification CategoryTheory Topology


namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

variable (P : GradedTPC.{0})

/-- Each `Xⁱ` is compactly generated, being a closed summand of `Ob ≅ ∐ Xⁱ`. -/
theorem cgX (i : ℕ) : UCompactlyGeneratedSpace.{0} (P.X i) := by
  haveI : UCompactlyGeneratedSpace.{0} P.Ob := P.cgOb
  haveI : UCompactlyGeneratedSpace.{0} (Σ j, P.X j) :=
    uCompactlyGeneratedSpace_of_coinduced P.obEquiv.continuous P.obEquiv.coinduced_eq.symm
  haveI := StableAdams.SimplicialSpaceRealization.uCompactlyGeneratedSpace_of_isClosed_subtype
    (isClosed_range_sigmaMk (σ := fun j => P.X j) (i := i))
  let e := (IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_sigmaMk (σ := fun j => P.X j) (i := i))
    sigma_mk_injective isClosedMap_sigmaMk).isEmbedding.toHomeomorph
  exact uCompactlyGeneratedSpace_of_coinduced e.symm.continuous e.symm.coinduced_eq.symm

variable {P}

/-- **Fixed-smash action data of a graded category with constant symmetry and pointed labels.** -/
def toFixedSmash (hC : P.ConstantSymmetry) (hpt : StableAdams.ConnectiveComplexKTheory.Graded.PointedLabels P) :
    FixedSmashData.{0} where
  toPermCat := P.toPermCat
  topOb := P.topOb
  topMor := P.topMor
  cgOb := P.cgOb
  cgMor := P.cgMor
  continuous_src := P.continuous_src
  continuous_tgt := P.continuous_tgt
  continuous_ident := P.continuous_ident
  continuous_comp := P.continuous_comp
  continuous_tensorOb := P.continuous_tensorOb
  continuous_tensorMor := P.continuous_tensorMor
  continuous_sym := P.continuous_sym
  V := P.X
  M := P.G
  pt := P.pt
  cgV := cgX P
  subsingleton_V_zero := P.subsingleton_X_zero
  subsingleton_M_zero := P.subsingleton_G_zero
  continuous_mul := P.continuous_mul
  act := P.act
  act_one := P.act_one
  act_mul := P.act_mul
  act_pt := hpt
  continuous_act := P.continuous_act
  obEquiv := P.obEquiv
  morEquiv := P.morEquiv
  src_eq := P.src_eq
  tgt_eq := P.tgt_eq
  ident_eq := P.ident_eq
  comp_eq := P.comp_eq
  tV := P.tX
  tM := P.tG
  tM_one := P.tG_one
  tM_mul := P.tG_mul
  continuous_tV := P.continuous_tX
  continuous_tM := P.continuous_tG
  collapse_left := P.collapse_left
  collapse_right := P.collapse_right
  unit_eq := P.unit_eq
  tensorOb_eq := P.tensorOb_eq
  tensorMor_eq := P.tensorMor_eq
  s := Classical.choose hC
  sym_eq a b := by
    rw [P.sym_eq, Classical.choose_spec hC]

variable (hC : P.ConstantSymmetry) (hpt : StableAdams.ConnectiveComplexKTheory.Graded.PointedLabels P)

theorem toFixedSmash_toPermCat : (toFixedSmash hC hpt).toPermCat = P.toPermCat := rfl

theorem grade_toFixedSmash (a : P.Ob) : (toFixedSmash hC hpt).grade a = P.grade a := rfl

theorem obEquiv_toFixedSmash (a : P.Ob) : (toFixedSmash hC hpt).obEquiv a = P.obEquiv a := rfl

theorem ptOb_toFixedSmash (k : ℕ) : (toFixedSmash hC hpt).ptOb k = P.obEquiv.symm ⟨k, P.pt k⟩ := rfl

/-- **Singleton rank `I` gives a forward object of grade `extGrade I`.** -/
theorem gradeI_of_rank {n : ℕ} (I : {t : Fin (n + 1) // t ≠ 0} → ℕ)
    (a : MayObj P.toPermCat (Fin (n + 1)) 0) (ha : ∀ t, P.grade (a.ob (single t)) = I t) :
    InversePair.GradeI (toFixedSmash hC hpt) (extGrade I) a := fun T => by
  change P.grade (a.ob T) = gradeSum (extGrade I) T
  rw [StableAdams.ConnectiveComplexKTheory.Graded.grade_mayOb P a T]
  exact congrArg (fun J => gradeSum (extGrade J) T) (funext ha)

end StableAdams.ConnectiveComplexKTheory.ForwardMay
