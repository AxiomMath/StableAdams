module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.CollapseQuotient.NoCollapse
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.SectionVertex
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.TopologicalGL
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.ZeroGrade
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.HomotopyFiberCriterion
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.DerivedFiber
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.FiberwiseHomotopy
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.AnodynePullbackClosure
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Clause (3) of the topological GL row on empty and all-zero blocks, at every positive grade

For `A = glDiskRigidSections (singularAnalyticRealization 𝟭) eT`, a positive grade `I ≠ 0`, a pointed `d` and a block `U` closed under the fibres of `d`
(`t ∈ U, t ≠ 0 ⇒ d t ≠ 0` and every `a` with `d a = d t` lies in `U`, e.g. `U = T_s = d⁻¹{s} ∪ {0}` with `s ≠ 0`,
the empty preimage `T_s = {0}` included) on which the grade vanishes:

* `noCollapse_of_allZero` (generic): no collapsed piece leaves the zero section, so the actual quotient is
  `Q = E_U` and clause (3) is the square of the structural lift
  (`clause3HC_iff_lift`);
* `isHC_of_weq_sides` (generic): a strict square with weak vertical maps is homotopy cartesian;
* `weq_of_hofib_subsingleton` (generic, topological): a map all of whose homotopy fibres are weakly equivalent to a
  nonempty subsingleton space is a weak homotopy equivalence;
* `weq_glDiskRigidSections_retr_allZero`: on an all-zero support the projection `E_I^S → E_I^0` of `glDiskRigidSections (singularAnalyticRealization 𝟭)` is a weak
  equivalence (its homotopy fibres are `∏_t V_t` with every `V_t` a point, `topGL_fibType`);
* **`clause3HC_glDiskRigidSections_allZero`**: clause (3) holds; the target is handled at a positive pushed grade by the same
  fibre type, and at the zero pushed grade by the actual point collapse (`lsub_glDiskRigidSections_zero`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-! ### Generic combinatorics -/

section Comb

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m)

/-- **Fibre-closed all-zero blocks collapse nothing beyond the zero section.** -/
theorem noCollapse_of_allZero
    (hblk : ∀ t ∈ U.carrier, t ≠ 0 → d.toFun t ≠ 0 ∧ ∀ a, d.toFun a = d.toFun t → a ∈ U.carrier)
    (hz : ∀ t ∈ U.carrier, I.1 t = 0) : NoCollapse d I U := by
  intro T hT t ht
  by_contra h0
  have h0' : t ≠ 0 := fun e => h0 (by rw [e]; exact Finset.mem_singleton_self _)
  have htU : t ∈ U.carrier := hT.1.1 ht
  obtain ⟨hdt, hpre⟩ := hblk t htU h0'
  have hmem : d.toFun t ∈ (imageRS d I T).carrier := by
    show d.toFun t ∈ rigidImage d.toFun 0 I.1 T.carrier
    rw [mem_rigidImage]
    exact Or.inr ⟨hdt, ⟨t, ht, rfl⟩, fun a ha => Or.inr (hz a (hpre a ha))⟩
  rw [hT.2] at hmem
  exact hdt (Finset.mem_singleton.1 hmem)

end Comb

/-! ### A homotopy cartesian criterion -/

section HC

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

variable {A B D P : SSet.{1}}

/-- **A strict square with weak vertical maps is homotopy cartesian.** -/
theorem isHC_of_weq_sides (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b)
    (ha : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence a) (hpb : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence pb) :
    IsHomotopyCartesian sSetFact a b pa pb w := by
  have w' : b ≫ 𝟙 D = 𝟙 B ≫ b := by simp
  refine (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence a b pa pb w (𝟙 D) b b (𝟙 B) w'
    a (𝟙 _) (𝟙 _) pb (by simp) (by simp) (by simp [w]) (by simp) ha (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hpb).2 ?_
  refine (isHC_iff_weq _ _ _ _ _).2 ?_
  refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (pullback.snd (𝟙 D) (fibRepP sSetFact b))) ?_
  rw [comparison_snd, Category.id_comp]
  exact StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_fibRepI b

end HC

/-! ### Weakly contractible homotopy fibres -/

section Top

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map to the point. -/
abbrev toPt (Z : Type u) [TopologicalSpace Z] : C(Z, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit

theorem whe_toPt_of_subsingleton (Z : Type u) [TopologicalSpace Z] [Subsingleton Z] [Nonempty Z] :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (toPt Z) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  let e : Z ≃ₜ PUnit.{u + 1} :=
    { toFun := fun _ => PUnit.unit, invFun := fun _ => z, left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => rfl, continuous_toFun := continuous_const, continuous_invFun := continuous_const }
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph e

theorem whe_toPt_of_topWE {A F : TopCat.{u}} (h : StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.TopWE A F)
    (hF : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (toPt F)) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (toPt A) := by
  suffices key : ∀ A B : TopCat.{u}, StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.TopWE A B →
      (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (toPt A) ↔ StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (toPt B)) from
    (key A F h).2 hF
  intro A B hAB
  induction hAB with
  | rel A B hr =>
    obtain ⟨g, hg⟩ := hr
    have hg' := (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff g).1 hg
    have e : (toPt B).comp g = toPt A := rfl
    rw [← e]
    exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp_iff_right hg'
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A map whose homotopy fibres are all weakly equivalent to a nonempty subsingleton is weak.** -/
theorem weq_of_hofib_subsingleton (f : C(X, Y)) (F : TopCat.{u}) [Subsingleton F] [Nonempty F]
    (h : ∀ b, StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.TopWE (TopCat.of (fiber (endpointMap f) b)) F) :
    IsCubicalWeakEquivalence f := by
  have hfib : ∀ b : Y, IsCubicalWeakEquivalence
      (fiberMap (p := endpointMap f) (p' := ContinuousMap.id Y) (endpointMap f) rfl b) := by
    intro b
    refine (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).2 ?_
    have hA := whe_toPt_of_topWE (h b) (whe_toPt_of_subsingleton F)
    have : Subsingleton (fiber (ContinuousMap.id Y) b) :=
      ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
    have : Nonempty (fiber (ContinuousMap.id Y) b) := ⟨⟨b, rfl⟩⟩
    have e : (toPt (fiber (ContinuousMap.id Y) b)).comp
        (fiberMap (p := endpointMap f) (p' := ContinuousMap.id Y) (endpointMap f) rfl b) =
          toPt (fiber (endpointMap f) b) := rfl
    have hA' : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (toPt (fiber (endpointMap f) b)) := hA
    rw [← e] at hA'
    exact (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp_iff_left
      (whe_toPt_of_subsingleton (fiber (ContinuousMap.id Y) b))).1 hA'
  have hE := isCubicalWeakEquivalence_of_fiberMap (isSerreFibration_endpointMap f) (isSerreFibration_id Y)
    (endpointMap f) rfl hfib
  rw [← endpointMap_comp_const f]
  exact hE.comp ((StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).2
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_mappingPathConst f))

end Top

/-! ### The topological GL row -/

section Row

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et

variable (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

theorem subsingleton_fibX_zero {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (hz : ∀ t ∈ S, J t = 0) :
    Subsingleton (FibX n J S) := by
  refine ⟨fun x y => funext fun t => Subtype.ext ?_⟩
  by_cases ht : t ∈ S
  · have h0 := hz t ht
    have : ∀ (k : ℕ) (_ : k = 0) (a b : SphT k), a = b := by
      rintro k rfl a b; exact Subsingleton.elim (α := PUnit) a b
    exact this (J t) h0 _ _
  · have hx := (x t).2
    have hy := (y t).2
    change (x t).1 ∈ sphSet (J t) (decide (t ∈ S)) at hx
    change (y t).1 ∈ sphSet (J t) (decide (t ∈ S)) at hy
    simp only [ht, decide_false, sphSet, Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]

theorem nonempty_fibX {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : Nonempty (FibX n J S) :=
  ⟨fun t => (⟨sphBase (J t), sphBase_mem (J t) (decide (t ∈ S))⟩ : ↥(sphSet (J t) (decide (t ∈ S))))⟩

/-- **On an all-zero support the zero-section projection of `glDiskRigidSections (singularAnalyticRealization 𝟭)` is weak** (positive grade). -/
theorem weq_glDiskRigidSections_retr_allZero {n : ℕ} (I : Vec n) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) (S T : RS n)
    (h : T.carrier ⊆ S.carrier) (hT : T.carrier = {0}) (hz : ∀ t ∈ S.carrier, I.1 t = 0) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).map (retr h)) := by
  obtain ⟨Tc, Tb⟩ := T
  change Tc = {0} at hT
  subst hT
  have e : (retr h : S ⟶ ⟨{0}, Tb⟩) = retr (zeroRS_le n S) := RigidSubset.hom_ext rfl
  rw [e]
  have hF := StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop.topGL_fibType I eT hc (zeroRS_le n S)
  have hz' : ∀ t ∈ StableAdams.ConnectiveComplexKTheory.GammaBar.Sv S, StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I t = 0 := by
    intro t ht
    exact hz t.succ (by simpa [StableAdams.ConnectiveComplexKTheory.GammaBar.Sv] using ht)
  have : Subsingleton (FibX n (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (StableAdams.ConnectiveComplexKTheory.GammaBar.Sv S)) :=
    subsingleton_fibX_zero _ _ hz'
  have : Subsingleton (TopCat.of (ULift.{1, 0}
      (FibX n (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (StableAdams.ConnectiveComplexKTheory.GammaBar.Sv S)))) :=
    ⟨fun a b => ULift.ext (Subsingleton.elim _ _)⟩
  have : Nonempty (TopCat.of (ULift.{1, 0}
      (FibX n (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) (StableAdams.ConnectiveComplexKTheory.GammaBar.Sv S)))) :=
    ⟨ULift.up (Classical.choice (nonempty_fibX _ _))⟩
  exact (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).1
    (weq_of_hofib_subsingleton _ _ hF)

/-- On a fibre-closed all-zero block the pushed grade vanishes on the graded image. -/
theorem push_zero_on_image {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m)
    (hblk : ∀ t ∈ U.carrier, t ≠ 0 → d.toFun t ≠ 0 ∧ ∀ a, d.toFun a = d.toFun t → a ∈ U.carrier)
    (hz : ∀ t ∈ U.carrier, I.1 t = 0) :
    ∀ b ∈ (imageRS d I U).carrier, (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I).1 b = 0 := by
  intro b hb
  by_cases hb0 : b = 0
  · subst hb0; exact (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I).2
  rw [StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push_apply_ne _ _ hb0]
  have hb' : b ∈ rigidImage d.toFun 0 I.1 U.carrier := hb
  rw [mem_rigidImage] at hb'
  obtain ⟨a', ha'U, ha'b⟩ := (hb'.resolve_left hb0).2.1
  have ha'0 : a' ≠ 0 := by
    rintro rfl; exact hb0 (ha'b.symm.trans d.map_zero)
  refine Finset.sum_eq_zero fun a ha => hz a ((hblk a' ha'U ha'0).2 a ?_)
  rw [(Finset.mem_filter.1 ha).2, ha'b]

/-- **Clause (3) of `glDiskRigidSections (singularAnalyticRealization 𝟭)` on fibre-closed all-zero blocks, at every positive grade**: for a pointed `d`
and a block `U` (e.g. `T_s = d⁻¹{s} ∪ {0}`, the empty preimage included) on which the grade vanishes, the clause (3)
square of the actual structural maps is homotopy cartesian. -/
theorem clause3HC_glDiskRigidSections_allZero {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m)
    (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m))
    (hblk : ∀ t ∈ U.carrier, t ≠ 0 → d.toFun t ≠ 0 ∧ ∀ a, d.toFun a = d.toFun t → a ∈ U.carrier)
    (hz : ∀ t ∈ U.carrier, I.1 t = 0) :
    Clause3HC (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X d I U := by
  refine (clause3HC_iff_lift d I U _ (noCollapse_of_allZero d I U hblk hz)).2
    (isHC_of_weq_sides _ _ _ _ _ ?_ (weq_glDiskRigidSections_retr_allZero eT I hc U (zeroRS m) (zeroRS_le m U) rfl hz))
  by_cases hp : StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
  · have := StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.isIso_of_lsub
      (StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.lsub_glDiskRigidSections_zero eT _ hp (imageRS d I U))
      (StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.lsub_glDiskRigidSections_zero eT _ hp (imageRS d I (zeroRS m)))
      (tgtRetr (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X d I U)
      (StableAdams.ArithmeticFractureSquare.FdCoord.glDiskRigidSections_top_vtx eT n _ (imageRS d I U))
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _
  · exact weq_glDiskRigidSections_retr_allZero eT _ hp (imageRS d I U) (imageRS d I (zeroRS m)) _ (imageRS_zero d I)
      (push_zero_on_image d I U hblk hz)

/-- **The block** `T_s = d⁻¹{s} ∪ {0}` as a pointed subset. -/
def blockRS {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (s : Fin (n + 1)) : RS m :=
  ⟨insert 0 (Finset.univ.filter fun t => d.toFun t = s), Finset.mem_insert_self _ _⟩

theorem mem_blockRS {m n : ℕ} {d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n} {s : Fin (n + 1)} {t : Fin (m + 1)} :
    t ∈ (blockRS d s).carrier ↔ t = 0 ∨ d.toFun t = s := by
  simp [blockRS]

theorem blockRS_closed {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) {s : Fin (n + 1)} (hs : s ≠ 0) :
    ∀ t ∈ (blockRS d s).carrier, t ≠ 0 → d.toFun t ≠ 0 ∧ ∀ a, d.toFun a = d.toFun t → a ∈ (blockRS d s).carrier := by
  intro t ht ht0
  have hts : d.toFun t = s := (mem_blockRS.1 ht).resolve_left ht0
  exact ⟨hts ▸ hs, fun a ha => mem_blockRS.2 (Or.inr (ha.trans hts))⟩

/-- **Clause (3) of `glDiskRigidSections (singularAnalyticRealization 𝟭)` at the block `T_s` when the grade vanishes on `d⁻¹{s}`** (in particular for an
empty preimage), at every positive grade and every pointed `d`. -/
theorem clause3HC_glDiskRigidSections_block_allZero {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m)
    (s : Fin (n + 1)) (hs : s ≠ 0) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m)) (hz : ∀ t, d.toFun t = s → I.1 t = 0) :
    Clause3HC (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X d I (blockRS d s) :=
  clause3HC_glDiskRigidSections_allZero eT d I (blockRS d s) hc (blockRS_closed d hs) fun t ht =>
    (mem_blockRS.1 ht).elim (fun h => h ▸ I.2) (hz t)

end Row

end StableAdams.SectionedFibrationClassification.FracQ
