module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.ToFixedSmashData
import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.ActionCategory
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.InternalCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward coherent-family topology versus the May object topology, in grade `I`

For a graded topological permutative category `P` (with the constant-symmetry and pointed-label hypotheses
needed only to form the fixed-smash data `P' = toFixedSmash hC hpt`) the two models of May objects of a
fixed grade `I` have the same points (`toFixedSmash_toPermCat` is `rfl`), but differently defined topologies:

* `MayTop`: the k-ification of the topology induced by all subset objects `a_T ∈ Ob` and comparisons `i_{S,T} ∈ Mor`;
* `FwdOb P' I`: the k-ification of the topology induced by the forward coordinates `a_T ∈ V_{μ_I(T)}` and the
  comparison labels `i_{S,T} ∈ M_{μ_I(S ∪ T)}` (`fwdRec`).

Since `Ob ≅ ∐ Vᵢ` and `Mor ≅ ∐ Vᵢ ×_k Mᵢ` (with the source in the first coordinate), the two agree on maps from
compactly generated spaces into the grade-`I` locus:

* `toFwdOb_continuous`, `ofFwdOb_continuous`: objects;
* `toFwdMor_continuous`, `ofFwdMor_continuous`: total arrows (both endpoints and all components).

The key formula is `morEquiv_eq_coords`: an arrow is the pair (point of its source, label), read in its grade.
-/

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : StableAdams.ConnectiveComplexKTheory.Graded.PointedLabels P)

/-- The fixed-smash data of `P`. -/
abbrev P' := ForwardMay.toFixedSmash hC hpt

theorem ptAt_eq_fib (a : P.Ob) {k : ℕ} (e : (P' hC hpt).grade a = k) :
    (P' hC hpt).ptAt a e = Sigma.fib ((P' hC hpt).obEquiv a) e := rfl

/-- A pair read into a k-product, continuously. -/
theorem continuous_toKSpace_pair {T : Type} [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : T → X} {g : T → Y} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun t => (show KSpace (X × Y) from (f t, g t)) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (X × Y) _).1 (hf.prodMk hg)

theorem labelAt_eq_fib (m : P.Mor) {k : ℕ} (e : (P' hC hpt).morGrade m = k) :
    (P' hC hpt).labelAt m e = (show P.X k × P.G k from Sigma.fib ((P' hC hpt).morEquiv m) e).2 := by
  obtain ⟨i, x, g, hm⟩ := (P' hC hpt).exists_coords m
  have hi : i = k := (congrArg Sigma.fst hm).symm.trans e
  subst hi
  rw [(P' hC hpt).labelAt_eq m hm, StableAdams.ConnectiveComplexKTheory.Graded.fib_congr hm e rfl]
  rfl

/-- **Labels read in a fixed grade are continuous.** -/
theorem continuous_labelAt {T : Type} [TopologicalSpace T] {m : T → P.Mor} (hm : Continuous m) {k : ℕ}
    (e : ∀ t, (P' hC hpt).morGrade (m t) = k) : Continuous fun t => (P' hC hpt).labelAt (m t) (e t) := by
  simp only [labelAt_eq_fib]
  exact (continuous_snd.comp continuous_kspace_val).comp
    (StableAdams.ConnectiveComplexKTheory.Graded.continuous_fib (P.morEquiv.continuous.comp hm) e)

/-- **Points read in a fixed grade are continuous.** -/
theorem continuous_ptAt {T : Type} [TopologicalSpace T] {a : T → P.Ob} (ha : Continuous a) {k : ℕ}
    (e : ∀ t, (P' hC hpt).grade (a t) = k) : Continuous fun t => (P' hC hpt).ptAt (a t) (e t) :=
  StableAdams.ConnectiveComplexKTheory.Graded.continuous_fib (P.obEquiv.continuous.comp ha) e

/-- An arrow is its source point and label, read in its grade. -/
theorem morEquiv_eq_coords (m : P.Mor) {k : ℕ} (e : (P' hC hpt).morGrade m = k)
    (es : (P' hC hpt).grade ((P' hC hpt).src m) = k) :
    (P' hC hpt).morEquiv m = ⟨k, show KSpace (P.X k × P.G k) from
      ((P' hC hpt).ptAt ((P' hC hpt).src m) es, (P' hC hpt).labelAt m e)⟩ := by
  obtain ⟨i, x, g, hm⟩ := (P' hC hpt).exists_coords m
  have hi : i = k := (congrArg Sigma.fst hm).symm.trans e
  subst hi
  rw [(P' hC hpt).labelAt_eq m hm]
  have hs := (P' hC hpt).obEquiv_src' m hm
  have hx : (P' hC hpt).ptAt ((P' hC hpt).src m) es = x :=
    (ptAt_eq_fib hC hpt _ es).trans (StableAdams.ConnectiveComplexKTheory.Graded.fib_congr hs es rfl)
  rw [hm, hx]
  rfl

theorem ptAt_congr' {x y : P.Ob} (h : x = y) {k : ℕ} (e : (P' hC hpt).grade x = k)
    (e' : (P' hC hpt).grade y = k) : (P' hC hpt).ptAt x e = (P' hC hpt).ptAt y e' := by
  subst h; rfl

variable {A : Type} [DecidableEq A] {a₀ : A} {I : NatGrade A a₀}

/-! ### Objects -/

/-- **Grade-`I` May objects to the forward model, continuously.** -/
theorem toFwdOb_continuous {T : Type} [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T]
    {g : T → MayTop P.toContPermCat A a₀} (hg : Continuous g) (h : ∀ t, GradeI (P' hC hpt) I (g t)) :
    Continuous fun t => (⟨g t, h t⟩ : FwdOb (P' hC hpt) I) := by
  refine continuous_to_fwdOb ((continuous_pi fun S => ?_).prodMk (continuous_pi fun p => ?_))
  · exact continuous_ptAt hC hpt ((continuous_ob S).comp hg) (fun t => h t S)
  · exact continuous_labelAt hC hpt ((continuous_cmpVal p.1.1 p.1.2 p.2).comp hg) _

/-- The subset object read from the forward coordinates. -/
theorem ob_eq_symm (a : FwdOb (P' hC hpt) I) (S : RigidSubset A a₀) :
    a.1.ob S = P.obEquiv.symm ⟨mu I S, (fwdRec a).1 S⟩ := by
  apply P.obEquiv.injective
  rw [Homeomorph.apply_symm_apply]
  exact Sigma.eq_mk_fib _ (a.2 S)

theorem continuous_ob_fwd {T : Type} [TopologicalSpace T] {b : T → FwdOb (P' hC hpt) I} (hb : Continuous b)
    (S : RigidSubset A a₀) : Continuous fun t => (b t).1.ob S := by
  simp only [ob_eq_symm]
  exact P.obEquiv.symm.continuous.comp (continuous_sigmaMk.comp
    ((continuous_apply S).comp (continuous_fst.comp (continuous_fwdRec.comp hb))))

/-- **Forward objects to May objects, continuously.** -/
theorem ofFwdOb_continuous {T : Type} [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T]
    {b : T → FwdOb (P' hC hpt) I} (hb : Continuous b) :
    Continuous fun t => (show MayTop P.toContPermCat A a₀ from (b t).1) := by
  refine continuous_toMayTop _ (fun S => continuous_ob_fwd hC hpt hb S) (fun S S' hSS' => ?_)
  have e : ∀ t, (b t).1.cmpVal S S' hSS' = P.morEquiv.symm ⟨mu I (S ⊔ S'), show KSpace (P.X _ × P.G _) from
      ((fwdRec (b t)).1 (S ⊔ S'), cmpLabel (b t) ⟨(S, S'), hSS'⟩)⟩ := fun t => by
    apply P.morEquiv.injective
    rw [Homeomorph.apply_symm_apply]
    have es : (P' hC hpt).grade ((P' hC hpt).src ((b t).1.cmpVal S S' hSS')) = mu I (S ⊔ S') := by
      rw [MayObj.src_cmpVal]; exact (b t).2 _
    refine (morEquiv_eq_coords hC hpt _ (cmp_grade (b t) ⟨(S, S'), hSS'⟩) es).trans ?_
    congr 2
    exact Prod.ext (ptAt_congr' hC hpt (MayObj.src_cmpVal (a := (b t).1) S S' hSS') _ _) rfl
  refine (continuous_congr e).mpr ?_
  exact P.morEquiv.symm.continuous.comp (continuous_sigmaMk.comp (continuous_toKSpace_pair
    ((continuous_apply (S ⊔ S')).comp (continuous_fst.comp (continuous_fwdRec.comp hb)))
    ((continuous_cmpLabel ⟨(S, S'), hSS'⟩).comp hb)))

/-! ### Total arrows -/

/-- **Grade-`I` total arrows to the forward model, continuously.** -/
theorem toFwdMor_continuous {T : Type} [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T]
    {g : T → MayArrTop P.toContPermCat A a₀} (hg : Continuous g)
    (hs : ∀ t, GradeI (P' hC hpt) I (show MayArr P.toPermCat A a₀ from g t).src)
    (ht : ∀ t, GradeI (P' hC hpt) I (show MayArr P.toPermCat A a₀ from g t).tgt) :
    Continuous fun t => (⟨g t, hs t, ht t⟩ : FwdMor (P' hC hpt) I) := by
  refine continuous_to_fwdMor ((toFwdOb_continuous hC hpt (continuous_arrSrc.comp hg) hs).prodMk
    ((toFwdOb_continuous hC hpt (continuous_arrTgt.comp hg) ht).prodMk (continuous_pi fun S => ?_)))
  exact continuous_labelAt hC hpt ((continuous_cv S).comp hg) _

/-- **Forward total arrows to May total arrows, continuously.** -/
theorem ofFwdMor_continuous {T : Type} [TopologicalSpace T] [UCompactlyGeneratedSpace.{0} T]
    {b : T → FwdMor (P' hC hpt) I} (hb : Continuous b) :
    Continuous fun t => (show MayArrTop P.toContPermCat A a₀ from (b t).1) := by
  refine continuous_toMayArrTop _ (ofFwdOb_continuous hC hpt (continuous_srcOb.comp hb))
    (ofFwdOb_continuous hC hpt (continuous_tgtOb.comp hb)) fun S => ?_
  have e : ∀ t, (b t).1.cv S = P.morEquiv.symm ⟨mu I S, show KSpace (P.X _ × P.G _) from
      ((fwdRec (b t).srcOb).1 S, (b t).compLabel S)⟩ := fun t => by
    apply P.morEquiv.injective
    rw [Homeomorph.apply_symm_apply]
    have es : (P' hC hpt).grade ((P' hC hpt).src ((b t).1.cv S)) = mu I S := by
      rw [MayArr.src_cv]; exact (b t).2.1 S
    refine (morEquiv_eq_coords hC hpt _ ((b t).comp_grade S) es).trans ?_
    congr 2
    exact Prod.ext (ptAt_congr' hC hpt (MayArr.src_cv (b t).1 S) _ _) rfl
  refine (continuous_congr e).mpr ?_
  exact P.morEquiv.symm.continuous.comp (continuous_sigmaMk.comp (continuous_toKSpace_pair
    ((continuous_apply S).comp (continuous_fst.comp (continuous_fwdRec.comp (continuous_srcOb.comp hb))))
    ((continuous_compLabel S).comp hb)))

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
