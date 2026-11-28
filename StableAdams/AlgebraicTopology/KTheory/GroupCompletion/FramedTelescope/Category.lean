module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.FramePushContinuous
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Basic
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.UniformSpace.Uniformizable
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Comma
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.ArrowUnitaryComposition
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The framed telescope category `𝒯fr`

* Objects: `(n, ⟨m, V⟩)` with `V ∈ F∞(m)`, a framed object `(m, n)` of `𝒯`;
* arrows: composable pairs `(f, V)` of an arrow `f : (m, n) → (M, N)` of `𝒯` and a frame at its source, from
  `(n, V)` to `(N, f_* V)` (`pushD`);
* identities `(1, V)`, composition `(f, V) ≫ (g, f_* V) = (f ≫ g, V)`, with the k-ified topologies of
  `ℕ × FSig` and `PushDom`. The target is continuous by `continuous_pushD_comp` on compact families;
* **`frForget : 𝒯fr → 𝒯`**;
* **`telPt`**: the telescope point `(n, ⟨m, V⟩) ↦ stgT n ⟨m, qInf V⟩`, continuous (**`continuous_telPt`**) and
  constant along arrows (**`telPt_src_tgt`**).
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.HomologicalFibre

/-- Framed objects. -/
abbrev FrOb : Type := ℕ × FSig

/-- **`FSig` extensionality by values.** -/
theorem fsig_ext {p q : FSig} (h1 : p.1 = q.1) (h2 : vF p.1 p.2.1 = vF q.1 q.2.1) : p = q := by
  obtain ⟨m, V⟩ := p
  obtain ⟨m', W⟩ := q
  dsimp only at h1
  subst h1
  exact congrArg (Sigma.mk m) (finf_ext h2)

/-- The source of an arrow. -/
def frSrc (p : PushDom) : FrOb := (p.1.1.1.n, p.1.2)

/-- The target of an arrow. -/
def frTgt (p : PushDom) : FrOb := (p.1.1.1.N, pushD p)

/-- The identity arrow. -/
def frId (x : FrOb) : PushDom := ⟨(⟨sId (x.2.1, x.1), rfl⟩, x.2), rfl⟩

theorem frComp_ok (p q : PushDom) (h : frTgt p = frSrc q) : (p.1.1.1.M, p.1.1.1.N) = (q.1.1.1.m, q.1.1.1.n) := by
  have h1 : p.1.1.1.N = q.1.1.1.n := congrArg Prod.fst h
  have h2 : (pushD p).1 = q.1.2.1 := congrArg (fun x : FrOb => x.2.1) h
  have h3 : q.1.2.1 = q.1.1.1.m := q.2
  exact Prod.ext (h2.trans h3) h1

/-- The composite arrow. -/
def frComp (p q : PushDom) (h : frTgt p = frSrc q) : PushDom :=
  ⟨(⟨sComp p.1.1.1 q.1.1.1 (frComp_ok p q h), sComp_beta _ _ _ p.1.1.2 q.1.1.2⟩, p.1.2), p.2⟩

theorem pushD_comp (p q : PushDom) (h : frTgt p = frSrc q) : pushD (frComp p q h) = pushD q := by
  have hq : q.1.2 = pushD p := (congrArg Prod.snd h).symm
  refine fsig_ext rfl ?_
  change vF _ (pushS _ _ _ _).2.1 = vF _ (pushS _ _ _ _).2.1
  rw [vF_pushS, vF_pushS]
  have e := framePush_comp p.1.1.1 q.1.1.1 (frComp_ok p q h) p.1.1.2 q.1.1.2 (vF p.1.2.1 p.1.2.2.1)
  refine e.trans ?_
  refine (congrArg (framePush q.1.1.1) (vF_pushS p.1.1.1 p.1.1.2 p.1.2 p.2).symm).trans ?_
  exact (congrArg (fun x : FSig => framePush q.1.1.1 (vF x.1 x.2.1)) hq).symm

theorem pushD_id (x : FrOb) : pushD (frId x) = x.2 := by
  refine fsig_ext rfl ?_
  change vF _ (pushS _ _ _ _).2.1 = _
  rw [vF_pushS]
  obtain ⟨R, hR, _⟩ := finf_val x.2.1 x.2.2
  exact framePush_sId (x.2.1, x.1) hR

theorem pushDom_ext {p q : PushDom} (h1 : p.1.1.1 = q.1.1.1) (h2 : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext (Subtype.ext h1) h2)

theorem sId_sComp' (f : SMor) (a : ℕ × ℕ) (ha : a = (f.m, f.n)) (h) : sComp (sId a) f h = f := by
  subst ha; exact sId_sComp f

theorem sComp_sId' (f : SMor) (a : ℕ × ℕ) (ha : a = (f.M, f.N)) (h) : sComp f (sId a) h = f := by
  subst ha; exact sComp_sId f

theorem continuous_frTgt_of_compact : ∀ (S : CompHaus.{0}) (g : C(S, KSpace PushDom)),
    Continuous ((fun p : KSpace PushDom => frTgt (show PushDom from p)) ∘ g) := by
  intro S g
  let g' : C(S, PushDom) := ⟨fun s => (show PushDom from g s), (continuous_kspace_val (Y := PushDom)).comp g.continuous⟩
  have hp := continuous_pushD_comp g'
  have hN : Continuous fun s => (g' s).1.1.1.N :=
    cont_N.comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp g'.continuous)))
  exact hN.prodMk hp

/-- **The framed telescope category.** -/
@[reducible] def frCat : ContArrowCat.{0} where
  Ob := KSpace FrOb
  Mor := KSpace PushDom
  src p := frSrc (show PushDom from p)
  tgt p := frTgt (show PushDom from p)
  ident x := frId (show FrOb from x)
  comp p q h := frComp (show PushDom from p) (show PushDom from q) h
  src_ident x := rfl
  tgt_ident x := Prod.ext rfl (pushD_id _)
  src_comp p q h := rfl
  tgt_comp p q h := Prod.ext rfl (pushD_comp _ _ h)
  ident_comp p := pushDom_ext (sId_sComp' (show PushDom from p).1.1.1
    ((show PushDom from p).1.2.1, (show PushDom from p).1.1.1.n) (Prod.ext (show PushDom from p).2 rfl)
    (Prod.ext (show PushDom from p).2 rfl)) rfl
  comp_ident p := pushDom_ext (sComp_sId' _ _ rfl rfl) rfl
  assoc p q r h₁ h₂ := pushDom_ext (sComp_assoc _ _ _ (frComp_ok _ _ h₁) (frComp_ok _ _ h₂)) rfl
  topOb := inferInstanceAs (TopologicalSpace (KSpace FrOb))
  topMor := inferInstanceAs (TopologicalSpace (KSpace PushDom))
  cgOb := inferInstanceAs (UCompactlyGeneratedSpace.{0} (KSpace FrOb))
  cgMor := inferInstanceAs (UCompactlyGeneratedSpace.{0} (KSpace PushDom))
  whOb := isWeakHausdorff_kspace (isWeakHausdorff_of_t2 _)
  whMor := isWeakHausdorff_kspace (isWeakHausdorff_of_t2 _)
  continuous_src := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous
    ⟨frSrc, (cont_n.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩
  continuous_tgt := by
    have hc : Continuous (fun p : KSpace PushDom => frTgt (show PushDom from p)) :=
      @continuous_from_uCompactlyGeneratedSpace (KSpace PushDom) FrOb _ _
        (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated.{0} PushDom) _ continuous_frTgt_of_compact
    exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace PushDom) FrOb _ _
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated.{0} PushDom) _).1 hc
  continuous_ident := by
    refine StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous ⟨frId, ?_⟩
    have hidx : Continuous fun x : FrOb => x.2.1 :=
      (continuous_sigma fun i => (continuous_const : Continuous fun _ : Finf i => i)).comp continuous_snd
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd) _
    exact (continuous_of_discreteTopology (f := fun a : ℕ × ℕ => sId a)).comp (hidx.prodMk continuous_fst)
  continuous_comp := by
    let Dom := {p : KSpace PushDom × KSpace PushDom //
      frTgt (show PushDom from p.1) = frSrc (show PushDom from p.2)}
    have hv : Continuous fun q : KSpace PushDom => (show PushDom from q) := continuous_kspace_val
    have h1 : Continuous fun p : Dom => (show PushDom from p.1.1) :=
      hv.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun p : Dom => (show PushDom from p.1.2) :=
      hv.comp (continuous_snd.comp continuous_subtype_val)
    let ι : Dom → {q : SMor × SMor // (q.1.M, q.1.N) = (q.2.m, q.2.n)} := fun p =>
      ⟨((show PushDom from p.1.1).1.1.1, (show PushDom from p.1.2).1.1.1), frComp_ok _ _ p.2⟩
    have hι : Continuous ι := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp h1))
      · exact continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp h2))
    have hc : Continuous fun p : Dom => frComp (show PushDom from p.1.1) (show PushDom from p.1.2) p.2 := by
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (continuous_sComp.comp hι) _) ?_) _
      exact continuous_snd.comp (continuous_subtype_val.comp h1)
    have hk : @Continuous Dom PushDom (TopologicalSpace.compactlyGenerated.{0} Dom) _
        (fun p => frComp (show PushDom from p.1.1) (show PushDom from p.1.2) p.2) :=
      @Continuous.comp Dom Dom PushDom (TopologicalSpace.compactlyGenerated.{0} Dom) instTopologicalSpaceSubtype _
        id _ hc (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit Dom)
    exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Dom PushDom
      (TopologicalSpace.compactlyGenerated.{0} Dom) _
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated Dom) _).1 hk

/-- **The forgetful functor `𝒯fr → 𝒯`.** -/
def frForget : ContArrowFunctor frCat telCat where
  obMap x := (((show FrOb from x).2.1, (show FrOb from x).1) : ℕ × ℕ)
  morMap p := (⟨(show PushDom from p).1.1.1, (show PushDom from p).1.1.2⟩ : telMor)
  continuous_obMap := by
    have hidx : Continuous fun x : FrOb => x.2.1 :=
      (continuous_sigma fun i => (continuous_const : Continuous fun _ : Finf i => i)).comp continuous_snd
    exact (hidx.prodMk continuous_fst).comp (continuous_kspace_val (Y := FrOb))
  continuous_morMap := by
    have := frCat.cgMor
    have h : Continuous fun p : KSpace PushDom => ((show PushDom from p).1.1.1 : SMor) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_kspace_val (Y := PushDom))))
    have h' : Continuous fun p : KSpace PushDom =>
        ((show PushDom from p).1.1.1 : sContPermCat.toContArrowCat.Mor) := h
    exact toK (Y := telMor) (h'.subtype_mk fun p => (show PushDom from p).1.1.2)
  src_morMap p := Prod.ext (show PushDom from p).2.symm rfl
  tgt_morMap p := rfl
  morMap_ident x := rfl
  morMap_comp p q h := rfl

/-! ### The telescope point -/

/-- **The telescope point of a framed object.** -/
def telPt (x : FrOb) : Tel := stgT x.1 ⟨x.2.1, qInf x.2.2⟩

theorem continuous_telPt : Continuous telPt := by
  refine continuous_prod_of_discrete_left.2 fun n => ?_
  refine (Union.continuous_stg _ n).comp ?_
  exact continuous_sigma fun m => continuous_sigmaMk.comp continuous_qInf

/-- **The telescope point is constant along arrows.** -/
theorem telPt_src_tgt (p : PushDom) : telPt (frTgt p) = telPt (frSrc p) := by
  obtain ⟨⟨⟨f, hf⟩, ⟨m, V⟩⟩, hm⟩ := p
  dsimp only at hm
  subst hm
  exact telPt_push f hf V

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
