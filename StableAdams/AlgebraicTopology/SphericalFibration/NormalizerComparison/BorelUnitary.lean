module

public import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.SphereCover
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.SphereBundle
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.RationalCohomology
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.RankRecursion
import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.MayerVietorisDimension
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.HomologySphereFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Borel comparison for the compactified standard representation

For `|ι| = c + 1`, the map of Borel (action) bars
`B(N_ι^c, CS ι) ⟶ B(U(ι), CS ι)`, induced by the inclusion `N_ι^c ⊂ U(ι)` and the identity of
the compactified `ℂ^ι`, is a rational homology isomorphism in every degree (`isIso_borelMapU`).

Proof:
* `N` side: the cell trivialization through the connecting group `U(ι)` (`barCellTrivK`) and the
  homology of the sphere `CS ι ≅ S^{2|ι|}` bound `dim H_N` by `dim H_N(BN) + dim H_{N-2|ι|}(BN)`;
* `U` side: Mayer–Vietoris for the invariant cover `{x ≠ ∞}, {x ≠ 0}` (contractible pieces,
  intersection `≃ S(ℂ^ι)`, whose bar is `B_sing U(κ)` by transitive Shapiro) computes `dim H_N`
  exactly and shows that the two pieces generate;
* the base comparison `B_sing N_ι^c → B_sing U(ι)` (`isIso_homologyMap_sMap`) and the rank
  recursion (`finrank_BU_succ`) match the dimensions, and the pieces show surjectivity.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification Matrix OnePoint

namespace StableAdams.ConnectiveComplexKTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The Borel map** `B(N_ι^c, CS ι) ⟶ B(U(ι), CS ι)`, induced by the inclusion. -/
abbrev borelMapU (ι : Type) [Fintype ι] [DecidableEq ι] :
    (csN ι).actionCat.singNerve ⟶ (csU ι).actionCat.singNerve :=
  actMap (csN ι) (csU ι) id continuous_id (uLift ι).N.subtype continuous_subtype_val
    (fun _ _ => rfl)

/-- The map of base bars induced by a homomorphism, as a map of point-action bars. -/
theorem pointActMap_eq {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SequentialSpace G] [T2Space G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SequentialSpace H] [T2Space H] (φ : G →* H) (hφ : Continuous φ) :
    actMap (pointAction G) (pointAction H) id continuous_id φ hφ (fun _ _ => rfl) =
      singBarMap φ hφ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_)
  induction n using Opposite.rec with | op n =>
  obtain ⟨m⟩ := n
  exact bar_ext fun t => rfl

/-- Maps into an action bar agree if their first-vertex paths and labels agree. -/
theorem actBar_ext {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SequentialSpace G] [T2Space G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SequentialSpace H] [T2Space H] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {α : ContRightAction X G} {β : ContRightAction Y H}
    (f g : α.actionCat.singNerve ⟶ β.actionCat.singNerve)
    (hx : ∀ (m : ℕ) (e : α.actionCat.singNerve _⦋m⦌) (t : Simp m),
      x0 (f.app _ e) t = x0 (g.app _ e) t)
    (hb : ∀ (m : ℕ) (e : α.actionCat.singNerve _⦋m⦌) (t : Simp m),
      labs H ((bundleProj β).app _ (f.app _ e)) t = labs H ((bundleProj β).app _ (g.app _ e)) t) :
    f = g := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_)
  induction n using Opposite.rec with | op n =>
  obtain ⟨m⟩ := n
  exact action_ext (ContinuousMap.ext fun t => hx m z t) (bar_ext fun t => hb m z t)

theorem homologyMap_injective_of_comp {A B C : SSet.{0}} (f : A ⟶ B) (g : B ⟶ C) (N : ℕ)
    (h : Function.Injective (SSet.homologyMap (f ≫ g) ratCoeff N).hom) :
    Function.Injective (SSet.homologyMap f ratCoeff N).hom := by
  intro a b hab
  apply h
  rw [SSet.homologyMap_comp]
  change (SSet.homologyMap g ratCoeff N).hom ((SSet.homologyMap f ratCoeff N).hom a) =
    (SSet.homologyMap g ratCoeff N).hom ((SSet.homologyMap f ratCoeff N).hom b)
  rw [hab]

theorem isIso_of_comp_iso {A B C D : SSet.{0}} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C) (g' : C ⟶ D)
    (hsq : f ≫ g = f' ≫ g') (N : ℕ) [IsIso (SSet.homologyMap g ratCoeff N)]
    [IsIso (SSet.homologyMap f' ratCoeff N)] [IsIso (SSet.homologyMap g' ratCoeff N)] :
    IsIso (SSet.homologyMap f ratCoeff N) := by
  have e := congrArg (fun φ => SSet.homologyMap φ ratCoeff N) hsq
  simp only [SSet.homologyMap_comp] at e
  have : IsIso (SSet.homologyMap f ratCoeff N ≫ SSet.homologyMap g ratCoeff N) := by
    rw [e]; infer_instance
  exact IsIso.of_isIso_comp_right _ (SSet.homologyMap g ratCoeff N)

section Main

variable (i₀ : ι) (c : ℕ) (hc : Fintype.card ι = c + 1)

/-! #### The pieces of the cover -/

/-- `B(U(ι), V)` for an invariant `V`. -/
abbrev rUa (V : Set (CS ι)) (hV : IsInvariant (csU ι) V) : ContRightAction V (UG ι) :=
  restrAction (csU ι) csU_continuous V hV

/-- `B(N_ι^c, V)` for an invariant `V`. -/
abbrev rNa (V : Set (CS ι)) (hV : IsInvariant (csN ι) V) : ContRightAction V (uLift ι).N :=
  restrAction (csN ι) csN_continuous V hV

theorem hV0U : IsInvariant (csU ι) (csV0 ι) := isInvariant_csV0 _ _
theorem hVinfU : IsInvariant (csU ι) (csVinf ι) := isInvariant_csVinf _ _
theorem hV0N : IsInvariant (csN ι) (csV0 ι) := isInvariant_csV0 _ _
theorem hVinfN : IsInvariant (csN ι) (csVinf ι) := isInvariant_csVinf _ _

theorem isIso_toPoint_piece (x : CS ι) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SequentialSpace G] [T2Space G] [TopologicalSpace.MetrizableSpace G]
    (α : ContRightAction ({x}ᶜ : Set (CS ι)) G) (N : ℕ) :
    IsIso (SSet.homologyMap (toPointMap α) ratCoeff N) := by
  have := contractible_cs_compl x
  exact isIso_homologyMap_toPoint α N

/-- The Borel map restricted to an invariant subset. -/
abbrev borelRestr (V : Set (CS ι)) (hVN : IsInvariant (csN ι) V) (hVU : IsInvariant (csU ι) V) :
    (rNa V hVN).actionCat.singNerve ⟶ (rUa V hVU).actionCat.singNerve :=
  actMap (rNa V hVN) (rUa V hVU) id continuous_id (uLift ι).N.subtype continuous_subtype_val
    (fun _ _ => rfl)

theorem isIso_borelRestr_compl (x : CS ι) (hVN : IsInvariant (csN ι) ({x}ᶜ : Set (CS ι)))
    (hVU : IsInvariant (csU ι) ({x}ᶜ : Set (CS ι))) (N : ℕ) :
    IsIso (SSet.homologyMap (borelRestr ({x}ᶜ : Set (CS ι)) hVN hVU) ratCoeff N) := by
  have h1 := isIso_toPoint_piece x (UG ι) (rUa _ hVU) N
  have h2 := isIso_toPoint_piece x (uLift ι).N (rNa _ hVN) N
  have h3 : IsIso (SSet.homologyMap (actMap (pointAction (uLift ι).N) (pointAction (UG ι)) id
      continuous_id (uLift ι).N.subtype continuous_subtype_val (fun _ _ => rfl)) ratCoeff N) := by
    rw [pointActMap_eq (G := (uLift ι).N) (H := UG ι) (uLift ι).N.subtype continuous_subtype_val]
    exact isIso_homologyMap_sMap ι N
  refine isIso_of_comp_iso (borelRestr _ hVN hVU) (toPointMap (rUa _ hVU)) (toPointMap (rNa _ hVN))
    (actMap (pointAction (uLift ι).N) (pointAction (UG ι)) id continuous_id (uLift ι).N.subtype
      continuous_subtype_val (fun _ _ => rfl)) ?_ N
  exact actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-! #### The intersection -/

include i₀ c hc in
/-- The bar of the intersection maps injectively to `B_sing U(ι)`. -/
theorem injective_toPoint_csW (N : ℕ) :
    Function.Injective (SSet.homologyMap (toPointMap (csWU ι)) ratCoeff N).hom := by
  have hfac : toPointMap (csWU ι) = actMap (csWU ι) sphereAction csWr continuous_csWr
      (MonoidHom.id _) continuous_id csWr_act ≫ toPointMap (sphereAction (ι := ι)) :=
    actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hq := quasiIso_actMap_of_homotopyEquiv (csWU ι) sphereAction csWr continuous_csWr
    csWr_act (csWHomotopyEquiv ι) (fun _ => rfl)
  have hr : IsIso (SSet.homologyMap (actMap (csWU ι) sphereAction csWr continuous_csWr
      (MonoidHom.id _) continuous_id csWr_act) ratCoeff N) :=
    (quasiIsoAt_iff_isIso_homologyMap _ N).mp ((quasiIso_iff _).1 hq N)
  have hb : Function.Injective
      (SSet.homologyMap (toPointMap (sphereAction (ι := ι))) ratCoeff N).hom := by
    rw [toPointMap_eq]
    have hj := mono_j i₀ c hc (buFacts' ι).odd (buFacts' (Kap i₀)).odd N
    have hk := isIso_homologyMap_kMap i₀ N
    intro a b hab
    obtain ⟨a', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hk).2 a
    obtain ⟨b', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hk).2 b
    have hj' := (ModuleCat.mono_iff_injective _).1 hj
    rw [← kMap_bundleProj, SSet.homologyMap_comp] at hj'
    have := hj' (a₁ := a') (a₂ := b') hab
    rw [this]
  rw [hfac, SSet.homologyMap_comp]
  exact hb.comp ((ConcreteCategory.isIso_iff_bijective _).1 hr).1

include i₀ c hc in
theorem mono_interIncl_csW (N : ℕ) :
    Mono (SSet.homologyMap (interInclMap (csU ι) csU_continuous (hV0U (ι := ι)) (hVinfU (ι := ι)))
      ratCoeff N) := by
  rw [ModuleCat.mono_iff_injective]
  refine homologyMap_injective_of_comp _ (toPointMap (rUa _ (hVinfU (ι := ι)))) N ?_
  rw [show interInclMap (csU ι) csU_continuous (hV0U (ι := ι)) (hVinfU (ι := ι)) ≫
      toPointMap (rUa _ (hVinfU (ι := ι))) = toPointMap (csWU ι) from
    actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  exact injective_toPoint_csW i₀ c hc N

/-! #### Dimensions and surjectivity -/

theorem finite_piece (x : CS ι) (hVU : IsInvariant (csU ι) ({x}ᶜ : Set (CS ι))) (N : ℕ) :
    FiniteDimensional ℚ (ratH (rUa _ hVU).actionCat.singNerve N) := by
  have h := isIso_toPoint_piece x (UG ι) (rUa _ hVU) N
  rw [toPointMap_eq] at h
  have := (buFacts' ι).fin N
  exact Module.Finite.equiv (@asIso _ _ _ _ (SSet.homologyMap (bundleProj (rUa _ hVU)) ratCoeff N) h).symm.toLinearEquiv

theorem finrank_piece (x : CS ι) (hVU : IsInvariant (csU ι) ({x}ᶜ : Set (CS ι))) (N : ℕ) :
    Module.finrank ℚ (ratH (rUa _ hVU).actionCat.singNerve N) = Module.finrank ℚ (ratH (BU ι) N) := by
  have h := isIso_toPoint_piece x (UG ι) (rUa _ hVU) N
  rw [toPointMap_eq] at h
  exact (@asIso _ _ _ _ (SSet.homologyMap (bundleProj (rUa _ hVU)) ratCoeff N) h).toLinearEquiv.finrank_eq

include i₀ in
theorem finrank_csW (N : ℕ) :
    Module.finrank ℚ (ratH (csWU ι).actionCat.singNerve N) =
      Module.finrank ℚ (ratH (BU (Kap i₀)) N) := by
  have hq := quasiIso_actMap_of_homotopyEquiv (csWU ι) sphereAction csWr continuous_csWr
    csWr_act (csWHomotopyEquiv ι) (fun _ => rfl)
  have hr : IsIso (SSet.homologyMap (actMap (csWU ι) sphereAction csWr continuous_csWr
      (MonoidHom.id _) continuous_id csWr_act) ratCoeff N) :=
    (quasiIsoAt_iff_isIso_homologyMap _ N).mp ((quasiIso_iff _).1 hq N)
  rw [(asIso (SSet.homologyMap (actMap (csWU ι) sphereAction csWr continuous_csWr
      (MonoidHom.id _) continuous_id csWr_act) ratCoeff N)).toLinearEquiv.finrank_eq]
  exact (kIso i₀ N).toLinearEquiv.finrank_eq.symm

include i₀ hc in
/-- **The rank of the unitary Borel bar.** -/
theorem finrank_EU (N : ℕ) :
    Module.finrank ℚ (ratH (csU ι).actionCat.singNerve N) = Module.finrank ℚ (ratH (BU ι) N) +
      if 2 * c + 1 + 1 ≤ N then Module.finrank ℚ (ratH (BU ι) (N - (2 * c + 1 + 1))) else 0 := by
  have : FiniteDimensional ℚ (ratH (rUa (csV0 ι) hV0U).actionCat.singNerve N) :=
    finite_piece ∞ (hV0U (ι := ι)) N
  have : FiniteDimensional ℚ (ratH (rUa (csVinf ι) hVinfU).actionCat.singNerve N) :=
    finite_piece ((0 : ι → ℂ) : CS ι) (hVinfU (ι := ι)) N
  have h := mv_finrank (csU ι) csU_continuous (hV0U (ι := ι)) (hVinfU (ι := ι)) isOpen_csV0
    isOpen_csVinf csV0_union N (mono_interIncl_csW i₀ c hc N)
    (fun m _ => mono_interIncl_csW i₀ c hc m)
  have h1 : Module.finrank ℚ (ratH (rUa (csV0 ι) hV0U).actionCat.singNerve N) = _ :=
    finrank_piece ∞ (hV0U (ι := ι)) N
  have h2 : Module.finrank ℚ (ratH (rUa (csVinf ι) hVinfU).actionCat.singNerve N) = _ :=
    finrank_piece ((0 : ι → ℂ) : CS ι) (hVinfU (ι := ι)) N
  have h3 := finrank_csW i₀ N
  have h4 := finrank_BU_succ i₀ c hc N
  change _ + Module.finrank ℚ (ratH (csWU ι).actionCat.singNerve N) = _ at h
  rw [h1, h2, h3] at h
  omega

include i₀ hc in
/-- **The Borel map is surjective on rational homology.** -/
theorem surjective_borelMapU (N : ℕ) :
    Function.Surjective (SSet.homologyMap (borelMapU ι) ratCoeff N).hom := by
  intro z
  obtain ⟨a, b, hz⟩ := mv_surj (csU ι) csU_continuous (hV0U (ι := ι)) (hVinfU (ι := ι))
    isOpen_csV0 isOpen_csVinf csV0_union N (fun m _ => mono_interIncl_csW i₀ c hc m) z
  have ha : IsIso (SSet.homologyMap (borelRestr (csV0 ι) hV0N hV0U) ratCoeff N) :=
    isIso_borelRestr_compl ∞ (hV0N (ι := ι)) (hV0U (ι := ι)) N
  have hb : IsIso (SSet.homologyMap (borelRestr (csVinf ι) hVinfN hVinfU) ratCoeff N) :=
    isIso_borelRestr_compl ((0 : ι → ℂ) : CS ι) (hVinfN (ι := ι)) (hVinfU (ι := ι)) N
  obtain ⟨a', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 ha).2 a
  obtain ⟨b', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hb).2 b
  have eA : borelRestr _ (hV0N (ι := ι)) (hV0U (ι := ι)) ≫ inclBar (csU ι) csU_continuous _
      (hV0U (ι := ι)) = inclBar (csN ι) csN_continuous _ (hV0N (ι := ι)) ≫ borelMapU ι :=
    actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have eB : borelRestr _ (hVinfN (ι := ι)) (hVinfU (ι := ι)) ≫ inclBar (csU ι) csU_continuous _
      (hVinfU (ι := ι)) = inclBar (csN ι) csN_continuous _ (hVinfN (ι := ι)) ≫ borelMapU ι :=
    actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine ⟨SSet.homologyMap (inclBar (csN ι) csN_continuous _ (hV0N (ι := ι))) ratCoeff N a' +
    SSet.homologyMap (inclBar (csN ι) csN_continuous _ (hVinfN (ι := ι))) ratCoeff N b', ?_⟩
  rw [hz, map_add]
  congr 1
  · change _ = (SSet.homologyMap (borelRestr _ _ _) ratCoeff N ≫
      SSet.homologyMap (inclBar (csU ι) csU_continuous _ (hV0U (ι := ι))) ratCoeff N) a'
    rw [← SSet.homologyMap_comp, eA, SSet.homologyMap_comp]
    rfl
  · change _ = (SSet.homologyMap (borelRestr _ _ _) ratCoeff N ≫
      SSet.homologyMap (inclBar (csU ι) csU_continuous _ (hVinfU (ι := ι))) ratCoeff N) b'
    rw [← SSet.homologyMap_comp, eB, SSet.homologyMap_comp]
    rfl

include i₀ hc in
/-- **The Borel comparison for the compactified standard representation**: the inclusion-induced
map `B(N_ι^c, CS ι) ⟶ B(U(ι), CS ι)` is a rational homology isomorphism in every degree. -/
theorem isIso_borelMapU (N : ℕ) : IsIso (SSet.homologyMap (borelMapU ι) ratCoeff N) := by
  haveI := isIso_cs_zero c hc
  have hY : ∀ p, p ≤ N → FiniteDimensional ℚ (ratH (singBar (uLift ι).N) p) := fun p _ => by
    have := isIso_homologyMap_sMap ι p
    have := (buFacts' ι).fin p
    exact Module.Finite.equiv (asIso (SSet.homologyMap (sMap ι) ratCoeff p)).symm.toLinearEquiv
  obtain ⟨hfdN, hleN⟩ := finrank_le_of_sphereFibre (barCellTrivK (csN ι) csN_continuous (csConnN ι))
    (2 * c + 2) (by omega) (isZero_cs c hc) (csTopIso c hc) N hY
  have hbase : ∀ p, Module.finrank ℚ (ratH (singBar (uLift ι).N) p) =
      Module.finrank ℚ (ratH (BU ι) p) := fun p => by
    have := isIso_homologyMap_sMap ι p
    exact (asIso (SSet.homologyMap (sMap ι) ratCoeff p)).toLinearEquiv.finrank_eq
  rw [hbase, hbase] at hleN
  have hEU := finrank_EU i₀ c hc N
  have hsurj := surjective_borelMapU i₀ c hc N
  haveI := (buFacts' ι).fin N
  haveI : FiniteDimensional ℚ (ratH (csU ι).actionCat.singNerve N) := by
    haveI := hfdN
    exact Module.Finite.of_surjective _ hsurj
  have hge := LinearMap.finrank_range_le (SSet.homologyMap (borelMapU ι) ratCoeff N).hom
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at hge
  have hge' : Module.finrank ℚ (ratH (csU ι).actionCat.singNerve N) ≤
      Module.finrank ℚ (ratH (csN ι).actionCat.singNerve N) := hge
  have heq : Module.finrank ℚ (ratH (csN ι).actionCat.singNerve N) =
      Module.finrank ℚ (ratH (csU ι).actionCat.singNerve N) := by
    have : (2 * c + 2) = 2 * c + 1 + 1 := rfl
    rw [this] at hleN
    omega
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hsurj
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩

end Main

end StableAdams.ConnectiveComplexKTheory
