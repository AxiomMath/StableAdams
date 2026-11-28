module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.SimplexComponent
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points and Zariski connected components

For a complex scheme `s : X ⟶ Spec ℂ` locally of finite type (no connectedness, separatedness, finiteness, chosen
point or non-emptiness hypothesis):

* `exists_pt_of_isClosed`: every closed point of `X` is the image under `ptEval` of a complex point
  of the actual model `Pt s` (Mathlib `pointEquivClosedPoint`);
* `exists_pt_mem_of_isLocallyClosed`: every nonempty locally closed subset contains a complex point (`X` is a
  Jacobson space by `LocallyOfFiniteType.jacobsonSpace`);
* **`surjective_mk_ptEval`**: every Zariski connected component contains a complex point;
* **`mk_ptEval_eq_of_joined`**: analytically joined points have equal Zariski components (`continuous_ptEval`).
-/

open CategoryTheory AlgebraicGeometry Topology

namespace StableAdams.AlgebraicPermutativeCategories

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

lemma pt_apply_eq_ptEval (x : Pt s) (a : SpecC) : x.1 a = ptEval s x :=
  congrArg x.1 (Subsingleton.elim a default)

/-- **Every closed point is the image of a complex point.** -/
theorem exists_pt_of_isClosed [LocallyOfFiniteType s] {z : X} (hz : IsClosed {z}) : ∃ x : Pt s, ptEval s x = z := by
  refine ⟨(pointEquivClosedPoint s).symm ⟨z, hz⟩, ?_⟩
  have := congrArg Subtype.val ((pointEquivClosedPoint s).apply_symm_apply ⟨z, hz⟩)
  rw [← pt_apply_eq_ptEval s _ (IsLocalRing.closedPoint ℂ)]
  exact this

theorem jacobsonSpace_of_lft [LocallyOfFiniteType s] : JacobsonSpace X :=
  LocallyOfFiniteType.jacobsonSpace s

/-- **Every nonempty locally closed subset contains a complex point.** -/
theorem exists_pt_mem_of_isLocallyClosed [LocallyOfFiniteType s] {Z : Set X} (hZ : Z.Nonempty)
    (hZ' : IsLocallyClosed Z) : ∃ x : Pt s, ptEval s x ∈ Z := by
  have := jacobsonSpace_of_lft s
  obtain ⟨z, hzZ, hz⟩ := nonempty_inter_closedPoints hZ hZ'
  obtain ⟨x, rfl⟩ := exists_pt_of_isClosed s hz
  exact ⟨x, hzZ⟩

/-- **Every Zariski connected component contains a complex point** (vacuous for the empty scheme). -/
theorem surjective_mk_ptEval [LocallyOfFiniteType s] :
    Function.Surjective (fun x : Pt s => ConnectedComponents.mk (ptEval s x)) := by
  intro c
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨x, hx⟩ := exists_pt_mem_of_isLocallyClosed s ⟨z, mem_connectedComponent⟩
    isClosed_connectedComponent.isLocallyClosed
  exact ⟨x, (ConnectedComponents.coe_eq_coe'.2 hx)⟩

/-- **Analytically joined points have equal Zariski connected components.** -/
theorem mk_ptEval_eq_of_joined {x y : Pt s} (h : Joined x y) :
    ConnectedComponents.mk (ptEval s x) = ConnectedComponents.mk (ptEval s y) := by
  obtain ⟨γ⟩ := h
  have := connectedComponents_mk_eq ((continuous_ptEval s).comp γ.continuous) 0 1
  simpa using this

/-! ### The converse: gluing along irreducible closed sets -/

/-- Two points lie in a common irreducible closed subset. -/
def IrrLinked (w w' : X) : Prop := ∃ T : Set X, IsIrreducible T ∧ IsClosed T ∧ w ∈ T ∧ w' ∈ T

/-- **Local linkage** (locally Noetherian): every point has an open neighbourhood all of whose points share an
irreducible closed set with it (finitely many irreducible components of a Noetherian affine chart). -/
theorem exists_open_irrLinked [IsLocallyNoetherian X] (w : X) :
    ∃ O : Set X, IsOpen O ∧ w ∈ O ∧ ∀ w' ∈ O, IrrLinked w w' := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : TopologicalSpace.NoetherianSpace V := noetherianSpace_of_isAffineOpen V hV
  let w0 : V := ⟨w, hwV⟩
  let F : Set (Set V) := {C | C ∈ irreducibleComponents V ∧ w0 ∉ C}
  have hF : F.Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset fun C hC => hC.1
  have hFc : IsClosed (⋃₀ F) := hF.isClosed_sUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
  refine ⟨Subtype.val '' (⋃₀ F)ᶜ, V.isOpen.isOpenMap_subtype_val _ hFc.isOpen_compl, ⟨w0, ?_, rfl⟩, ?_⟩
  · rintro ⟨C, hC, hwC⟩; exact hC.2 hwC
  · rintro _ ⟨w', hw', rfl⟩
    obtain ⟨C, hC, hw'C⟩ := Set.mem_sUnion.1
      ((sUnion_irreducibleComponents (X := V)).symm ▸ Set.mem_univ w' : w' ∈ ⋃₀ irreducibleComponents V)
    have hwC : w0 ∈ C := by
      by_contra h
      exact hw' (Set.mem_sUnion.2 ⟨C, ⟨hC, h⟩, hw'C⟩)
    refine ⟨closure (Subtype.val '' C),
      (hC.1.image _ continuous_subtype_val.continuousOn).closure,
      isClosed_closure, subset_closure ⟨w0, hwC, rfl⟩, subset_closure ⟨w', hw'C, rfl⟩⟩

/-- **The irreducible core**: complex points in a common irreducible closed subset are analytically joined. -/
def IrreducibleJoined : Prop :=
  ∀ T : Set X, IsIrreducible T → IsClosed T → ∀ x y : Pt s, ptEval s x ∈ T → ptEval s y ∈ T → Joined x y

/-- The points linked to complex points joined to `x`. -/
def joinedReach (x : Pt s) : Set X := {w | ∃ y : Pt s, Joined x y ∧ IrrLinked (X := X) (ptEval s y) w}

theorem joinedReach_link [LocallyOfFiniteType s] (hcore : IrreducibleJoined s) {x : Pt s} {w w' : X}
    (hw : w ∈ joinedReach s x) (h : IrrLinked w w') : w' ∈ joinedReach s x := by
  obtain ⟨y, hxy, Z, hZ, hZc, hyZ, hwZ⟩ := hw
  obtain ⟨T, hT, hTc, hwT, hw'T⟩ := h
  obtain ⟨y', hy'⟩ := exists_pt_mem_of_isLocallyClosed s (Z := Z ∩ T) ⟨w, hwZ, hwT⟩ (hZc.inter hTc).isLocallyClosed
  exact ⟨y', hxy.trans (hcore Z hZ hZc y y' hyZ hy'.1), T, hT, hTc, hy'.2, hw'T⟩

theorem isClopen_joinedReach [LocallyOfFiniteType s] [IsLocallyNoetherian X] (hcore : IrreducibleJoined s)
    (x : Pt s) : IsClopen (joinedReach s x) := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro w hw
    obtain ⟨O, hO, hwO, hlink⟩ := exists_open_irrLinked w
    refine ⟨O, fun w' hw'O hw' => hw ?_, hO, hwO⟩
    obtain ⟨T, hT, hTc, hwT, hw'T⟩ := hlink w' hw'O
    exact joinedReach_link s hcore hw' ⟨T, hT, hTc, hw'T, hwT⟩
  · rw [isOpen_iff_forall_mem_open]
    intro w hw
    obtain ⟨O, hO, hwO, hlink⟩ := exists_open_irrLinked w
    exact ⟨O, fun w' hw'O => joinedReach_link s hcore hw (hlink w' hw'O), hO, hwO⟩

theorem mem_joinedReach_self (x : Pt s) : ptEval s x ∈ joinedReach s x :=
  ⟨x, Joined.refl x, closure {ptEval s x}, isIrreducible_singleton.closure, isClosed_closure,
    subset_closure rfl, subset_closure rfl⟩

/-- **Equal Zariski components give analytically joined points**, from the irreducible core. -/
theorem joined_of_mk_eq_of_core [LocallyOfFiniteType s] [IsLocallyNoetherian X] (hcore : IrreducibleJoined s)
    {x y : Pt s} (h : ConnectedComponents.mk (ptEval s x) = ConnectedComponents.mk (ptEval s y)) : Joined x y := by
  have hy : ptEval s y ∈ connectedComponent (ptEval s x) := ConnectedComponents.coe_eq_coe.1 h ▸ mem_connectedComponent
  obtain ⟨y', hxy', T, hT, hTc, hy'T, hyT⟩ :=
    (isClopen_joinedReach s hcore x).connectedComponent_subset (mem_joinedReach_self s x) hy
  exact hxy'.trans (hcore T hT hTc y' y hy'T hyT)

/-- **The path-component/Zariski-component comparison from the irreducible core.** -/
theorem pathComponents_of_core [LocallyOfFiniteType s] [IsLocallyNoetherian X] (hcore : IrreducibleJoined s) :
    Function.Surjective (fun x : Pt s => ConnectedComponents.mk (ptEval s x)) ∧
      ∀ x y : Pt s, Joined x y ↔ ConnectedComponents.mk (ptEval s x) = ConnectedComponents.mk (ptEval s y) :=
  ⟨surjective_mk_ptEval s, fun _ _ => ⟨mk_ptEval_eq_of_joined s, joined_of_mk_eq_of_core s hcore⟩⟩

/-! ### Reduction of the irreducible core to affine domains -/

/-- **The affine-domain core** (the classical theorem that the complex points of an irreducible affine variety
form a path-connected space): for every finite-type `ℂ`-domain `A`, any two points of `AffPt A` are joined. -/
def AffineDomainJoined : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (x y : AffPt A), Joined x y

lemma ptEval_chart {U : X.Opens} (hU : IsAffineOpen U) (φ : ChartPt s U) :
    ptEval s (chart s hU φ) = hU.fromSpec (Spec.map (CommRingCat.ofHom (ChartPt.toRingHom s φ)) default) := rfl

lemma comap_asIdeal_eq_ker {A : Type} [CommRing A] (φ : A →+* ℂ) (q : PrimeSpectrum ℂ) :
    (PrimeSpectrum.comap φ q).asIdeal = RingHom.ker φ := by
  rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime q.asIdeal, RingHom.ker_eq_comap_bot]

/-- In one affine chart, complex points of an irreducible closed subset are joined. -/
theorem chart_joined [LocallyOfFiniteType s] (hcore : AffineDomainJoined) {U : X.Opens} (hU : IsAffineOpen U)
    {T : Set X} (hT : IsIrreducible T) (φ ψ : ChartPt s U) (hφ : ptEval s (chart s hU φ) ∈ T)
    (hψ : ptEval s (chart s hU ψ) ∈ T) : Joined (chart s hU φ) (chart s hU ψ) := by
  letI := secAlg s U
  let S : Set (PrimeSpectrum Γ(X, U)) := hU.fromSpec ⁻¹' T
  have hS : IsIrreducible S :=
    ⟨⟨_, hφ⟩, hT.2.preimage hU.isOpenImmersion_fromSpec.base_open⟩
  let 𝔭 := PrimeSpectrum.vanishingIdeal S
  haveI : 𝔭.IsPrime := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.1 hS
  have hle : ∀ (χ : ChartPt s U), ptEval s (chart s hU χ) ∈ T → ∀ a ∈ 𝔭, χ a = 0 := by
    intro χ hχ a ha
    have := (PrimeSpectrum.mem_vanishingIdeal S a).1 ha _ hχ
    have h2 : a ∈ RingHom.ker (ChartPt.toRingHom s χ) :=
      (comap_asIdeal_eq_ker (ChartPt.toRingHom s χ) (default : SpecC)) ▸ this
    exact h2
  haveI : Algebra.FiniteType ℂ (Γ(X, U) ⧸ 𝔭) :=
    @Algebra.FiniteType.of_surjective ℂ Γ(X, U) _ _ _ _ _ _ (finiteType_chart s hU) (Ideal.Quotient.mkₐ ℂ 𝔭)
      Ideal.Quotient.mk_surjective
  have hj := hcore (Γ(X, U) ⧸ 𝔭) (Ideal.Quotient.liftₐ 𝔭 φ (hle φ hφ)) (Ideal.Quotient.liftₐ 𝔭 ψ (hle ψ hψ))
  have hf : Continuous (chart s hU ∘ AffPt.comap (Ideal.Quotient.mkₐ ℂ 𝔭)) :=
    (continuous_chart s hU).comp (AffPt.continuous_comap _)
  have e : ∀ χ : ChartPt s U, ∀ h, AffPt.comap (Ideal.Quotient.mkₐ ℂ 𝔭) (Ideal.Quotient.liftₐ 𝔭 χ h) = χ :=
    fun χ h => AlgHom.ext fun a => rfl
  have := hj.map hf
  simpa only [Function.comp_apply, e] using this

/-- **The irreducible core from the affine-domain core.** -/
theorem irreducibleJoined_of_affine [LocallyOfFiniteType s] (hcore : AffineDomainJoined) : IrreducibleJoined s := by
  intro T hT hTc x y hx hy
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ptEval s x))
    isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ptEval s y))
    isOpen_univ
  have hne : (T ∩ ((U : Set X) ∩ V)).Nonempty := hT.2 _ _ U.isOpen V.isOpen ⟨_, hx, hxU⟩ ⟨_, hy, hyV⟩
  obtain ⟨z, hzT, hzU, hzV⟩ := exists_pt_mem_of_isLocallyClosed s hne
    (hTc.isLocallyClosed.inter (U.isOpen.inter V.isOpen).isLocallyClosed)
  obtain ⟨φx, rfl⟩ := (mem_range_chart s hU x).2 hxU
  obtain ⟨φz, hφz⟩ := (mem_range_chart s hU z).2 hzU
  obtain ⟨ψz, hψz⟩ := (mem_range_chart s hV z).2 hzV
  obtain ⟨ψy, rfl⟩ := (mem_range_chart s hV y).2 hyV
  have h1 := chart_joined s hcore hU hT φx φz hx (hφz ▸ hzT)
  have h2 := chart_joined s hcore hV hT ψz ψy (hψz ▸ hzT) hy
  rw [hφz] at h1; rw [hψz] at h2
  exact h1.trans h2

/-- **The path-component/Zariski-component comparison from the affine-domain core.** -/
theorem pathComponents_of_affineCore [LocallyOfFiniteType s] [IsLocallyNoetherian X] (hcore : AffineDomainJoined) :
    Function.Surjective (fun x : Pt s => ConnectedComponents.mk (ptEval s x)) ∧
      ∀ x y : Pt s, Joined x y ↔ ConnectedComponents.mk (ptEval s x) = ConnectedComponents.mk (ptEval s y) :=
  pathComponents_of_core s (irreducibleJoined_of_affine s hcore)

/-! ### The path-component predicate and the natural π₀ comparison -/

/-- **The geometric path-component predicate** (same body as `StableAdams.EtaleHomotopyType.Artin.AnalyticPathComponents`). -/
def AnalyticPathComponents (Y : CategoryTheory.Over SpecC) : Prop :=
  Function.Surjective (fun x : Pt Y.hom => ConnectedComponents.mk (ptEval Y.hom x)) ∧
    ∀ x y : Pt Y.hom, Joined x y ↔ ConnectedComponents.mk (ptEval Y.hom x) = ConnectedComponents.mk (ptEval Y.hom y)

/-- **Every locally finite-type complex scheme satisfies the predicate, from the affine-domain core.** -/
theorem analyticPathComponents_of_affineCore (hcore : AffineDomainJoined) (Y : CategoryTheory.Over SpecC)
    [IsLocallyNoetherian Y.left] [LocallyOfFiniteType Y.hom] : AnalyticPathComponents Y :=
  pathComponents_of_affineCore Y.hom hcore

end StableAdams.AlgebraicPermutativeCategories
