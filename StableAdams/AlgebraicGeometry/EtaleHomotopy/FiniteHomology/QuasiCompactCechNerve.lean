module

public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.FiniteHomology.CechContiguity
import StableAdams.AlgebraicGeometry.Morphisms.CechTermFiniteComponents
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Refinement
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite images on the rigid Čech nerve of a quasi-compact scheme

Let `Y` be a quasi-compact locally Noetherian scheme whose residue fields embed into the
separably closed field `Ω`, and `k` a finite field. For a rigid cover `R` of `Y` write
`Č(R) = π₀ ∘ Čech(∐ U_x ⟶ Y)`.

**`exists_refinement_cech_finite`**: every `R` has a refinement `h : A' ⟶ R` in `RC(Y)` such that,
in every degree, `H_q(Č(A'); k) ⟶ H_q(Č(R); k)` has finite-dimensional image.

Proof:
* `exists_qc_refinement`: `R` is refined by `R₁` whose neighbourhoods are quasi-compact (marked
  components of affine opens);
* by compactness, finitely many neighbourhoods `U_c` (`c ∈ F`) of `R₁` cover `Y`; the rigid cover
  `A` refining this finite family (`RigidCover.exists_refinement`) comes with `Y`-maps
  `A_y ⟶ U_{σ y}`, and `A' = R ∩ A`;
* the rigid map `A' ⟶ R` and the composite `A' ⟶ A ⟶ B = ∐_{c ∈ F} U_c ⟶ R` are two maps of total
  spaces over `Y`; by contiguity (`HHmap_cech_eq`) they induce the same map on homology;
* the second factors through `Č(B)`, whose terms have finitely many points
  (`finite_cech_components`), hence finite-dimensional homology (`finiteDimensional_HH_of_finite`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.AlgebraicPermutativeCategories SheafCech

section finiteHomology

variable {k : Type} [Field k]

lemma finite_concH {A : ℕ → Type} [∀ m, AddCommGroup (A m)] (d : ∀ m, A m →+ A (m + 1)) (q : ℕ)
    (h : Finite (A q)) : Finite (Resolution.concH A d q) := by
  cases q with
  | zero => exact Subtype.finite
  | succ q =>
    have : Finite (d (q + 1)).ker := Subtype.finite
    exact Finite.of_surjective _ (QuotientAddGroup.mk_surjective (s := (d q).range.addSubgroupOf (d (q + 1)).ker))

/-- **A simplicial set with finitely many `q`-simplices has finite-dimensional `H_q`**, over a finite
field. -/
theorem finiteDimensional_HH_of_finite [Finite k] {K : SSet.{0}} {q : ℕ} (h : Finite (K _⦋q⦌)) :
    FiniteDimensional k (HH k K q) := by
  have : Finite (Resolution.concH (fun m => K _⦋m⦌ → k) (simpD k K) q) :=
    finite_concH _ q Pi.finite
  have : Finite (ConstCoh.H k K q) := Finite.of_equiv _ (concHEquivConstCoh k K q).toEquiv
  have : Finite (Module.Dual k (HH k K q)) := Finite.of_equiv _ (dualE K q).toEquiv
  have : Module.Finite k (Module.Dual k (HH k K q)) := Module.Finite.of_finite
  exact (Module.finite_dual_iff k).1 this

end finiteHomology

variable {Ω : Type} [Field Ω] {Y : Scheme.{0}} [IsLocallyNoetherian Y]

/-- **Quasi-compact refinement.** -/
theorem exists_qc_refinement (R : RigidCover Ω Y) :
    ∃ (R₁ : RigidCover Ω Y) (_ : R₁ ⟶ R), ∀ x, CompactSpace (R₁.nbhd x).U := by
  have key : ∀ x : Spec (.of Ω) ⟶ Y, ∃ (N : SepEtaleNbhd Ω x) (a : N.U ⟶ (R.nbhd x).U),
      CompactSpace N.U ∧ a ≫ (R.nbhd x).p = N.p ∧ N.u ≫ a = (R.nbhd x).u := by
    intro x
    obtain ⟨V, hV, htV, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := (R.nbhd x).u (Classical.arbitrary _)) (U := ⊤) trivial
    have hrange : Set.range (R.nbhd x).u ⊆ Set.range V.ι := by
      rintro _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι, Subsingleton.elim s (Classical.arbitrary _)]
      exact htV
    let t' := IsOpenImmersion.lift V.ι (R.nbhd x).u hrange
    have ht' : t' ≫ V.ι = (R.nbhd x).u := IsOpenImmersion.lift_fac _ _ _
    have : IsAffine V := hV
    have hx : t' ≫ (V.ι ≫ (R.nbhd x).p) = x := by rw [← Category.assoc, ht', SepEtaleNbhd.fac]
    refine ⟨RigidCover.compNbhd (V.ι ≫ (R.nbhd x).p) t' x hx, RigidCover.compNbhdι _ _ _ _ ≫ V.ι,
      ?_, by rw [Category.assoc, ← RigidCover.compNbhdι_p], by
        rw [RigidCover.u_compNbhdι_assoc, ht']⟩
    · have hc : IsCompact (connectedComponent (t' default) : Set V) :=
        isClosed_connectedComponent.isCompact
      exact isCompact_iff_compactSpace.1 hc
  choose N a hN hw hpt using key
  exact ⟨⟨N⟩, ⟨a, hw, hpt⟩, hN⟩

/-- The `π₀`-Čech map of a map of rigid covers. -/
abbrev cechPi0Map {A B : RigidCover Ω Y} (h : A ⟶ B) :
    (Arrow.mk A.totalMap).cechNerve ⋙ StableAdams.AlgebraicPermutativeCategories.pi0 ⟶
      (Arrow.mk B.totalMap).cechNerve ⋙ StableAdams.AlgebraicPermutativeCategories.pi0 :=
  ((SimplicialObject.whiskering _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0).map
    (Arrow.mapCechNerve (Arrow.homMk (RigidCover.totalHom h) (𝟙 Y) (by simp)))

variable [IsSepClosed Ω] [CompactSpace Y]

/-- **Finite images on the rigid Čech nerve of a quasi-compact scheme.** -/
theorem exists_refinement_cech_finite (hΩ : ∀ z : Y, Nonempty (Y.residueField z ⟶ CommRingCat.of Ω))
    {k : Type} [Field k] [Finite k] (R : RigidCover Ω Y) :
    ∃ (A' : RigidCover Ω Y) (h : A' ⟶ R), ∀ q : ℕ,
      FiniteDimensional k (LinearMap.range (HHmap k (cechPi0Map h) q)) := by
  obtain ⟨R₁, h₁, hc⟩ := exists_qc_refinement R
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (R₁.nbhd x).p)
    (fun x => (R₁.nbhd x).p.isOpenMap.isOpen_range) (fun z _ => by
      obtain ⟨x, y, hy⟩ := R₁.jointly_surjective hΩ z
      exact Set.mem_iUnion.2 ⟨x, y, hy⟩)
  let ι := {x // x ∈ F}
  have hfam : ∀ z : Y, ∃ i : ι, z ∈ Set.range (R₁.nbhd i.1).p := by
    intro z
    obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ z))
    exact ⟨⟨i, hi⟩, hz⟩
  obtain ⟨A, σ, a, ha⟩ := RigidCover.exists_refinement (Ω := Ω)
    (fun i : ι => (R₁.nbhd i.1).U) (fun i => (R₁.nbhd i.1).p) hfam
  refine ⟨RigidCover.inter R A, RigidCover.interFst R A, fun q => ?_⟩
  let B := ∐ fun i : ι => (R₁.nbhd i.1).U
  let b : B ⟶ Y := Sigma.desc fun i => (R₁.nbhd i.1).p
  have : IsZariskiLocalAtSource @Etale.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have : Etale b := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun i => inferInstance
  have : CompactSpace B := (sigmaMk _).surjective.compactSpace (sigmaMk _).continuous
  let ψ₁ : (RigidCover.inter R A).total ⟶ B := Sigma.desc fun y =>
    (RigidCover.interSnd R A).a y ≫ a y ≫ Sigma.ι (fun i : ι => (R₁.nbhd i.1).U) (σ y)
  let ψ₂ : B ⟶ R.total := Sigma.desc fun i => h₁.a i.1 ≫ Sigma.ι (fun x => (R.nbhd x).U) i.1
  have hψ₁ : ψ₁ ≫ b = (RigidCover.inter R A).totalMap := by
    refine Sigma.hom_ext _ _ fun y => ?_
    simp only [ψ₁, b, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt,
      Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, ha]
    refine Eq.trans ?_ (RigidCover.ι_totalMap (RigidCover.inter R A) y).symm
    rw [← pullback.condition]
    rfl
  have hψ₂ : ψ₂ ≫ R.totalMap = b := by
    refine Sigma.hom_ext _ _ fun i => ?_
    simp only [ψ₂, b, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt,
      Cofan.mk_ι_app, Category.assoc, RigidCover.ι_totalMap, RigidCover.Hom.w, colimit.ι_desc]
  let G₁ : Arrow.mk (RigidCover.inter R A).totalMap ⟶ Arrow.mk b :=
    Arrow.homMk ψ₁ (𝟙 Y) (by simp [hψ₁])
  let G₂ : Arrow.mk b ⟶ Arrow.mk R.totalMap := Arrow.homMk ψ₂ (𝟙 Y) (by simp [hψ₂])
  let F₀ : Arrow.mk (RigidCover.inter R A).totalMap ⟶ Arrow.mk R.totalMap :=
    Arrow.homMk (RigidCover.totalHom (RigidCover.interFst R A)) (𝟙 Y) (by simp)
  have heq := HHmap_cech_eq (k := k) F₀ (G₁ ≫ G₂) (by simp [F₀, G₁, G₂]) StableAdams.AlgebraicPermutativeCategories.pi0 q
  change FiniteDimensional k (LinearMap.range (HHmap k (((SimplicialObject.whiskering _ _).obj
    StableAdams.AlgebraicPermutativeCategories.pi0).map (Arrow.mapCechNerve F₀)) q))
  rw [heq]
  have hcomp : Arrow.mapCechNerve (G₁ ≫ G₂) = Arrow.mapCechNerve G₁ ≫ Arrow.mapCechNerve G₂ :=
    SimplicialObject.cechNerve.map_comp G₁ G₂
  rw [hcomp, Functor.map_comp]
  have hfin : FiniteDimensional k (HH k (((SimplicialObject.whiskering _ _).obj
      StableAdams.AlgebraicPermutativeCategories.pi0).obj (Arrow.mk b).cechNerve) q) :=
    finiteDimensional_HH_of_finite (finite_cech_components b q)
  have := LinearMap.finiteDimensional_range (HHmap k (((SimplicialObject.whiskering _ _).obj
    StableAdams.AlgebraicPermutativeCategories.pi0).map (Arrow.mapCechNerve G₂)) q)
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (HHmap k
    (((SimplicialObject.whiskering _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0).map (Arrow.mapCechNerve G₂)) q)) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (HHmap_comp_apply _ _ _ _).symm⟩

end HolimTot

end StableAdams.EtaleHomotopyType
