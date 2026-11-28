module

public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegreeRestriction
public import StableAdams.Topology.Sheaves.Leray.TwoRowSequence
public import Mathlib.Tactic.Lemma
public import StableAdams.Topology.Sheaves.Cohomology.LocalLifting
public import StableAdams.Topology.Sheaves.Leray.R1Sections
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `R¹` as the sheafification of degree-one section cohomology

For a complex `P^•` of abelian sheaves with an exact
monomorphism `F ⟶ P⁰`, the degree-one section cohomology `H¹(P^•(W))` (`secH`) maps to sections of
`R¹ = Z¹/B¹` (`TwoRow.rOne`) by `classToR`, and this map presents `R¹` as the sheafification of
`W ↦ H¹(P^•(W))`: it is locally surjective (`classToR_locally_surjective`) and locally injective
(`classToR_locally_injective`). For `P = f_* Q^•` the source is `H¹(Sing f⁻¹W; k)`, so
`R¹ f_* k` is the sheafification of `W ↦ H¹(f⁻¹W; k)`.

* `liftK`, `liftK_spec`, `liftK_unique`, `cocToR`, **`classToR`**;
* **`classToR_locally_surjective`**, **`classToR_locally_injective`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.SheafComparison.TwoRow

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {Y : TopCat.{u}} (P : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℕ)
  {F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}} (η : F ⟶ P.X 0) (wη : η ≫ P.d 0 1 = 0)

/-- The section of `Z¹` determined by a `1`-cocycle section. -/
def liftK (W : Opens Y) (z : secCocyc P W 1) : (kernel (P.d 1 2)).obj.obj (op W) :=
  (kernel_section_lift (P.d 1 2) W z.1 z.2).choose

lemma liftK_spec (W : Opens Y) (z : secCocyc P W 1) : (kernel.ι (P.d 1 2)).hom.app (op W) (liftK P W z) = z.1 :=
  (kernel_section_lift (P.d 1 2) W z.1 z.2).choose_spec

lemma liftK_unique (W : Opens Y) (z : secCocyc P W 1) (t : (kernel (P.d 1 2)).obj.obj (op W))
    (ht : (kernel.ι (P.d 1 2)).hom.app (op W) t = z.1) : t = liftK P W z :=
  kernel_ι_app_injective (P.d 1 2) W (ht.trans (liftK_spec P W z).symm)

/-- `1`-cocycle sections to sections of `R¹`. -/
def cocToR (W : Opens Y) : secCocyc P W 1 →+ (rOne P η wη).obj.obj (op W) where
  toFun z := (cokernel.π (bToZ P η wη)).hom.app (op W) (liftK P W z)
  map_zero' := by
    rw [← liftK_unique P W 0 0 (map_zero _), map_zero]
  map_add' a b := by
    rw [← liftK_unique P W (a + b) (liftK P W a + liftK P W b)
      (by rw [map_add, liftK_spec, liftK_spec]; rfl), map_add]

lemma bToZ_π_ι (W : Opens Y) (p : (P.X 0).obj.obj (op W)) :
    (kernel.ι (P.d 1 2)).hom.app (op W) ((bToZ P η wη).hom.app (op W) ((cokernel.π η).hom.app (op W) p)) =
      (P.d 0 1).hom.app (op W) p := by
  have hcomp : cokernel.π η ≫ bToZ P η wη ≫ kernel.ι (P.d 1 2) = P.d 0 1 := by
    rw [bToZ_ι, cokernel.π_desc]
  exact congrArg (fun φ => φ.hom.app (op W) p) hcomp

/-- **Degree-one section cohomology to sections of `R¹`.** -/
def classToR (W : Opens Y) : secH P W 1 →+ (rOne P η wη).obj.obj (op W) :=
  QuotientAddGroup.lift _ (cocToR P η wη W) (by
    rintro ⟨z, hz⟩ hb
    rw [AddSubgroup.mem_addSubgroupOf] at hb
    obtain ⟨p, hp⟩ := hb
    change (cokernel.π (bToZ P η wη)).hom.app (op W) (liftK P W ⟨z, hz⟩) = 0
    rw [← liftK_unique P W ⟨z, hz⟩ _ ((bToZ_π_ι P η wη W p).trans hp)]
    exact congrArg (fun φ => φ.hom.app (op W) ((cokernel.π η).hom.app (op W) p)) (cokernel.condition (bToZ P η wη)))

/-- **`classToR` is locally surjective.** -/
theorem classToR_locally_surjective (W : Opens Y) (r : (rOne P η wη).obj.obj (op W)) (y : Y) (hy : y ∈ W) :
    ∃ (W' : Opens Y) (h : W' ≤ W), y ∈ W' ∧ ∃ c : secH P W' 1,
      classToR P η wη W' c = (rOne P η wη).obj.map (homOfLE h).op r := by
  obtain ⟨W', h, hy', t, ht⟩ := rOne_locally_cocycle P η wη W r y hy
  let z : secCocyc P W' 1 := ⟨(kernel.ι (P.d 1 2)).hom.app (op W') t, by
    change (P.d 1 2).hom.app (op W') ((kernel.ι (P.d 1 2)).hom.app (op W') t) = 0
    exact congrArg (fun φ => φ.hom.app (op W') t) (kernel.condition (P.d 1 2))⟩
  refine ⟨W', h, hy', QuotientAddGroup.mk z, ?_⟩
  change (cokernel.π (bToZ P η wη)).hom.app (op W') (liftK P W' z) = _
  rw [← liftK_unique P W' z t rfl, ht]

/-- **`classToR` is locally injective.** -/
theorem classToR_locally_injective (hex₀ : (ShortComplex.mk η (P.d 0 1) wη).Exact) (W : Opens Y)
    (c : secH P W 1) (hc : classToR P η wη W c = 0) (y : Y) (hy : y ∈ W) :
    ∃ (W' : Opens Y) (h : W' ⟶ W), y ∈ W' ∧ secHRes P h 0 c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨W', h, hy', p, hp⟩ := rOne_class_zero_locally P η wη hex₀ W (liftK P W z) hc y hy
    refine ⟨W', homOfLE h, hy', ?_⟩
    change (QuotientAddGroup.mk (secCocycRes P (homOfLE h) 1 z) : secH P W' 1) = 0
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    rw [AddSubgroup.mem_addSubgroupOf]
    refine ⟨p, ?_⟩
    rw [hp]
    change ((kernel (P.d 1 2)).obj.map (homOfLE h).op ≫ (kernel.ι (P.d 1 2)).hom.app (op W')) (liftK P W z) =
      (P.X 1).obj.map (homOfLE h).op z.1
    rw [NatTrans.naturality, ConcreteCategory.comp_apply, liftK_spec]

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
