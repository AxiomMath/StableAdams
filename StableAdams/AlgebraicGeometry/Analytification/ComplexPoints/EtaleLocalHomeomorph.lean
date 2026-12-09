module

public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.StandardEtale
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytification of étale morphisms: local homeomorphisms of complex points

For complex schemes `s : X ⟶ Spec ℂ`, `t : Y ⟶ Spec ℂ` and an étale `f : X ⟶ Y` over `ℂ` (`f ≫ t = s`), with
the analytic topology on points (`Pt`, affine charts `chart`):

* **`isLocalHomeomorph_Pt_map_of_etale`**: `P(f) : X(ℂ) → Y(ℂ)` is a local homeomorphism. At a point,
  choose affine charts `U ⊆ f⁻¹ V`; the ring map `Γ(Y, V) → Γ(X, U)` is étale (Mathlib), hence standard étale
  on a principal open `D(g)` containing the point (Mathlib `IsEtaleAt.exists_isStandardEtale`); on that chart
  `P(f)` is the chart of `V` after `comap`, a local homeomorphism (`StdEtalePts`);
* `isLocalHomeomorph_of_forall_chart`: the topological gluing step.

Only `Etale` is assumed: no separatedness, no finiteness beyond what étale includes.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Opposite Set

namespace StableAdams.AlgebraicPermutativeCategories

/-- **Local homeomorphisms are local at the source on open charts.** -/
theorem isLocalHomeomorph_of_forall_chart {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {g : α → β}
    (h : ∀ x, ∃ (γ : Type) (_ : TopologicalSpace γ) (ι : γ → α),
      IsOpenEmbedding ι ∧ x ∈ range ι ∧ IsLocalHomeomorph (g ∘ ι)) :
    IsLocalHomeomorph g := by
  refine isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 fun x _ => ?_
  obtain ⟨γ, _, ι, hι, ⟨y, rfl⟩, hg⟩ := h x
  have := (hg.isLocalHomeomorphOn (s := univ)).of_comp_right hι.isLocalHomeomorph.isLocalHomeomorphOn
  exact this (ι y) ⟨y, trivial, rfl⟩

section etale

variable {X Y : Scheme.{0}} (s : X ⟶ SpecC) (t : Y ⟶ SpecC) (f : X ⟶ Y) (hf : f ≫ t = s)

/-- On a chart where the section map is standard étale, `P(f)` is a local homeomorphism. -/
theorem isLocalHomeomorph_comp_chart {V : Y.Opens} {U : X.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (e : U ≤ f ⁻¹ᵁ V)
    (hstd : letI := (f.appLE V U e).hom.toAlgebra; Algebra.IsStandardEtale Γ(Y, V) Γ(X, U)) :
    IsLocalHomeomorph (Pt.map s f hf ∘ chart s hU) := by
  letI := (f.appLE V U e).hom.toAlgebra
  letI := secAlg t V
  letI := secAlg s U
  haveI : IsScalarTower ℂ Γ(Y, V) Γ(X, U) := IsScalarTower.of_algebraMap_eq' (by
    have := congrArg CommRingCat.Hom.hom (coef_comp_appLE s t f hf e)
    exact this.symm)
  have hloc := StdEtalePts.isLocalHomeomorph_comap_standardEtale (R := Γ(Y, V)) (S := Γ(X, U))
  have hcomap : (ChartPt.comapApp s t f hf e : ChartPt s U → ChartPt t V) =
      AffPt.comap (IsScalarTower.toAlgHom ℂ Γ(Y, V) Γ(X, U)) := by
    funext ξ
    exact AlgHom.ext fun a => rfl
  have hsq : Pt.map s f hf ∘ chart s hU = chart t hV ∘ ChartPt.comapApp s t f hf e :=
    funext fun ξ => map_chart s t f hf hV hU e ξ
  rw [hsq, hcomap]
  exact (isOpenEmbedding_chart t hV).isLocalHomeomorph.comp hloc

/-- **Complex points of an étale morphism form a local homeomorphism.** -/
theorem isLocalHomeomorph_Pt_map_of_etale [Etale f] : IsLocalHomeomorph (Pt.map s f hf) := by
  refine isLocalHomeomorph_of_forall_chart fun x => ?_
  -- an affine chart `V` of `Y` at the image point
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ ((Pt.map s f hf x).1 default)) isOpen_univ
  have hxV : x.1 default ∈ f ⁻¹ᵁ V := hyV
  -- an affine chart `U ⊆ f⁻¹ V` at the point
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV (f ⁻¹ᵁ V).isOpen
  obtain ⟨φ, hφ⟩ := (mem_range_chart s hU x).2 hxU
  -- the section map is étale; standard étale on a principal open at the point
  letI algUV := (f.appLE V U hUV).hom.toAlgebra
  haveI hEt : Algebra.Etale Γ(Y, V) Γ(X, U) := f.etale_appLE hV hU hUV
  let Q : Ideal Γ(X, U) := RingHom.ker (ChartPt.toRingHom s φ)
  haveI : Q.IsPrime := RingHom.ker_isPrime _
  haveI : Algebra.IsEtaleAt Γ(Y, V) Q :=
    Algebra.FormallyEtale.comp Γ(Y, V) Γ(X, U) (Localization.AtPrime Q)
  obtain ⟨g, hgQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := Γ(Y, V)) Q
  have hgφ : ChartPt.toRingHom s φ g ≠ 0 := hgQ
  have hU' : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hU'V : X.basicOpen g ≤ f ⁻¹ᵁ V := (X.basicOpen_le g).trans hUV
  -- the point lies in the principal chart
  obtain ⟨ξ, hξ⟩ : φ ∈ range (ChartPt.res s (X.basicOpen_le g)) := by
    rw [(isOpenEmbedding_res_basicOpen s hU g).2]; exact hgφ
  have hx : x ∈ range (chart s hU') := ⟨ξ, by rw [← chart_res s hU hU' (X.basicOpen_le g), hξ, hφ]⟩
  -- standard étale on the principal chart
  have hstd' : letI := (f.appLE V (X.basicOpen g) hU'V).hom.toAlgebra;
      Algebra.IsStandardEtale Γ(Y, V) Γ(X, X.basicOpen g) := by
    letI algU'V := (f.appLE V (X.basicOpen g) hU'V).hom.toAlgebra
    haveI : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
    haveI : IsScalarTower Γ(Y, V) Γ(X, U) Γ(X, X.basicOpen g) := IsScalarTower.of_algebraMap_eq' (by
      have := congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_map f hUV (homOfLE (X.basicOpen_le g)).op)
      exact this.symm)
    let eqv : Localization.Away g ≃ₐ[Γ(Y, V)] Γ(X, X.basicOpen g) :=
      (IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Γ(X, X.basicOpen g)).restrictScalars
        Γ(Y, V)
    exact Algebra.IsStandardEtale.of_equiv eqv
  exact ⟨ChartPt s (X.basicOpen g), inferInstance, chart s hU', isOpenEmbedding_chart s hU', hx,
    isLocalHomeomorph_comp_chart s t f hf hV hU' hU'V hstd'⟩

end etale

/-- **The analytic point functor sends étale morphisms over `ℂ` to local homeomorphisms.** -/
theorem isLocalHomeomorph_ptFunctor_map {A B : Over SpecC} (φ : A ⟶ B) [Etale φ.left] :
    IsLocalHomeomorph (ptFunctor.map φ) :=
  isLocalHomeomorph_Pt_map_of_etale A.hom B.hom φ.left (Over.w φ)

end StableAdams.AlgebraicPermutativeCategories
