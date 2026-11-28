module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.AlgebraicTopology.Postnikov.ConnectedCover
public import StableAdams.AlgebraicTopology.EilenbergMacLane.PathFibration
public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarHomology
public import StableAdams.RingTheory.Localization.Int.LocalAddCommGroup
public import StableAdams.Algebra.Homology.BarComplex.AveragingContraction
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.AcyclicBase
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
public import Std.Internal.Order.Automation
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Order.Star.Int
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiberKanFibration
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.ReducedAcyclic
import StableAdams.Algebra.Homology.BarComplex.HomogeneousDirectedUnion
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.MappingPathSpace
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.Localization.Acyclicity.EilenbergMacLanePathFibration
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.LeftColumnAcyclicBase
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory AlgebraicTopology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment

abbrev IntegralHomology (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X))

def Forward : Prop :=
  ∀ (S : Submonoid ℤ) (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X), Telescope.HasPointedCWType X x →
      (∀ n : ℕ, LocalizationCalculus.IsLocal S (IntegralHomology X (n + 1))) →
      SphereDegree.IsSLocalHigh S x

def Reverse : Prop :=
  ∀ (S : Submonoid ℤ) (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X), Telescope.HasPointedCWType X x → SphereDegree.IsSLocalHigh S x →
      ∀ n : ℕ, LocalizationCalculus.IsLocal S (IntegralHomology X (n + 1))

namespace ForwardProof

open TensorProduct CategoryTheory.Limits

private theorem local_of_addEquiv (S : Submonoid ℤ) {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (hB : LocalizationCalculus.IsLocal S B) : LocalizationCalculus.IsLocal S A := by
  intro s hs
  constructor
  · intro a a' haa'
    apply e.injective
    apply (hB s hs).1
    simpa only [← map_zsmul] using congrArg e haa'
  · intro a
    obtain ⟨b, hb⟩ := (hB s hs).2 (e a)
    refine ⟨e.symm b, ?_⟩
    apply e.injective
    simpa only [← map_zsmul, e.apply_symm_apply] using hb

/-- Integral homology locality is invariant under a homotopy equivalence. -/
theorem local_homology_of_homotopyEquiv (S : Submonoid ℤ)
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : ContinuousMap.HomotopyEquiv Y Z) (n : ℕ)
    (hY : LocalizationCalculus.IsLocal S (IntegralHomology Y n)) :
    LocalizationCalculus.IsLocal S (IntegralHomology Z n) := by
  let eH : IntegralHomology Z n ≃+ IntegralHomology Y n :=
    (e.singularHomologyIso (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).symm.toLinearEquiv.toAddEquiv
  exact local_of_addEquiv S eH hY

/-- A direct sum of `S`-local abelian groups is `S`-local. -/
theorem local_directSum (S : Submonoid ℤ) {ι : Type*} (A : ι → Type*)
    [∀ i, AddCommGroup (A i)]
    (hA : ∀ i, LocalizationCalculus.IsLocal S (A i)) :
    LocalizationCalculus.IsLocal S (DirectSum ι A) := by
  intro s hs
  let f : (i : ι) → A i →+ A i := fun _ => zsmulAddGroupHom s
  have hf : ∀ x : DirectSum ι A, DirectSum.map f x = s • x := by
    intro x
    apply DirectSum.ext
    intro i
    change (zsmulAddGroupHom s) (x i) = s • x i
    exact zsmulAddGroupHom_apply s (x i)
  constructor
  · intro x y hxy
    apply (DirectSum.map_injective f).2 (fun i => (hA i s hs).1)
    rw [hf, hf]
    exact hxy
  · intro x
    obtain ⟨y, hy⟩ := (DirectSum.map_surjective f).2 (fun i => (hA i s hs).2) x
    exact ⟨y, (hf y).symm.trans hy⟩

/-- Coproduct locality for module categories over any coefficient ring. -/
theorem local_coproduct_add (S : Submonoid ℤ) {R : Type u} [CommRing R]
    {ι : Type u} (Z : ι → ModuleCat.{u} R)
    (hZ : ∀ i, LocalizationCalculus.IsLocal S (Z i)) :
    LocalizationCalculus.IsLocal S (↑(∐ Z : ModuleCat.{u} R)) := by
  classical
  exact local_of_addEquiv S
    (ModuleCat.coprodIsoDirectSum Z).toLinearEquiv.toAddEquiv
    (local_directSum S (fun i => (Z i : Type _)) hZ)

set_option linter.style.haveILetI false in
/-- Locality passes to homology in a module category over any coefficient ring. -/
theorem local_chain_homology_add (S : Submonoid ℤ) {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (hK : ∀ j, LocalizationCalculus.IsLocal S (K.X j)) (n : ℕ) :
    LocalizationCalculus.IsLocal S (K.homology n) := by
  intro s hs
  let φ : K ⟶ K := s • (𝟙 K)
  have hφj (j : ℕ) : IsIso (φ.f j) := by
    have heq : φ.f j = s • (𝟙 (K.X j)) := by simp [φ]
    rw [heq]
    apply (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).2
    change Function.Bijective (fun b : ↑(K.X j) => s • b)
    exact hK j s hs
  letI : ∀ j, IsIso (φ.f j) := hφj
  letI : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  have hmap : HomologicalComplex.homologyMap φ n =
      s • (𝟙 (K.homology n)) := by
    change ((HomologicalComplex.homologyFunctor _ _ n).map (s • (𝟙 K))) = _
    rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
    rfl
  haveI : IsIso (s • (𝟙 (K.homology n))) := hmap ▸ inferInstanceAs
    (IsIso (HomologicalComplex.homologyMap φ n))
  have hb := CategoryTheory.ConcreteCategory.bijective_of_isIso
    (s • (𝟙 (K.homology n)))
  change Function.Bijective (fun b : ↑(K.homology n) => s • b) at hb
  exact hb

/-- Normalized chain groups retain integral locality over any coefficient ring. -/
theorem local_normalized_chain_group_add (S : Submonoid ℤ)
    {R : Type u} [CommRing R] (Y : SSet.{u}) (M : ModuleCat.{u} R)
    (hM : LocalizationCalculus.IsLocal S M) (n : ℕ) :
    LocalizationCalculus.IsLocal S ((Y.normalizedChainComplex M).X n) := by
  classical
  change LocalizationCalculus.IsLocal S
    (↑(∐ (fun _ : Y.nonDegenerate n => M) : ModuleCat.{u} R))
  exact local_coproduct_add S (fun _ : Y.nonDegenerate n => M) (fun _ => hM)

/-- Normalized homology retains integral locality over any coefficient ring. -/
theorem local_normalized_homology_add (S : Submonoid ℤ)
    {R : Type u} [CommRing R] (Y : SSet.{u}) (M : ModuleCat.{u} R)
    (hM : LocalizationCalculus.IsLocal S M) (n : ℕ) :
    LocalizationCalculus.IsLocal S ((Y.normalizedChainComplex M).homology n) :=
  local_chain_homology_add S (Y.normalizedChainComplex M)
    (fun j => local_normalized_chain_group_add S Y M hM j) n

/-- The constant-chain object used in the supplied Serre package has local homology. -/
theorem local_const_homology (S : Submonoid ℤ) (Y : SSet.{u})
    (M : ModuleCat.{u} (ULift.{u} ℤ))
    (hM : LocalizationCalculus.IsLocal S M) (n : ℕ) :
    LocalizationCalculus.IsLocal S ((SerreSS.constChains Y M).homology n) :=
  local_normalized_homology_add S Y M hM n

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Locality of a constant-coefficient Serre second-page row. -/
theorem local_serre_second_page_constant (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [PathConnectedSpace B] (b₀ : B) (a b : ℕ)
    (htriv : ∀ γ : Path b₀ b₀,
      (SerreSingularTransport.monodromy (ULift.{u} ℤ) b p γ).hom = 𝟙 _)
    (hF : LocalizationCalculus.IsLocal S
      (SimplicialModel.NH (ULift.{u} ℤ) b
        (TopCat.toSSet.obj (SerreSingularTransport.fiberTop p b₀)))) :
    LocalizationCalculus.IsLocal S
      (SerreSS.serrePage (ULift.{u} ℤ) p 1 a b) := by
  let e := SerreSS.serreSecondPageConstant (ULift.{u} ℤ) b p b₀ a htriv
  have hc := local_const_homology S (TopCat.toSSet.obj B) _ hF a
  intro s hs
  constructor
  · intro x y hxy
    apply e.injective
    apply (hc s hs).1
    simpa only [← map_zsmul] using congrArg e hxy
  · intro x
    obtain ⟨y, hy⟩ := (hc s hs).2 (e x)
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    simpa only [← map_zsmul, e.apply_symm_apply] using hy

/-- Taking a kernel modulo an incoming image preserves integer locality. -/
theorem local_subquot_of_local_terms (S : Submonoid ℤ)
    {R : Type u} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hA : LocalizationCalculus.IsLocal S A)
    (hB : LocalizationCalculus.IsLocal S B)
    (hC : LocalizationCalculus.IsLocal S C) :
    LocalizationCalculus.IsLocal S
      (FieldDuality.SubQuot (LinearMap.ker g) (LinearMap.range f)) := by
  intro s hs
  let K := LinearMap.ker g
  let Q := Submodule.comap K.subtype (LinearMap.range f)
  have hK : Function.Bijective (fun k : K => s • k) := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply (hB s hs).1
      exact congrArg Subtype.val hxy
    · intro x
      obtain ⟨y, hy⟩ := (hB s hs).2 x.1
      have hyK : y ∈ K := by
        apply LinearMap.mem_ker.mpr
        apply (hC s hs).1
        calc
          s • g y = g (s • y) := (map_zsmul g s y).symm
          _ = g x.1 := congrArg g hy
          _ = 0 := x.2
          _ = s • 0 := (smul_zero s).symm
      exact ⟨⟨y, hyK⟩, Subtype.ext hy⟩
  change Function.Bijective (fun z : K ⧸ Q => s • z)
  have hmk (k : K) :
      s • (Submodule.Quotient.mk k : K ⧸ Q) = Submodule.Quotient.mk (s • k) := by
    exact (map_zsmul Q.mkQ s k).symm
  have hinj0 : ∀ z : K ⧸ Q, s • z = 0 → z = 0 := by
    intro z
    induction z using Submodule.Quotient.induction_on Q with
    | _ k =>
      intro hz
      rw [hmk] at hz
      have hmem : s • k ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp hz
      obtain ⟨a, ha⟩ := hmem
      obtain ⟨a', ha'⟩ := (hA s hs).2 a
      have hk : k.1 = f a' := by
        apply (hB s hs).1
        calc
          s • k.1 = f a := ha.symm
          _ = f (s • a') := congrArg f ha'.symm
          _ = s • f a' := map_zsmul f s a'
      apply (Submodule.Quotient.mk_eq_zero Q).mpr
      change k ∈ Q
      exact ⟨a', hk.symm⟩
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hinj0
    change s • x = s • y at hxy
    rw [smul_sub, hxy, sub_self]
  · intro x
    induction x using Submodule.Quotient.induction_on Q with
    | _ k =>
      obtain ⟨k', hk'⟩ := hK.2 k
      refine ⟨Submodule.Quotient.mk k', ?_⟩
      change s • Submodule.Quotient.mk k' = Submodule.Quotient.mk k
      change s • k' = k at hk'
      rw [hmk, hk']

/-- A next page needs only the three terms touching its differential. -/
theorem local_filtered_next_page_of_three (S : Submonoid ℤ)
    {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (Fl : FilteredSpectral.Filtration C) (r : ℕ) (a : ℤ) (n : ℕ)
    (hA : LocalizationCalculus.IsLocal S
      (FilteredSpectral.E Fl r (a + (r + 1)) (n + 1)))
    (hB : LocalizationCalculus.IsLocal S (FilteredSpectral.E Fl r a n))
    (hC : LocalizationCalculus.IsLocal S
      (FilteredSpectral.E Fl r (a - (r + 1)) (n - 1))) :
    LocalizationCalculus.IsLocal S (FilteredSpectral.E Fl (r + 1) a n) := by
  let e := FilteredSpectral.nextPageEquiv Fl r a n
  have hQ : LocalizationCalculus.IsLocal S (FilteredSpectral.pageHomology Fl r a n) :=
    local_subquot_of_local_terms S
      (FilteredSpectral.drIn Fl r a n) (FilteredSpectral.dr Fl r a n) hA hB hC
  intro s hs
  constructor
  · intro x y hxy
    apply e.injective
    apply (hQ s hs).1
    simpa only [← map_zsmul] using congrArg e hxy
  · intro x
    obtain ⟨y, hy⟩ := (hQ s hs).2 (e x)
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    simpa only [← map_zsmul, e.apply_symm_apply] using hy

/-- Locality of a submodule and its relative quotient implies locality of the containing submodule. -/
theorem local_submodule_extension (S : Submonoid ℤ)
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (p q : Submodule R M) (hpq : p ≤ q)
    (hp : LocalizationCalculus.IsLocal S p)
    (hq : LocalizationCalculus.IsLocal S (FieldDuality.SubQuot q p)) :
    LocalizationCalculus.IsLocal S q := by
  let d := Submodule.comap q.subtype p
  let f : p →ₗ[ℤ] q := (Submodule.inclusion hpq).toAddMonoidHom.toIntLinearMap
  let g : q →ₗ[ℤ] q ⧸ d := d.mkQ.toAddMonoidHom.toIntLinearMap
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : q => (z : M)) h
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective d z
    exact ⟨x, hx⟩
  have hfg : ∀ b, g b = 0 ↔ ∃ a, f a = b := by
    intro b
    constructor
    · intro hb
      have hbmem : b.1 ∈ p := (Submodule.Quotient.mk_eq_zero d).mp hb
      exact ⟨⟨b.1, hbmem⟩, Subtype.ext rfl⟩
    · rintro ⟨a, ha⟩
      apply (Submodule.Quotient.mk_eq_zero d).mpr
      have hbval : b.1 = a.1 := (congrArg Subtype.val ha).symm
      change b.1 ∈ p
      exact hbval.symm ▸ a.2
  exact LocalizationCalculus.isLocal_extension f g hf hg hfg hp hq

/-- A finite exhaustive filtration with local graded quotients has local abutment. -/
theorem local_finite_filtration (S : Submonoid ℤ)
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (N : ℕ)
    (hbot : F 0 = ⊥) (htop : F N = ⊤)
    (hmono : ∀ a < N, F a ≤ F (a + 1))
    (hgraded : ∀ a < N,
      LocalizationCalculus.IsLocal S (FieldDuality.SubQuot (F (a + 1)) (F a))) :
    LocalizationCalculus.IsLocal S M := by
  have hF : ∀ a ≤ N, LocalizationCalculus.IsLocal S (F a) := by
    intro a
    induction a with
    | zero =>
      intro _
      rw [hbot]
      intro s hs
      exact Function.bijective_of_subsingleton' _
    | succ a ih =>
      intro ha
      have han : a < N := by omega
      exact local_submodule_extension S (F a) (F (a + 1)) (hmono a han)
        (ih (by omega)) (hgraded a han)
  exact local_of_addEquiv S (LinearEquiv.ofTop (F N) htop).symm.toAddEquiv
    (hF N le_rfl)

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Positive-degree bottom-row terms inherit locality from base homology. -/
theorem local_serre_second_page_bottom (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [PathConnectedSpace B] (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (hB : ∀ n : ℕ, 0 < n →
      LocalizationCalculus.IsLocal S (IntegralHomology (B : Type u) n))
    (a : ℕ) (ha : 0 < a) :
    LocalizationCalculus.IsLocal S
      (SerreSS.serrePage (ULift.{u} ℤ) p 1 a 0) := by
  have hbij := (SerreSS.serre_bottom_row (ULift.{u} ℤ) p b₀ a).2.1
  let e := (LinearEquiv.ofBijective
    (SerreSS.serreBottomRowMap (ULift.{u} ℤ) p a) hbij).trans
      (SerreSS.abutmentEquiv (ULift.{u} ℤ) B a)
  have hbase := hB a ha
  change LocalizationCalculus.IsLocal S (SerreSS.mathlibH (ULift.{u} ℤ) B a) at hbase
  have hcomm (s : ℤ) (z : SerreSS.serrePage (ULift.{u} ℤ) p 1 a 0) :
      e (s • z) = s • e z := by
    exact (map_zsmul e s z).trans
      (int_smul_eq_zsmul (inferInstance : Module ℤ (SerreSS.mathlibH (ULift.{u} ℤ) B a))
        s (e z)).symm
  intro s hs
  constructor
  · intro x y hxy
    apply e.injective
    apply (hbase s hs).1
    simpa only [hcomm] using congrArg e hxy
  · intro x
    obtain ⟨y, hy⟩ := (hbase s hs).2 (e x)
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    simpa only [hcomm, e.apply_symm_apply] using hy

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The positive-total-degree second page is local with local base and positive fibre homology. -/
theorem local_serre_second_page_positive (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [PathConnectedSpace B] (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (htriv : ∀ b : ℕ, 0 < b → ∀ γ : Path b₀ b₀,
      (SerreSingularTransport.monodromy (ULift.{u} ℤ) b p γ).hom = 𝟙 _)
    (hF : ∀ b : ℕ, 0 < b → LocalizationCalculus.IsLocal S
      (SimplicialModel.NH (ULift.{u} ℤ) b
        (TopCat.toSSet.obj (SerreSingularTransport.fiberTop p b₀))))
    (hB : ∀ a : ℕ, 0 < a →
      LocalizationCalculus.IsLocal S (IntegralHomology (B : Type u) a))
    (a : ℤ) (n : ℕ) (hn : 0 < n) :
    LocalizationCalculus.IsLocal S
      (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) 1 a n) := by
  by_cases ha : a < 0
  · have hz : Subsingleton
        (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) 1 a n) := by
      constructor
      intro x y
      exact (SerreSS.serrePage_eq_zero (ULift.{u} ℤ) p (Or.inl ha) x).trans
        (SerreSS.serrePage_eq_zero (ULift.{u} ℤ) p (Or.inl ha) y).symm
    intro s hs
    exact Function.bijective_of_subsingleton' _
  by_cases hgt : (n : ℤ) < a
  · have hz : Subsingleton
        (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) 1 a n) := by
      constructor
      intro x y
      exact (SerreSS.serrePage_eq_zero (ULift.{u} ℤ) p (Or.inr hgt) x).trans
        (SerreSS.serrePage_eq_zero (ULift.{u} ℤ) p (Or.inr hgt) y).symm
    intro s hs
    exact Function.bijective_of_subsingleton' _
  have hle : a.toNat ≤ n := by omega
  have hnat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hsum : a.toNat + (n - a.toNat) = n := by omega
  have hrow : LocalizationCalculus.IsLocal S
      (SerreSS.serrePage (ULift.{u} ℤ) p 1 a.toNat (n - a.toNat)) := by
    by_cases hb : n - a.toNat = 0
    · have ha' : 0 < a.toNat := by omega
      rw [hb]
      exact local_serre_second_page_bottom S p b₀ hB a.toNat ha'
    · have hb' : 0 < n - a.toNat := Nat.pos_of_ne_zero hb
      exact local_serre_second_page_constant S p b₀ a.toNat (n - a.toNat)
        (htriv _ hb') (hF _ hb')
  convert hrow using 1
  change LocalizationCalculus.IsLocal S
      (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) 1 a n) ↔
    LocalizationCalculus.IsLocal S
      (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) 1
        (a.toNat : ℤ) (a.toNat + (n - a.toNat)))
  rw [hnat, hsum]

private theorem local_serre_page_zero (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) (r : ℕ) (a : ℤ) (n : ℕ)
    (hout : a < 0 ∨ (n : ℤ) < a) :
    LocalizationCalculus.IsLocal S
      (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) r a n) := by
  have hz : Subsingleton
      (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) r a n) := by
    constructor
    intro x y
    exact (SerreSS.serrePage_eq_zero (ULift.{u} ℤ) p hout x).trans
      (SerreSS.serrePage_eq_zero (ULift.{u} ℤ) p hout y).symm
  intro s hs
  exact Function.bijective_of_subsingleton' _

/-- Positive-total-degree locality survives one Serre page differential. -/
theorem local_serre_next_page_positive (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) (r : ℕ) (hr : 1 ≤ r)
    (hE : ∀ a n, 0 < n → LocalizationCalculus.IsLocal S
      (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) r a n))
    (a : ℤ) (n : ℕ) (hn : 0 < n) :
    LocalizationCalculus.IsLocal S
      (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) (r + 1) a n) := by
  let Fl := SerreSS.serreFiltration (ULift.{u} ℤ) p
  by_cases hout : a < 0 ∨ (n : ℤ) < a
  · exact local_serre_page_zero S p (r + 1) a n hout
  have hC : LocalizationCalculus.IsLocal S
      (FilteredSpectral.E Fl r (a - (r + 1)) (n - 1)) := by
    by_cases hn1 : n = 1
    · have hneg : a - (r + 1) < 0 := by omega
      exact local_serre_page_zero S p r (a - (r + 1)) (n - 1) (Or.inl hneg)
    · exact hE (a - (r + 1)) (n - 1) (by omega)
  exact local_filtered_next_page_of_three S _ Fl r a n
    (hE (a + (r + 1)) (n + 1) (by omega)) (hE a n hn) hC

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Every Serre page remains local in positive total degree. -/
theorem local_serre_pages_positive (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [PathConnectedSpace B] (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (htriv : ∀ b : ℕ, 0 < b → ∀ γ : Path b₀ b₀,
      (SerreSingularTransport.monodromy (ULift.{u} ℤ) b p γ).hom = 𝟙 _)
    (hF : ∀ b : ℕ, 0 < b → LocalizationCalculus.IsLocal S
      (SimplicialModel.NH (ULift.{u} ℤ) b
        (TopCat.toSSet.obj (SerreSingularTransport.fiberTop p b₀))))
    (hB : ∀ a : ℕ, 0 < a →
      LocalizationCalculus.IsLocal S (IntegralHomology (B : Type u) a))
    (r : ℕ) (a : ℤ) (n : ℕ) (hn : 0 < n) :
    LocalizationCalculus.IsLocal S
      (FilteredSpectral.E (SerreSS.serreFiltration (ULift.{u} ℤ) p) (r + 1) a n) := by
  induction r generalizing a n with
  | zero => exact local_serre_second_page_positive S p b₀ htriv hF hB a n hn
  | succ r ih =>
    exact local_serre_next_page_positive S p (r + 1) (by omega)
      (fun a n hn => ih a n hn) a n hn

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Stable Serre terms are local in positive total degree. -/
theorem local_serre_einf_positive (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [PathConnectedSpace B] (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (htriv : ∀ b : ℕ, 0 < b → ∀ γ : Path b₀ b₀,
      (SerreSingularTransport.monodromy (ULift.{u} ℤ) b p γ).hom = 𝟙 _)
    (hF : ∀ b : ℕ, 0 < b → LocalizationCalculus.IsLocal S
      (SimplicialModel.NH (ULift.{u} ℤ) b
        (TopCat.toSSet.obj (SerreSingularTransport.fiberTop p b₀))))
    (hB : ∀ a : ℕ, 0 < a →
      LocalizationCalculus.IsLocal S (IntegralHomology (B : Type u) a))
    (a b : ℕ) (hab : 0 < a + b) :
    LocalizationCalculus.IsLocal S
      (SerreSS.serreEinf (ULift.{u} ℤ) p a b) :=
  local_serre_pages_positive S p b₀ htriv hF hB (a + b) a (a + b) hab

set_option synthInstance.maxHeartbeats 80000 in
open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Positive-degree graded pieces of the actual Serre filtration are local. -/
theorem local_serre_graded_positive (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [PathConnectedSpace B] (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (htriv : ∀ b : ℕ, 0 < b → ∀ γ : Path b₀ b₀,
      (SerreSingularTransport.monodromy (ULift.{u} ℤ) b p γ).hom = 𝟙 _)
    (hF : ∀ b : ℕ, 0 < b → LocalizationCalculus.IsLocal S
      (SimplicialModel.NH (ULift.{u} ℤ) b
        (TopCat.toSSet.obj (SerreSingularTransport.fiberTop p b₀))))
    (hB : ∀ a : ℕ, 0 < a →
      LocalizationCalculus.IsLocal S (IntegralHomology (B : Type u) a))
    (a b : ℕ) (hab : 0 < a + b) :
    letI : Module (ULift.{u} ℤ)
        (↥(FilteredSpectral.dO (SerreSS.singChains (ULift.{u} ℤ) X) (a + b)).ker) :=
      @Submodule.module (ULift.{u} ℤ)
        ((SerreSS.singChains (ULift.{u} ℤ) X).X (a + b))
        _ _ ((SerreSS.singChains (ULift.{u} ℤ) X).X (a + b)).isModule _
    letI : Module (ULift.{u} ℤ) (SerreSS.singH (ULift.{u} ℤ) X (a + b)) :=
      Submodule.Quotient.module _
    LocalizationCalculus.IsLocal S
      (FieldDuality.SubQuot
        (SerreSS.serreFH (ULift.{u} ℤ) p a (a + b))
        (SerreSS.serreFH (ULift.{u} ℤ) p ((a : ℤ) - 1) (a + b))) := by
  intro s hs
  let e := (SerreSS.serreEinfEquiv (ULift.{u} ℤ) p a b).symm
  have he := local_serre_einf_positive S p b₀ htriv hF hB a b hab
  constructor
  · intro x y hxy
    apply e.injective
    apply (he s hs).1
    simpa only [← map_zsmul] using congrArg e hxy
  · intro x
    obtain ⟨y, hy⟩ := (he s hs).2 (e x)
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    simpa only [← map_zsmul, e.apply_symm_apply] using hy

set_option linter.style.haveILetI false in
open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- A connected-fibre Serre fibration preserves positive homology locality under local base and fibre input. -/
theorem local_serre_abutment_positive (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [PathConnectedSpace B] (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (htriv : ∀ b : ℕ, 0 < b → ∀ γ : Path b₀ b₀,
      (SerreSingularTransport.monodromy (ULift.{u} ℤ) b p γ).hom = 𝟙 _)
    (hF : ∀ b : ℕ, 0 < b → LocalizationCalculus.IsLocal S
      (SimplicialModel.NH (ULift.{u} ℤ) b
        (TopCat.toSSet.obj (SerreSingularTransport.fiberTop p b₀))))
    (hB : ∀ a : ℕ, 0 < a →
      LocalizationCalculus.IsLocal S (IntegralHomology (B : Type u) a))
    (n : ℕ) (hn : 0 < n) :
    LocalizationCalculus.IsLocal S (SerreSS.singH (ULift.{u} ℤ) X n) := by
  let C := SerreSS.singChains (ULift.{u} ℤ) X
  letI : Module (ULift.{u} ℤ) (↥(FilteredSpectral.dO C n).ker) :=
    @Submodule.module (ULift.{u} ℤ) (C.X n) _ _ (C.X n).isModule _
  letI : Module (ULift.{u} ℤ) (SerreSS.singH (ULift.{u} ℤ) X n) :=
    Submodule.Quotient.module _
  let F : ℕ → Submodule (ULift.{u} ℤ) (SerreSS.singH (ULift.{u} ℤ) X n) :=
    fun k => SerreSS.serreFH (ULift.{u} ℤ) p ((k : ℤ) - 1) n
  have hfinite := SerreSS.serreFH_finite (ULift.{u} ℤ) p n
  have hbot : F 0 = ⊥ := by
    change SerreSS.serreFH (ULift.{u} ℤ) p (-1) n = ⊥
    exact hfinite.1
  have htop : F (n + 1) = ⊤ := by
    simpa only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hfinite.2.2
  have hmono : ∀ k < n + 1, F k ≤ F (k + 1) := by
    intro k hk
    change SerreSS.serreFH (ULift.{u} ℤ) p ((k : ℤ) - 1) n ≤
      SerreSS.serreFH (ULift.{u} ℤ) p (((k + 1 : ℕ) : ℤ) - 1) n
    exact hfinite.2.1 _ _ (by omega)
  have hgraded : ∀ k < n + 1,
      LocalizationCalculus.IsLocal S (FieldDuality.SubQuot (F (k + 1)) (F k)) := by
    intro k hk
    have hkn : k ≤ n := by omega
    have hsum : k + (n - k) = n := by omega
    have h := local_serre_graded_positive S p b₀ htriv hF hB k (n - k)
      (by omega : 0 < k + (n - k))
    have hcast : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    rw [hsum] at h
    change LocalizationCalculus.IsLocal S
      (FieldDuality.SubQuot
        (SerreSS.serreFH (ULift.{u} ℤ) p (((k + 1 : ℕ) : ℤ) - 1) n)
        (SerreSS.serreFH (ULift.{u} ℤ) p ((k : ℤ) - 1) n))
    rw [hcast]
    exact h
  exact local_finite_filtration S F (n + 1) hbot htop hmono hgraded

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Positive integral homology locality for a connected-fibre Serre fibration. -/
theorem local_serre_integral_homology_positive (S : Submonoid ℤ)
    {X B : TopCat.{u}} (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [PathConnectedSpace B] (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (htriv : ∀ b : ℕ, 0 < b → ∀ γ : Path b₀ b₀,
      (SerreSingularTransport.monodromy (ULift.{u} ℤ) b p γ).hom = 𝟙 _)
    (hF : ∀ b : ℕ, 0 < b → LocalizationCalculus.IsLocal S
      (SimplicialModel.NH (ULift.{u} ℤ) b
        (TopCat.toSSet.obj (SerreSingularTransport.fiberTop p b₀))))
    (hB : ∀ a : ℕ, 0 < a →
      LocalizationCalculus.IsLocal S (IntegralHomology (B : Type u) a))
    (n : ℕ) :
    LocalizationCalculus.IsLocal S (IntegralHomology (X : Type u) (n + 1)) := by
  let e := (SerreSS.abutmentEquiv (ULift.{u} ℤ) X (n + 1)).symm
  have h := local_serre_abutment_positive S p b₀ htriv hF hB (n + 1) (by omega)
  change LocalizationCalculus.IsLocal S (SerreSS.mathlibH (ULift.{u} ℤ) X (n + 1))
  intro s hs
  constructor
  · intro x y hxy
    apply e.injective
    apply (h s hs).1
    simpa only [← map_zsmul] using congrArg e hxy
  · intro x
    obtain ⟨y, hy⟩ := (h s hs).2 (e x)
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    simpa only [← map_zsmul, e.apply_symm_apply] using hy

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Every fibre-homology monodromy action over a simply connected base is trivial. -/
theorem trivial_monodromy_of_simply_connected_base {X B : TopCat.{u}}
    (p : X ⟶ B) [Fibration (TopCat.toSSet.map p)]
    [SimplyConnectedSpace B] (b₀ : B) (n : ℕ) (γ : Path b₀ b₀) :
    (SerreSingularTransport.monodromy (ULift.{u} ℤ) n p γ).hom = 𝟙 _ := by
  have h := (SimplyConnectedSpace.paths_homotopic γ (Path.refl b₀)).some
  rw [SerreSingularTransport.monodromy_eq_of_homotopy (ULift.{u} ℤ) n p h,
    SerreSingularTransport.monodromy_refl]
  rfl

namespace BoundedSerre

open StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ}
  (Fl : Filtration C)

/-- The one-step left-column kernel is exactly the incoming page differential. -/
theorem range_drIn_eq_ker_stageMap_zero_succ
    (hF : FirstQuadrant Fl) (r n : ℕ) :
    LinearMap.range (drIn Fl r 0 n) =
      LinearMap.ker
        (stageMap hF (r := r) (s := r + 1) (a := 0) (n := n)
          (by omega) (by omega)) := by
  ext e
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl w
    rw [LinearMap.mem_ker, drIn_mkE, stageMap_mkE, mkE_eq_zero]
    exact Submodule.mem_sup_right ⟨x, hx, rfl⟩
  · intro he
    obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
    rw [LinearMap.mem_ker, stageMap_mkE] at he
    have h2 := congrArg (nextPageEquiv Fl r 0 n) he
    rw [nextPageEquiv_mkE, map_zero, Submodule.Quotient.mk_eq_zero] at h2
    exact h2

/-- On the bottom row, the next-page inclusion has image the outgoing differential's kernel. -/
theorem range_rowIncl_succ_eq_ker_dr
    (hF : FirstQuadrant Fl) (r n : ℕ) (hr : 1 ≤ r) :
    LinearMap.range
      (rowIncl hF (r := r) (s := r + 1) (n := n) hr (by omega)) =
      LinearMap.ker (dr Fl r n n) := by
  ext e
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl w
    rw [rowIncl_mkE]
    exact mem_ker_dr Fl x hx
  · intro he
    obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
    rw [LinearMap.mem_ker, dr_mkE, mkE_eq_zero] at he
    rcases n with _ | m
    · refine ⟨mkE Fl x ⟨hx.1, ?_⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, dO_zero]
      exact zero_mem _
    · obtain ⟨w, hw, hxw⟩ : ∃ w : C.X (m + 1),
          w ∈ Zr Fl r (((m + 1 : ℕ) : ℤ) - 1) (m + 1) ∧
          dO C (m + 1) x - dO C (m + 1) w ∈
            Fl.F (((m + 1 : ℕ) : ℤ) - ((r + 1 + 1 : ℕ) : ℤ)) (m + 1 - 1) := by
        obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp he
        obtain ⟨y, hy, rfl⟩ := ht
        refine ⟨y, ⟨Fl.F_congr (by push_cast; ring) hy.1,
          Fl.F_congr (by push_cast; ring) hy.2⟩, ?_⟩
        have hdy : dO C (m + 1) x - dO C (m + 1) y = z := by
          rw [← hzt]
          exact add_sub_cancel_right z (dI C m y)
        rw [hdy]
        exact Fl.F_congr (by push_cast; ring) hz.1
      have hxy : x - w ∈ Zr Fl (r + 1 + 1) ((m + 1 : ℕ) : ℤ) (m + 1) := by
        refine ⟨?_, ?_⟩
        · rw [hF.F_top le_rfl]
          trivial
        · rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
          exact hxw
      refine ⟨mkE Fl (x - w) hxy, ?_⟩
      rw [rowIncl_mkE, mkE_eq_iff, show x - w - x = -w by abel]
      exact neg_mem (Zr_le_Bd Fl hw)

/-- The bottom-row page inclusion as a linear equivalence when the lower page
survives through the specified bound. -/
noncomputable def rowPretransEquiv (hF : FirstQuadrant Fl) (N : ℕ)
    (hsurj : Function.Surjective
      (rowIncl hF (r := 1) (s := N + 1) (n := N + 2) le_rfl (by omega))) :
    E Fl (N + 1) (N + 2) (N + 2) ≃ₗ[R] E Fl 1 (N + 2) (N + 2) :=
  LinearEquiv.ofBijective
    (rowIncl hF (r := 1) (s := N + 1) (n := N + 2) le_rfl (by omega))
    ⟨rowIncl_injective hF le_rfl (by omega), hsurj⟩

/-- The left-column page map as a linear equivalence before the first possible
transgression. -/
noncomputable def leftPretransEquiv (hF : FirstQuadrant Fl) (N : ℕ)
    (hbij : Function.Bijective
      (stageMap hF (r := 1) (s := N + 1) (a := 0) (n := N + 1)
        (by omega) (by omega))) :
    E Fl 1 0 (N + 1) ≃ₗ[R] E Fl (N + 1) 0 (N + 1) :=
  LinearEquiv.ofBijective
    (stageMap hF (r := 1) (s := N + 1) (a := 0) (n := N + 1)
      (by omega) (by omega)) hbij

/-- A bottom-row class is permanent exactly when its lift to the first possible
transgression page is a cycle there. -/
theorem mem_permPart_iff_exists_transgressive_cycle
    (hF : FirstQuadrant Fl) (N : ℕ)
    (e : E Fl 1 (N + 2) (N + 2)) :
    e ∈ permPart Fl hF (N + 2) ↔
      ∃ w : E Fl (N + 1) (N + 2) (N + 2),
        rowIncl hF (r := 1) (s := N + 1) (n := N + 2)
          le_rfl (by omega) w = e ∧ dr Fl (N + 1) (N + 2) (N + 2) w = 0 := by
  have hlast : Function.Surjective
      (rowIncl hF (r := N + 2) (s := N + 3) (n := N + 2)
        (by omega) (by omega)) := by
    apply rowIncl_succ_surjective hF (by omega)
    intro x
    exact E_eq_zero_of_neg hF (by omega) x
  have hker := range_rowIncl_succ_eq_ker_dr Fl hF (N + 1) (N + 2) (by omega)
  constructor
  · rintro ⟨v, hv⟩
    let z := rowIncl hF (r := N + 2) (s := N + 3) (n := N + 2)
      (by omega) (by omega) v
    let w := rowIncl hF (r := N + 1) (s := N + 2) (n := N + 2)
      (by omega) (by omega) z
    refine ⟨w, ?_, ?_⟩
    · calc
        rowIncl hF (r := 1) (s := N + 1) (n := N + 2) le_rfl (by omega) w =
            rowIncl hF (r := 1) (s := N + 2) (n := N + 2) le_rfl (by omega) z := by
              simp only [w, ← LinearMap.comp_apply, rowIncl_comp]
        _ = rowIncl hF (r := 1) (s := N + 3) (n := N + 2)
              le_rfl (by omega) v := by
              simp only [z, ← LinearMap.comp_apply, rowIncl_comp]
        _ = e := hv
    · exact LinearMap.mem_ker.mp (hker ▸ ⟨z, rfl⟩)
  · rintro ⟨w, hw, hd⟩
    obtain ⟨z, hz⟩ := hker.symm ▸ (LinearMap.mem_ker.mpr hd)
    obtain ⟨v, hv⟩ := hlast z
    refine ⟨v, ?_⟩
    calc
      rowIncl hF (r := 1) (s := N + 3) (n := N + 2) le_rfl (by omega) v =
          rowIncl hF (r := 1) (s := N + 2) (n := N + 2) le_rfl (by omega) z := by
            rw [← hv, ← LinearMap.comp_apply, rowIncl_comp]
      _ = rowIncl hF (r := 1) (s := N + 1) (n := N + 2)
            le_rfl (by omega) w := by
            rw [← hz, ← LinearMap.comp_apply, rowIncl_comp]
      _ = e := hw

/-- The permanent part is the kernel of the first possible outgoing
differential, after the checked bottom-row page equivalence. -/
theorem mem_permPart_iff_dr_rowPretransEquiv_symm_zero
    (hF : FirstQuadrant Fl) (N : ℕ)
    (hsurj : Function.Surjective
      (rowIncl hF (r := 1) (s := N + 1) (n := N + 2) le_rfl (by omega)))
    (e : E Fl 1 (N + 2) (N + 2)) :
    e ∈ permPart Fl hF (N + 2) ↔
      dr Fl (N + 1) (N + 2) (N + 2)
        ((rowPretransEquiv Fl hF N hsurj).symm e) = 0 := by
  let row := rowPretransEquiv Fl hF N hsurj
  rw [mem_permPart_iff_exists_transgressive_cycle Fl hF N e]
  constructor
  · rintro ⟨w, hw, hd⟩
    have hrow : row w = e := hw
    have hinv : row.symm e = w := row.injective
      ((row.apply_symm_apply e).trans hrow.symm)
    rw [hinv]
    exact hd
  · intro hd
    exact ⟨row.symm e, row.apply_symm_apply e, hd⟩

/-- A left-edge class dies in the abutment exactly when it is hit by the first
possible bottom-row differential, expressed on the corresponding page. -/
theorem leftEdgeProj_eq_zero_iff_exists_incoming
    (hF : FirstQuadrant Fl) (N : ℕ)
    (e : E Fl 1 0 (N + 1)) :
    leftEdgeProj hF (N + 1) e = 0 ↔
      ∃ w : E Fl (N + 1) ((0 : ℤ) + ((N + 1 : ℕ) + 1))
          ((N + 1) + 1),
        drIn Fl (N + 1) 0 (N + 1) w =
          stageMap hF (r := 1) (s := N + 1) (a := 0) (n := N + 1)
            (by omega) (by omega) e := by
  have hcomp := StableAdams.ArithmeticFractureSquare.SimpleRAcyclic.stageMap_zero_comp hF
    (r := 1) (s := N + 1) (t := N + 2) (n := N + 1)
    (by omega) (by omega) (by omega)
  have hstep := range_drIn_eq_ker_stageMap_zero_succ Fl hF (N + 1) (N + 1)
  constructor
  · intro he
    change stageMap hF (r := 1) (s := N + 2) (a := 0) (n := N + 1)
      (by omega) (by omega) e = 0 at he
    rw [← hcomp, LinearMap.comp_apply] at he
    obtain ⟨w, hw⟩ := (hstep.symm ▸ (LinearMap.mem_ker.mpr he))
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    have hk : stageMap hF (r := 1) (s := N + 1) (a := 0) (n := N + 1)
        (by omega) (by omega) e ∈ LinearMap.range (drIn Fl (N + 1) 0 (N + 1)) :=
      ⟨w, hw⟩
    have hz := LinearMap.mem_ker.mp (hstep ▸ hk)
    change stageMap hF (r := 1) (s := N + 2) (a := 0) (n := N + 1)
      (by omega) (by omega) e = 0
    rw [← hcomp, LinearMap.comp_apply]
    exact hz

/-- Second-page concentration on the bottom row only through a fixed total degree. -/
def RowConcentratedThrough (N : ℕ) : Prop :=
  ∀ (a : ℤ) (m : ℕ), m ≤ N → a ≠ m → ∀ e : E Fl 1 a m, e = 0

theorem later_zero {N r : ℕ} (hrow : RowConcentratedThrough Fl N)
    (hr : 1 ≤ r) {a : ℤ} {m : ℕ} (hm : m ≤ N) (ha : a ≠ m)
    (e : E Fl r a m) : e = 0 :=
  E_eq_zero_of_le hr (hrow a m hm ha) e

/-- The permanent bottom-row part equals the full second-page bottom row in bounded degree. -/
theorem rowIncl_surjective (hF : FirstQuadrant Fl) {N n : ℕ}
    (hrow : RowConcentratedThrough Fl N) (hn : n ≤ N + 1) :
    ∀ s (hs : 1 ≤ s), Function.Surjective
      (rowIncl hF (r := 1) (s := s) (n := n) le_rfl hs) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
      intro e
      obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
      exact ⟨mkE Fl x hx, rfl⟩
  | succ s hs ih =>
      rw [← rowIncl_comp hF le_rfl hs (Nat.le_succ s)]
      exact ih.comp (rowIncl_succ_surjective hF hs
        (fun e => later_zero Fl hrow hs (by omega) (by omega) e))

/-- The filtration below its bottom-row graded piece vanishes in bounded total degree. -/
theorem FH_eq_bot (hF : FirstQuadrant Fl) {N n : ℕ}
    (hrow : RowConcentratedThrough Fl N) (hn : n ≤ N) :
    ∀ k : ℕ, k ≤ n → FH Fl ((k : ℤ) - 1) n = ⊥
  | 0, _ => FilteredSpectral.FH_neg hF (by norm_num) n
  | k + 1, hk => by
      rw [eq_bot_iff, ← FH_eq_bot hF hrow hn k (by omega),
        show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring]
      exact FH_le_of_E_eq_zero hF (n + 1) k n (by push_cast; omega)
        (by push_cast; omega)
        (fun e => later_zero Fl hrow (by omega) hn (by omega) e)

/-- If every intermediate filtration term on the second page vanishes in total degree
`n`, the kernel filtration for the bottom-row edge equals its leftmost filtration. -/
theorem FH_prev_eq_FH_zero (hF : FirstQuadrant Fl) (n : ℕ) (hn : 0 < n)
    (hmid : ∀ a : ℕ, 0 < a → a < n → ∀ e : E Fl 1 a n, e = 0) :
    FH Fl ((n : ℤ) - 1) n = FH Fl 0 n := by
  have hstep (a : ℕ) (ha0 : 0 < a) (han : a < n) :
      FH Fl a n = FH Fl ((a : ℤ) - 1) n := by
    apply le_antisymm
    · exact FH_le_of_E_eq_zero hF (n + 1) a n (by omega) (by omega)
        (fun e => E_eq_zero_of_le (by omega) (hmid a ha0 han) e)
    · exact FH_mono (Fl := Fl) (by omega) n
  have hchain : ∀ a : ℕ, a < n → FH Fl a n = FH Fl 0 n := by
    intro a ha
    induction a with
    | zero => rfl
    | succ a ih =>
        rw [hstep (a + 1) (by omega) (by omega), show ((a + 1 : ℕ) : ℤ) - 1 = a by omega]
        exact ih (by omega)
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  simpa only [hcast] using hchain (n - 1) (by omega)

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Vanishing positive fibre homology through `N` concentrates the Serre page in that range. -/
theorem serre_row_through {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [HomotopicalAlgebra.Fibration (TopCat.toSSet.map p)] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    RowConcentratedThrough (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) N := by
  intro a m hm ham e
  rcases lt_or_ge a 0 with h | h
  · exact StableAdams.ArithmeticFractureSquare.SerreSS.serrePage_eq_zero R p (Or.inl h) e
  rcases lt_or_ge (m : ℤ) a with h' | h'
  · exact StableAdams.ArithmeticFractureSquare.SerreSS.serrePage_eq_zero R p (Or.inr h') e
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
  obtain ⟨b, rfl⟩ : ∃ b, m = a + (b + 1) := ⟨m - a - 1, by omega⟩
  have hsmall : b + 1 ≤ N := by omega
  have : Subsingleton ((StableAdams.ArithmeticFractureSquare.SimplicialModel.twistedChains R (b + 1)
      (TopCat.toSSet.map p)).X a) := by
    refine ⟨fun x y => DFinsupp.ext fun σ => ?_⟩
    have := ModuleCat.subsingleton_of_isZero (hC b hsmall
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.vertex0 σ.1))
    exact Subsingleton.elim _ _
  have := StableAdams.ArithmeticFractureSquare.SerreSS.subsingleton_Hc_of_subsingleton_X R
    (C := StableAdams.ArithmeticFractureSquare.SimplicialModel.twistedChains R (b + 1) (TopCat.toSSet.map p)) a
  exact (StableAdams.ArithmeticFractureSquare.SerreSS.serreSecondPage R p a (b + 1)).injective
    (Subsingleton.elim _ _)

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- In the first degree beyond the fibre-vanishing range, only the left column and
bottom row can survive on the Serre second page. -/
theorem serre_middle_page_zero {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (a : ℕ) (ha : 0 < a) (haN : a < N + 1) :
    ∀ e : E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 a (N + 1), e = 0 := by
  let b := N + 1 - a
  have hb : 0 < b := by dsimp [b]; omega
  have hsum : a + b = N + 1 := by dsimp [b]; omega
  have hcoef (y : (TopCat.toSSet.obj B) _⦋0⦌) :
      CategoryTheory.Limits.IsZero
        (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R b
          (fibre (TopCat.toSSet.map p) y : SSet.{u})) := by
    obtain ⟨c, hc⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [hc]
    exact hC c (by dsimp [b] at hc; omega) y
  have hz := StableAdams.ArithmeticFractureSquare.SimpleRAcyclic.serrePage_one_eq_zero_of_coef
    R p (a := a) (b := b) hcoef
  exact StableAdams.ArithmeticFractureSquare.SimpleRAcyclic.E_zero_congr rfl hsum hz

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- A positive fibre row below the vanishing bound is zero at every base degree. -/
theorem serre_page_zero_of_fibre_low {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (a b : ℕ) (hb : 0 < b) (hbN : b ≤ N) :
    ∀ e : E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 a (a + b), e = 0 := by
  have hcoef (y : (TopCat.toSSet.obj B) _⦋0⦌) :
      CategoryTheory.Limits.IsZero
        (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R b
          (fibre (TopCat.toSSet.map p) y : SSet.{u})) := by
    obtain ⟨c, hc⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [hc]
    exact hC c (by omega) y
  exact StableAdams.ArithmeticFractureSquare.SimpleRAcyclic.serrePage_one_eq_zero_of_coef R p hcoef

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The bottom-row class one degree above the fibre-vanishing range survives every
differential before the transgression to the left column. -/
theorem rowIncl_before_transgression {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    Function.Surjective
      (rowIncl (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p)
        (r := 1) (s := N + 1) (n := N + 2) le_rfl (by omega)) := by
  let Fl := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p
  let hF := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p
  have hmid := serre_middle_page_zero p N hC
  have hsurj : ∀ s (hs : 1 ≤ s), s ≤ N + 1 →
      Function.Surjective
        (rowIncl hF (r := 1) (s := s) (n := N + 2) le_rfl hs) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
        intro _ e
        obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
        exact ⟨mkE Fl x hx, rfl⟩
    | succ s hs ih =>
        intro hsn
        rw [← rowIncl_comp hF le_rfl hs (Nat.le_succ s)]
        refine (ih (by omega)).comp
          (rowIncl_succ_surjective hF hs ?_)
        let a := N + 1 - s
        have ha0 : 0 < a := by dsimp [a]; omega
        have haN : a < N + 1 := by dsimp [a]; omega
        have hcast : (((N + 2 : ℕ) : ℤ) - ((s : ℤ) + 1)) = (a : ℤ) := by
          dsimp [a]
          omega
        intro e
        have hmid' : ∀ e : E Fl 1
            (((N + 2 : ℕ) : ℤ) - ((s : ℤ) + 1)) (N + 2 - 1), e = 0 := by
          rw [hcast, show N + 2 - 1 = N + 1 by omega]
          exact hmid a ha0 haN
        exact E_eq_zero_of_le hs hmid' e
  exact hsurj (N + 1) (by omega) le_rfl

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The left column loses no classes before the first possible transgression. -/
theorem left_before_transgression_bijective {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    Function.Bijective
      (stageMap (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p)
        (r := 1) (s := N + 1) (a := 0) (n := N + 1)
        (by omega) (by omega)) := by
  let Fl := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p
  let hF := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p
  have hinj : ∀ s (hs : 1 ≤ s), s ≤ N + 1 →
      Function.Injective
        (stageMap hF (r := 1) (s := s) (a := 0) (n := N + 1)
          (by omega) hs) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
        intro _
        rw [StableAdams.ArithmeticFractureSquare.SimpleRAcyclic.stageMap_zero_self]
        exact Function.injective_id
    | succ s hs ih =>
        intro hsn
        rw [← StableAdams.ArithmeticFractureSquare.SimpleRAcyclic.stageMap_zero_comp hF (r := 1) (s := s) (t := s + 1)
          (by omega) hs (by omega)]
        refine (StableAdams.ArithmeticFractureSquare.SimpleRAcyclic.stageMap_zero_succ_injective hF ?_).comp
          (ih (by omega))
        let b := N + 1 - s
        have hb : 0 < b := by dsimp [b]; omega
        have hbN : b ≤ N := by dsimp [b]; omega
        have hzero := serre_page_zero_of_fibre_low p N hC (s + 1) b hb hbN
        exact StableAdams.ArithmeticFractureSquare.SimpleRAcyclic.E_zero_congr
          (by push_cast; omega) (by dsimp [b]; omega)
          (E_eq_zero_of_le hs hzero)
  exact ⟨hinj (N + 1) (by omega) le_rfl,
    stageMap_surjective hF (by omega) (by omega)⟩

/-- Incoming and outgoing descriptions of a page differential agree after the
target bidegree is reindexed. -/
theorem drIn_eq_cast_dr {R : Type u} [CommRing R]
    {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C)
    (r n : ℕ) (w : E Fl r ((0 : ℤ) + ((r : ℤ) + 1)) (n + 1)) :
    drIn Fl r 0 n w =
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.castE R Fl
        (show ((0 : ℤ) + ((r : ℤ) + 1)) - ((r : ℤ) + 1) = 0 by ring)
        (show n + 1 - 1 = n by omega))
        (dr Fl r ((0 : ℤ) + ((r : ℤ) + 1)) (n + 1) w) := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl w
  rw [drIn_mkE, dr_mkE]
  rw [StableAdams.ArithmeticFractureSquare.SimplicialModel.castE_mkE]
  · simp only [HomologicalComplex.XIsoOfEq_rfl, CategoryTheory.Iso.refl_hom,
      ModuleCat.hom_id, LinearMap.id_apply]
    rfl
  · exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mem_Zr_cast R Fl
      (by ring) (by omega) (dO_mem_Zr Fl r _ _ x hx)

section TransgressionIndices

attribute [local irreducible] StableAdams.ArithmeticFractureSquare.FilteredSpectral.Zr StableAdams.ArithmeticFractureSquare.FilteredSpectral.Bd

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The actual filtered-page differential at the first possible transgression,
with its target reindexed to the left column. -/
def transgressionPageDifferential {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] (N : ℕ) :
    E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) (N + 1) (N + 2) (N + 2) →ₗ[R]
      E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) (N + 1) 0 (N + 1) :=
  (StableAdams.ArithmeticFractureSquare.SimplicialModel.castE R
    (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) (r := N + 1)
    (show (((N : ℤ) + 2) - ((N + 1 : ℕ) + 1)) = 0 by omega)
    (show N + 2 - 1 = N + 1 by omega)).toLinearMap ∘ₗ
      dr (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) (N + 1) (N + 2) (N + 2)

set_option maxHeartbeats 400000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The outgoing transgression differential equals the incoming left-column
differential after the actual page-index transport. -/
theorem transgressionPageDifferential_eq_drIn {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] (N : ℕ)
    (w : E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p)
      (N + 1) (N + 2) (N + 2)) :
    transgressionPageDifferential p N w =
      drIn (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) (N + 1) 0 (N + 1)
        (StableAdams.ArithmeticFractureSquare.SimplicialModel.castE R
          (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) (r := N + 1)
          (show ((N : ℤ) + 2) = (0 : ℤ) + (((N + 1 : ℕ) : ℤ) + 1) by omega)
          (show N + 2 = (N + 1) + 1 by omega) w) := by
  let Fl := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p
  have ha : ((N : ℤ) + 2) = (0 : ℤ) + (((N + 1 : ℕ) : ℤ) + 1) := by omega
  have hn : N + 2 = (N + 1) + 1 := by omega
  refine Eq.symm ?_
  refine (drIn_eq_cast_dr Fl (N + 1) (N + 1)
    (StableAdams.ArithmeticFractureSquare.SimplicialModel.castE R Fl (r := N + 1) ha hn w)).trans ?_
  refine (congrArg _ (StableAdams.ArithmeticFractureSquare.SerreSS.dr_castE R Fl ha hn w)).trans ?_
  exact StableAdams.ArithmeticFractureSquare.SerreSS.castE_trans R Fl _ _ _ _ _

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The first possible Serre transgression as an actual linear map on second-page groups. -/
noncomputable def serreTransgressionPage {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 (N + 2) (N + 2) →ₗ[R]
      E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 0 (N + 1) := by
  let Fl := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p
  let hF := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p
  have hrow := rowIncl_before_transgression p N hC
  have hleft := left_before_transgression_bijective p N hC
  exact (leftPretransEquiv Fl hF N hleft).symm.toLinearMap ∘ₗ
    transgressionPageDifferential p N ∘ₗ
    (rowPretransEquiv Fl hF N hrow).symm.toLinearMap

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
set_option maxHeartbeats 800000 in
/-- The actual Serre page transgression has the permanent bottom row as its kernel. -/
theorem mem_permPart_iff_serreTransgressionPage_zero {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (e : E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 (N + 2) (N + 2)) :
    e ∈ permPart (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p)
        (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p) (N + 2) ↔
      serreTransgressionPage p N hC e = 0 := by
  let Fl := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p
  let hF := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p
  let row := rowPretransEquiv Fl hF N (rowIncl_before_transgression p N hC)
  let left := leftPretransEquiv Fl hF N (left_before_transgression_bijective p N hC)
  let cast : E Fl (N + 1)
      ((((N : ℤ) + 2) - ((N + 1 : ℕ) + 1))) (N + 2 - 1) ≃ₗ[R]
      E Fl (N + 1) 0 (N + 1) := StableAdams.ArithmeticFractureSquare.SimplicialModel.castE R Fl (r := N + 1)
    (show (((N : ℤ) + 2) - ((N + 1 : ℕ) + 1)) = 0 by omega)
    (show N + 2 - 1 = N + 1 by omega)
  rw [mem_permPart_iff_dr_rowPretransEquiv_symm_zero Fl hF N
    (rowIncl_before_transgression p N hC) e]
  change dr Fl (N + 1) (N + 2) (N + 2) (row.symm e) = 0 ↔
    left.symm (cast (dr Fl (N + 1) (N + 2) (N + 2) (row.symm e))) = 0
  constructor
  · intro hd
    rw [hd, map_zero, map_zero]
  · intro ht
    have hc : cast (dr Fl (N + 1) (N + 2) (N + 2) (row.symm e)) = 0 := by
      apply left.symm.injective
      simpa only [map_zero] using ht
    apply cast.injective
    simpa only [map_zero] using hc

set_option maxHeartbeats 400000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The image of the actual page transgression is the kernel of the left edge. -/
theorem leftEdgeProj_zero_iff_exists_serreTransgressionPage {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (eF : E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 0 (N + 1)) :
    leftEdgeProj (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p) (N + 1) eF = 0 ↔
      ∃ eB : E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 (N + 2) (N + 2),
        serreTransgressionPage p N hC eB = eF := by
  let Fl := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p
  let hF := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p
  let row := rowPretransEquiv Fl hF N (rowIncl_before_transgression p N hC)
  let left := leftPretransEquiv Fl hF N (left_before_transgression_bijective p N hC)
  let cast : E Fl (N + 1) (N + 2) (N + 2) ≃ₗ[R]
      E Fl (N + 1) ((0 : ℤ) + (((N + 1 : ℕ) : ℤ) + 1)) ((N + 1) + 1) :=
    StableAdams.ArithmeticFractureSquare.SimplicialModel.castE R Fl (r := N + 1)
      (show ((N : ℤ) + 2) = (0 : ℤ) + (((N + 1 : ℕ) : ℤ) + 1) by omega)
      (show N + 2 = (N + 1) + 1 by omega)
  rw [leftEdgeProj_eq_zero_iff_exists_incoming Fl hF N eF]
  constructor
  · rintro ⟨wIn, hw⟩
    let wRow := cast.symm wIn
    refine ⟨row wRow, ?_⟩
    change left.symm (transgressionPageDifferential p N
      (row.symm (row wRow))) = eF
    rw [row.symm_apply_apply, transgressionPageDifferential_eq_drIn,
      cast.apply_symm_apply, hw]
    change left.symm (left eF) = eF
    exact left.symm_apply_apply eF
  · rintro ⟨eB, heq⟩
    let wRow := row.symm eB
    refine ⟨cast wRow, ?_⟩
    rw [← transgressionPageDifferential_eq_drIn]
    have hleft : left (serreTransgressionPage p N hC eB) =
        transgressionPageDifferential p N wRow := by
      change left (left.symm (transgressionPageDifferential p N wRow)) = _
      rw [left.apply_symm_apply]
    rw [← hleft, heq]
    rfl

set_option maxHeartbeats 1600000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Exactness at base homology for the actual Serre page transgression. -/
theorem base_image_iff_serreTransgressionPage_zero {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (e : E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 ((N + 2 : ℕ) : ℤ) (N + 2)) :
    (∃ z : StableAdams.ArithmeticFractureSquare.SerreSS.singH R X (N + 2),
      ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 2)) z =
        StableAdams.ArithmeticFractureSquare.SerreSS.serreBottomRowMap R p (N + 2) e) ↔
      serreTransgressionPage p N hC e = 0 := by
  have hrow := StableAdams.ArithmeticFractureSquare.SerreSS.serre_bottom_row R p b₀ (N + 2)
  have hinj := hrow.2.1.1
  have hrange := hrow.2.2.1
  rw [← LinearMap.mem_range, hrange]
  refine Iff.trans ⟨fun hm => ?_, fun he => Submodule.mem_map_of_mem he⟩
    (mem_permPart_iff_serreTransgressionPage_zero p N hC e)
  obtain ⟨e', he', heq⟩ := Submodule.mem_map.1 hm
  have h' := hinj heq
  rw [← h']
  exact he'

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The coinvariant fibre edge vanishes exactly when its second-page class dies
under the left-edge projection. -/
theorem coinvEdge_eq_zero_iff_leftEdgeProj_eq_zero {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ)
    (c : StableAdams.ArithmeticFractureSquare.SerreSS.Coinv R n p b₀) :
    StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R n p b₀ c = 0 ↔
      leftEdgeProj (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p) n
        ((StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R n p b₀).symm c) = 0 := by
  constructor
  · intro h
    simp only [StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at h
    have h' : (leftEdgeEquiv (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p) n)
        (leftEdgeProj (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p) n
          ((StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R n p b₀).symm c)) = 0 := by
      apply Subtype.val_injective
      simpa only [Submodule.coe_subtype, Submodule.coe_zero] using h
    exact (leftEdgeEquiv (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p) n).injective h'
  · intro h
    simp only [StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge, LinearMap.comp_apply,
      LinearEquiv.coe_coe, h, map_zero]

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The first Serre transgression with target the supplied fibre coinvariants. -/
noncomputable def serreTransgressionCoinv {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 (N + 2) (N + 2) →ₗ[R]
      StableAdams.ArithmeticFractureSquare.SerreSS.Coinv R (N + 1) p b₀ :=
  (StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R (N + 1) p b₀).toLinearMap ∘ₗ
    serreTransgressionPage p N hC

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The connected-fibre identification of the Serre bottom row with base homology. -/
noncomputable def serreBottomRowEquiv {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ) :
    E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 n n ≃ₗ[R]
      StableAdams.ArithmeticFractureSquare.SerreSS.singH R B n :=
  LinearEquiv.ofBijective (StableAdams.ArithmeticFractureSquare.SerreSS.serreBottomRowMap R p n)
    (StableAdams.ArithmeticFractureSquare.SerreSS.serre_bottom_row R p b₀ n).2.1

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
set_option maxHeartbeats 800000 in
/-- The first Serre transgression on actual base homology. -/
noncomputable def serreTransgression {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    StableAdams.ArithmeticFractureSquare.SerreSS.singH R B (N + 2) →ₗ[R]
      StableAdams.ArithmeticFractureSquare.SerreSS.Coinv R (N + 1) p b₀ :=
  serreTransgressionCoinv p b₀ N hC ∘ₗ
    (serreBottomRowEquiv p b₀ (N + 2)).symm.toLinearMap

set_option maxHeartbeats 400000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Exactness of the page transgression at the fibre coinvariants. -/
theorem coinvEdge_zero_iff_exists_serreTransgressionCoinv {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (c : StableAdams.ArithmeticFractureSquare.SerreSS.Coinv R (N + 1) p b₀) :
    StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R (N + 1) p b₀ c = 0 ↔
      ∃ eB : E (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) 1 (N + 2) (N + 2),
        serreTransgressionCoinv p b₀ N hC eB = c := by
  rw [coinvEdge_eq_zero_iff_leftEdgeProj_eq_zero p b₀ (N + 1) c,
    leftEdgeProj_zero_iff_exists_serreTransgressionPage p N hC]
  constructor
  · rintro ⟨eB, heB⟩
    refine ⟨eB, ?_⟩
    change (StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R (N + 1) p b₀)
      (serreTransgressionPage p N hC eB) = c
    rw [heB, LinearEquiv.apply_symm_apply]
  · rintro ⟨eB, heB⟩
    refine ⟨eB, ?_⟩
    apply (StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R (N + 1) p b₀).injective
    change serreTransgressionCoinv p b₀ N hC eB =
      (StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R (N + 1) p b₀)
        ((StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R (N + 1) p b₀).symm c)
    rw [heB, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 400000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Exactness of the total-to-base homology map and the actual transgression. -/
theorem base_image_iff_serreTransgression_zero {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (y : StableAdams.ArithmeticFractureSquare.SerreSS.singH R B (N + 2)) :
    (∃ z : StableAdams.ArithmeticFractureSquare.SerreSS.singH R X (N + 2),
      ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 2)) z = y) ↔
      serreTransgression p b₀ N hC y = 0 := by
  let e := (serreBottomRowEquiv p b₀ (N + 2)).symm y
  have h := base_image_iff_serreTransgressionPage_zero p b₀ N hC e
  have he : StableAdams.ArithmeticFractureSquare.SerreSS.serreBottomRowMap R p (N + 2) e = y :=
    (serreBottomRowEquiv p b₀ (N + 2)).apply_symm_apply y
  rw [he] at h
  constructor
  · intro hz
    have hp := h.mp hz
    change (StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R (N + 1) p b₀)
      (serreTransgressionPage p N hC e) = 0
    rw [hp, map_zero]
  · intro ht
    apply h.mpr
    apply (StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R (N + 1) p b₀).injective
    have hz : serreTransgressionCoinv p b₀ N hC e = 0 := by
      simpa only [serreTransgression, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using ht
    simpa only [serreTransgressionCoinv, LinearMap.comp_apply,
      LinearEquiv.coe_coe, map_zero] using hz

set_option maxHeartbeats 400000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Exactness of the transgression and fibre-coinvariant edge. -/
theorem coinvEdge_zero_iff_exists_serreTransgression {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (c : StableAdams.ArithmeticFractureSquare.SerreSS.Coinv R (N + 1) p b₀) :
    StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R (N + 1) p b₀ c = 0 ↔
      ∃ y : StableAdams.ArithmeticFractureSquare.SerreSS.singH R B (N + 2),
        serreTransgression p b₀ N hC y = c := by
  rw [coinvEdge_zero_iff_exists_serreTransgressionCoinv p b₀ N hC]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨serreBottomRowEquiv p b₀ (N + 2) e, ?_⟩
    simpa only [serreTransgression, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using he
  · rintro ⟨y, hy⟩
    refine ⟨(serreBottomRowEquiv p b₀ (N + 2)).symm y, ?_⟩
    simpa only [serreTransgression, LinearMap.comp_apply,
      LinearEquiv.coe_coe] using hy

set_option maxHeartbeats 400000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The first two exactness equalities in the integral Serre five-term sequence. -/
theorem serre_transgression_exact {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    LinearMap.range ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 2)) =
        LinearMap.ker (serreTransgression p b₀ N hC) ∧
      LinearMap.range (serreTransgression p b₀ N hC) =
        LinearMap.ker (StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R (N + 1) p b₀) := by
  constructor
  · ext y
    change (∃ z, ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 2)) z = y) ↔
      serreTransgression p b₀ N hC y = 0
    exact base_image_iff_serreTransgression_zero p b₀ N hC y
  · ext c
    change (∃ y, serreTransgression p b₀ N hC y = c) ↔
      StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R (N + 1) p b₀ c = 0
    exact (coinvEdge_zero_iff_exists_serreTransgression p b₀ N hC c).symm

end TransgressionIndices

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- A connected fibration with fibre homology vanishing through `N` preserves homology
through `N`. The map is the actual singular homology map of the projection. -/
theorem bijective_homologyMap_through {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N n : ℕ) (hn : n ≤ N)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    Function.Bijective
      (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom := by
  have hrow := serre_row_through p N hC
  obtain ⟨-, hbij, hrange, hker⟩ :=
    StableAdams.ArithmeticFractureSquare.SerreSS.serre_bottom_row_mathlib R p b₀ n
  have hperm : StableAdams.ArithmeticFractureSquare.FilteredSpectral.permPart _
      (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p) n = ⊤ :=
    LinearMap.range_eq_top.2
      (rowIncl_surjective _ (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p)
        hrow (by omega) _ _)
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, hker]
    simp only [StableAdams.ArithmeticFractureSquare.SerreSS.serreFHM,
      FH_eq_bot _ (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p)
        hrow hn n le_rfl, Submodule.map_bot]
  · rw [← LinearMap.range_eq_top, hrange, hperm, Submodule.map_top,
      LinearMap.range_eq_top]
    exact hbij.2

end BoundedSerre

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The image of the fibre's homology is exactly the zeroth Serre filtration term,
even when monodromy is nontrivial. -/
theorem range_fibre_inclusion_eq_serreFH_zero {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ) :
    LinearMap.range (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
      (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) n) =
        StableAdams.ArithmeticFractureSquare.SerreSS.serreFH R p 0 n := by
  let hF := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p
  apply le_antisymm
  · exact (StableAdams.ArithmeticFractureSquare.SerreSS.serre_left_edge_range R p b₀ n).1
  · intro y hy
    obtain ⟨q, hq⟩ := (StableAdams.ArithmeticFractureSquare.FilteredSpectral.leftEdgeEquiv hF n).surjective ⟨y, hy⟩
    obtain ⟨e, he⟩ := StableAdams.ArithmeticFractureSquare.FilteredSpectral.leftEdgeProj_surjective hF n q
    let c := StableAdams.ArithmeticFractureSquare.SerreSS.serreLeftEdgeCoinv R n p b₀ e
    obtain ⟨x, hx⟩ := StableAdams.ArithmeticFractureSquare.SerreSS.coinv_proj_surjective R n p b₀ c
    refine ⟨x, ?_⟩
    rw [StableAdams.ArithmeticFractureSquare.SerreSS.serre_left_edge_factor_coinv]
    simp only [LinearMap.comp_apply] at hx ⊢
    rw [hx]
    change StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R n p b₀ c = y
    simp only [StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    dsimp [c]
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val (he ▸ hq)

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The fibre inclusion and coinvariant edge have the same image in total homology. -/
theorem range_coinvEdge_eq_range_fibre_inclusion {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ) :
    LinearMap.range (StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R n p b₀) =
      LinearMap.range (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
        (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) n) := by
  ext z
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨x, hx⟩ := StableAdams.ArithmeticFractureSquare.SerreSS.coinv_proj_surjective R n p b₀ c
    refine ⟨x, ?_⟩
    rw [StableAdams.ArithmeticFractureSquare.SerreSS.serre_left_edge_factor_coinv]
    simp only [LinearMap.comp_apply, hx]
    exact hc
  · rintro ⟨x, hx⟩
    refine ⟨((StableAdams.ArithmeticFractureSquare.SerreSS.coinvRel R n p b₀).mkQ ∘ₗ
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcEquivHomology
        (StableAdams.ArithmeticFractureSquare.SerreSS.singChains R
          (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀)) n).toLinearMap) x, ?_⟩
    rw [StableAdams.ArithmeticFractureSquare.SerreSS.serre_left_edge_factor_coinv] at hx
    simpa only [LinearMap.comp_apply] using hx

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- At the first potentially nonzero fibre degree, the fibre inclusion has image the
kernel of the total-to-base homology map. -/
theorem exact_fibre_to_total_to_base_next {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    LinearMap.range (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
      (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) (N + 1)) =
      LinearMap.ker ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 1)) := by
  let hF := StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration_firstQuadrant R p
  have hmid := BoundedSerre.serre_middle_page_zero p N hC
  have hFH := BoundedSerre.FH_prev_eq_FH_zero
    (StableAdams.ArithmeticFractureSquare.SerreSS.serreFiltration R p) hF (N + 1) (by omega) hmid
  have hker := (StableAdams.ArithmeticFractureSquare.SerreSS.serre_bottom_row R p b₀ (N + 1)).2.2.2
  calc
    LinearMap.range (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
        (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) (N + 1)) =
        StableAdams.ArithmeticFractureSquare.SerreSS.serreFH R p 0 (N + 1) :=
      range_fibre_inclusion_eq_serreFH_zero p b₀ (N + 1)
    _ = StableAdams.ArithmeticFractureSquare.SerreSS.serreFH R p (((N + 1 : ℕ) : ℤ) - 1) (N + 1) := hFH.symm
    _ = LinearMap.ker ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 1)) := hker.symm

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The genuine five-term Serre sequence through fibre coinvariants:
`H_{N+2}(X) → H_{N+2}(B) → H_{N+1}(F)_{π₁B} → H_{N+1}(X) → H_{N+1}(B)`. -/
theorem serre_five_term_exact {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    LinearMap.range ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 2)) =
        LinearMap.ker (BoundedSerre.serreTransgression p b₀ N hC) ∧
      LinearMap.range (BoundedSerre.serreTransgression p b₀ N hC) =
        LinearMap.ker (StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R (N + 1) p b₀) ∧
      LinearMap.range (StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R (N + 1) p b₀) =
        LinearMap.ker ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 1)) := by
  obtain ⟨hbase, hcoinv⟩ := BoundedSerre.serre_transgression_exact p b₀ N hC
  exact ⟨hbase, hcoinv,
    (range_coinvEdge_eq_range_fibre_inclusion p b₀ (N + 1)).trans
      (exact_fibre_to_total_to_base_next p b₀ N hC)⟩

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Over a simply connected base, the genuine monodromy relation is zero. -/
theorem coinvRel_eq_bot_of_simplyConnected {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B] (b₀ : B) (n : ℕ) :
    StableAdams.ArithmeticFractureSquare.SerreSS.coinvRel R n p b₀ = ⊥ := by
  apply le_antisymm
  · rw [StableAdams.ArithmeticFractureSquare.SerreSS.coinvRel]
    apply Submodule.span_le.mpr
    rintro k ⟨γ, h, rfl⟩
    have hγ := (SimplyConnectedSpace.paths_homotopic γ (Path.refl b₀)).some
    rw [StableAdams.ArithmeticFractureSquare.SerreSingularTransport.monodromy_eq_of_homotopy R n p hγ,
      StableAdams.ArithmeticFractureSquare.SerreSingularTransport.monodromy_refl]
    simp
  · exact bot_le

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Fibre homology is linearly equivalent to coinvariants over a simply connected base. -/
noncomputable def fibreHomologyCoinvEquiv {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B] (b₀ : B) (n : ℕ) :
    StableAdams.ArithmeticFractureSquare.SerreSS.singH R
      (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) n ≃ₗ[R]
      StableAdams.ArithmeticFractureSquare.SerreSS.Coinv R n p b₀ :=
  (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcEquivHomology
    (StableAdams.ArithmeticFractureSquare.SerreSS.singChains R
      (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀)) n).trans
    ((StableAdams.ArithmeticFractureSquare.SerreSS.coinvRel R n p b₀).quotEquivOfEqBot
      (coinvRel_eq_bot_of_simplyConnected p b₀ n)).symm

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The coinvariant edge is the actual fibre-inclusion homology map when the base is simply connected. -/
theorem coinvEdge_comp_fibreHomologyCoinvEquiv {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B] (b₀ : B) (n : ℕ) :
    StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R n p b₀ ∘ₗ
      (fibreHomologyCoinvEquiv p b₀ n).toLinearMap =
    StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
      (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) n := by
  rw [StableAdams.ArithmeticFractureSquare.SerreSS.serre_left_edge_factor_coinv]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    fibreHomologyCoinvEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEqBot_symm_apply]
  rfl

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The first Serre transgression with target actual fibre homology over a simply connected base. -/
noncomputable def serreTransgressionFibre {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    StableAdams.ArithmeticFractureSquare.SerreSS.singH R B (N + 2) →ₗ[R]
      StableAdams.ArithmeticFractureSquare.SerreSS.singH R
        (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) (N + 1) :=
  (fibreHomologyCoinvEquiv p b₀ (N + 1)).symm.toLinearMap ∘ₗ
    BoundedSerre.serreTransgression p b₀ N hC

set_option maxHeartbeats 400000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- The five-term Serre sequence with actual fibre homology and inclusion maps
over a simply connected base. -/
theorem serre_five_term_exact_simplyConnected {R : Type u} [CommRing R]
    {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u}))) :
    LinearMap.range ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 2)) =
        LinearMap.ker (serreTransgressionFibre p b₀ N hC) ∧
      LinearMap.range (serreTransgressionFibre p b₀ N hC) =
        LinearMap.ker (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
          (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) (N + 1)) ∧
      LinearMap.range (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
        (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) (N + 1)) =
        LinearMap.ker ((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 1)) := by
  let e := fibreHomologyCoinvEquiv (R := R) p b₀ (N + 1)
  obtain ⟨hbase, hcoinv, -⟩ := serre_five_term_exact p b₀ N hC
  have htrans (y : StableAdams.ArithmeticFractureSquare.SerreSS.singH R B (N + 2)) :
      e (serreTransgressionFibre p b₀ N hC y) =
        BoundedSerre.serreTransgression p b₀ N hC y := by
    change e (e.symm (BoundedSerre.serreTransgression p b₀ N hC y)) = _
    exact e.apply_symm_apply _
  have hedge (x : StableAdams.ArithmeticFractureSquare.SerreSS.singH R
      (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) (N + 1)) :
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
        (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) (N + 1)) x =
        (StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R (N + 1) p b₀) (e x) := by
    have h := LinearMap.congr_fun
      (coinvEdge_comp_fibreHomologyCoinvEquiv p b₀ (N + 1)) x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using h.symm
  refine ⟨?_, ?_, exact_fibre_to_total_to_base_next p b₀ N hC⟩
  · rw [hbase]
    ext y
    change BoundedSerre.serreTransgression p b₀ N hC y = 0 ↔
      serreTransgressionFibre p b₀ N hC y = 0
    constructor
    · intro hy
      apply e.injective
      rw [htrans, map_zero]
      exact hy
    · intro hy
      rw [← htrans, hy, map_zero]
  · ext x
    change (∃ y, serreTransgressionFibre p b₀ N hC y = x) ↔
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
        (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) (N + 1)) x = 0
    constructor
    · rintro ⟨y, hy⟩
      have hcy : BoundedSerre.serreTransgression p b₀ N hC y ∈
          LinearMap.ker (StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R (N + 1) p b₀) := by
        rw [← hcoinv]
        exact ⟨y, rfl⟩
      have heq : e x = BoundedSerre.serreTransgression p b₀ N hC y := by
        rw [← htrans, hy]
      rw [hedge, heq]
      exact hcy
    · intro hx
      have hcx : e x ∈ LinearMap.range
          (BoundedSerre.serreTransgression p b₀ N hC) := by
        rw [hcoinv]
        change (StableAdams.ArithmeticFractureSquare.SerreSS.coinvEdge R (N + 1) p b₀) (e x) = 0
        rw [← hedge]
        exact hx
      obtain ⟨y, hy⟩ := hcx
      refine ⟨y, ?_⟩
      apply e.injective
      rw [htrans]
      exact hy

/-- Locality passes to the middle group of a five-term exact sequence when the other
four groups are local. This is the additive five lemma applied to multiplication by `s`. -/
theorem local_of_exact_five (S : Submonoid ℤ)
    {A₁ A₂ A₃ A₄ A₅ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup A₄] [AddCommGroup A₅]
    (f₁ : A₁ →+ A₂) (f₂ : A₂ →+ A₃) (f₃ : A₃ →+ A₄) (f₄ : A₄ →+ A₅)
    (h₁ : Function.Exact f₁ f₂) (h₂ : Function.Exact f₂ f₃)
    (h₃ : Function.Exact f₃ f₄)
    (hA₁ : LocalizationCalculus.IsLocal S A₁)
    (hA₂ : LocalizationCalculus.IsLocal S A₂)
    (hA₄ : LocalizationCalculus.IsLocal S A₄)
    (hA₅ : LocalizationCalculus.IsLocal S A₅) :
    LocalizationCalculus.IsLocal S A₃ := by
  intro s hs
  let z₁ : A₁ →+ A₁ := zsmulAddGroupHom s
  let z₂ : A₂ →+ A₂ := zsmulAddGroupHom s
  let z₃ : A₃ →+ A₃ := zsmulAddGroupHom s
  let z₄ : A₄ →+ A₄ := zsmulAddGroupHom s
  let z₅ : A₅ →+ A₅ := zsmulAddGroupHom s
  have comm₁ : f₁.comp z₁ = z₂.comp f₁ := by
    ext a
    exact map_zsmul f₁ s a
  have comm₂ : f₂.comp z₂ = z₃.comp f₂ := by
    ext a
    exact map_zsmul f₂ s a
  have comm₃ : f₃.comp z₃ = z₄.comp f₃ := by
    ext a
    exact map_zsmul f₃ s a
  have comm₄ : f₄.comp z₄ = z₅.comp f₄ := by
    ext a
    exact map_zsmul f₄ s a
  have hz : Function.Bijective z₃ :=
    AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      f₁ f₂ f₃ f₄ f₁ f₂ f₃ f₄ z₁ z₂ z₃ z₄ z₅
      comm₁ comm₂ comm₃ comm₄
      h₁ h₂ h₃ h₁ h₂ h₃
      (hA₁ s hs).2 (hA₂ s hs) (hA₄ s hs) (hA₅ s hs).1
  exact hz

set_option maxHeartbeats 400000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- Locality of the first nonzero fibre homology follows from the actual
five-term Serre sequence over a simply connected base. -/
theorem local_fibre_homology_of_five (S : Submonoid ℤ)
    {R : Type u} [CommRing R] {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] (N : ℕ)
    (hC : ∀ (b : ℕ), b + 1 ≤ N →
      ∀ (y : (TopCat.toSSet.obj B) _⦋0⦌),
        CategoryTheory.Limits.IsZero
          (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH R (b + 1)
            (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (hXhigh : LocalizationCalculus.IsLocal S (StableAdams.ArithmeticFractureSquare.SerreSS.singH R X (N + 2)))
    (hBhigh : LocalizationCalculus.IsLocal S (StableAdams.ArithmeticFractureSquare.SerreSS.singH R B (N + 2)))
    (hXlow : LocalizationCalculus.IsLocal S (StableAdams.ArithmeticFractureSquare.SerreSS.singH R X (N + 1)))
    (hBlow : LocalizationCalculus.IsLocal S (StableAdams.ArithmeticFractureSquare.SerreSS.singH R B (N + 1))) :
    LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH R
        (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) (N + 1)) := by
  obtain ⟨h₁, h₂, h₃⟩ := serre_five_term_exact_simplyConnected p b₀ N hC
  exact local_of_exact_five S
    (((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 2)).toAddMonoidHom)
    ((serreTransgressionFibre p b₀ N hC).toAddMonoidHom)
    ((StableAdams.ArithmeticFractureSquare.SimplicialModel.hcMap
      (StableAdams.ArithmeticFractureSquare.SerreSS.fibreInclChains R p b₀) (N + 1)).toAddMonoidHom)
    (((StableAdams.ArithmeticFractureSquare.SerreSS.serreProj R p).Hmap (N + 1)).toAddMonoidHom)
    (LinearMap.exact_iff.mpr h₁.symm)
    (LinearMap.exact_iff.mpr h₂.symm)
    (LinearMap.exact_iff.mpr h₃.symm)
    hXhigh hBhigh hXlow hBlow

private theorem low_homotopy_trivial {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (k : ℕ) (hk : k < 2) :
    Subsingleton (HomotopyGroup (Fin k) X x) := by
  interval_cases k
  · exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).subsingleton_congr.mpr inferInstance
  · exact (HomotopyGroup.pi1MulEquivFundamentalGroup (X := X) (x := x)).subsingleton_congr.mpr inferInstance

/-- A path connected space with trivial fundamental group at one point is simply connected. -/
theorem simplyConnected_of_subsingleton_fundamentalGroup (Y : Type u)
    [TopologicalSpace Y] [PathConnectedSpace Y] (y₀ : Y)
    [Subsingleton (FundamentalGroup Y y₀)] : SimplyConnectedSpace Y := by
  apply (simply_connected_iff_loops_nullhomotopic).2
  refine ⟨inferInstance, ?_⟩
  intro y γ
  have h' : (End.of (⟦γ⟧ : Path.Homotopic.Quotient y y) : FundamentalGroup Y y) =
      End.of (⟦Path.refl y⟧ : Path.Homotopic.Quotient y y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y y₀).injective
      (Subsingleton.elim _ _)
  have h : (⟦γ⟧ : Path.Homotopic.Quotient y y) = ⟦Path.refl y⟧ := congrArg End.asHom h'
  exact Quotient.exact h

set_option linter.style.haveILetI false in
/-- Every positive Postnikov stage of a simply connected space is simply connected. -/
theorem simplyConnected_postnikov_stage {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (hX : Telescope.HasPointedCWType X x)
    (hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (k : ℕ) :
    SimplyConnectedSpace (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) := by
  letI : PathConnectedSpace (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) :=
    StableAdams.ArithmeticFractureSquare.PostnikovTower.pathConnectedSpace_P hX hab (k + 1)
  have hπX : Subsingleton (HomotopyGroup (Fin 1) X x) :=
    low_homotopy_trivial x 1 (by omega)
  have hπP : Subsingleton (HomotopyGroup (Fin 1)
      (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1))
      (StableAdams.ArithmeticFractureSquare.PostnikovTower.base hX hab (k + 1))) := by
    letI := hπX
    exact (StableAdams.ArithmeticFractureSquare.PostnikovTower.bijective_map_unit hX hab (k + 1) 1
      (by omega)).2.subsingleton
  letI : Subsingleton (FundamentalGroup
      (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1))
      (StableAdams.ArithmeticFractureSquare.PostnikovTower.base hX hab (k + 1))) :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup).subsingleton_congr.mp hπP
  exact simplyConnected_of_subsingleton_fundamentalGroup _
    (StableAdams.ArithmeticFractureSquare.PostnikovTower.base hX hab (k + 1))

open HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
set_option linter.style.haveILetI false in
/-- Positive homology locality propagates across an actual higher Postnikov-stage fibration. -/
theorem local_postnikov_stage_of_local_fibre {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (hX : Telescope.HasPointedCWType X x)
    (hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (S : Submonoid ℤ) (k : ℕ)
    (hB : ∀ a : ℕ, 0 < a → LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) a))
    (hK : ∀ b : ℕ, 0 < b → LocalizationCalculus.IsLocal S
      (IntegralHomology
        (StableAdams.ArithmeticFractureSquare.HigherEM.KA
          (Additive (HomotopyGroup (Fin (k + 2)) X x)) k) b))
    (n : ℕ) :
    LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 2)) (n + 1)) := by
  let p : StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 2) ⟶
      StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1) :=
    TopCat.ofHom (StableAdams.ArithmeticFractureSquare.PostnikovTower.proj hX hab (k + 1))
  letI : HomotopicalAlgebra.Fibration (TopCat.toSSet.map p) :=
    StableAdams.ArithmeticFractureSquare.SerreSingularTransport.isKanFibration_toSSet_map p
      (StableAdams.ArithmeticFractureSquare.PostnikovFibers.isSerreFibration_proj hX hab k)
  letI : SimplyConnectedSpace (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) :=
    simplyConnected_postnikov_stage x hX hab k
  let b₀ := StableAdams.ArithmeticFractureSquare.PostnikovTower.base hX hab (k + 1)
  letI : PathConnectedSpace (p.hom ⁻¹' {b₀}) :=
    StableAdams.ArithmeticFractureSquare.PostnikovFibers.pathConnectedSpace_Fib hX hab k
  obtain ⟨F, hFbase, hmap, hweak, ⟨e, he⟩⟩ :=
    StableAdams.ArithmeticFractureSquare.PostnikovFibers.exists_basedHomotopyEquiv_K hX hab k
  let E : ContinuousMap.HomotopyEquiv
      (StableAdams.ArithmeticFractureSquare.HigherEM.KA
        (Additive (HomotopyGroup (Fin (k + 2)) X x)) k)
      (StableAdams.ArithmeticFractureSquare.PostnikovFibers.Fib hX hab k) :=
    { toFun := e.toFun, invFun := e.invFun,
      left_inv := ⟨e.left.toHomotopy⟩, right_inv := ⟨e.right.toHomotopy⟩ }
  have hFib (b : ℕ) (hb : 0 < b) : LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovFibers.Fib hX hab k) b) :=
    local_homology_of_homotopyEquiv S E b (hK b hb)
  have hF (b : ℕ) (hb : 0 < b) : LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH (ULift.{u} ℤ) b
        (TopCat.toSSet.obj (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀))) := by
    exact local_of_addEquiv S
      (StableAdams.ArithmeticFractureSquare.SerreSS.abutmentIso (ULift.{u} ℤ)
        (TopCat.of (StableAdams.ArithmeticFractureSquare.PostnikovFibers.Fib hX hab k)) b).toLinearEquiv.toAddEquiv
      (hFib b hb)
  exact local_serre_integral_homology_positive S p b₀
    (fun b hb γ => trivial_monodromy_of_simply_connected_base p b₀ b γ)
    hF hB n

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
set_option linter.style.haveILetI false in
/-- Positive integral homology of the actual connected-cover fibre vanishes through
the Postnikov stage degree at every simplicial vertex of the base. -/
theorem isZero_postnikov_unit_vertex_fibre_NH {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (hX : Telescope.HasPointedCWType X x)
    (hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (k b : ℕ) (hb : b + 1 ≤ k + 1)
    (y : (TopCat.toSSet.obj (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1))) _⦋0⦌) :
    CategoryTheory.Limits.IsZero
      (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH (ULift.{u} ℤ) (b + 1)
        (fibre (TopCat.toSSet.map
          (TopCat.ofHom (StableAdams.ArithmeticFractureSquare.ConnectedCover.totProj hX hab k))) y : SSet.{u})) := by
  let p : TopCat.of (StableAdams.ArithmeticFractureSquare.ConnectedCover.Tot hX hab k) ⟶
      StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1) :=
    TopCat.ofHom (StableAdams.ArithmeticFractureSquare.ConnectedCover.totProj hX hab k)
  letI : Fibration (TopCat.toSSet.map p) :=
    StableAdams.ArithmeticFractureSquare.SerreSingularTransport.isKanFibration_toSSet_map p
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.isSerreFibration_totProj hX hab k)
  letI : PathConnectedSpace (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) :=
    StableAdams.ArithmeticFractureSquare.PostnikovTower.pathConnectedSpace_P hX hab (k + 1)
  let b₀ := StableAdams.ArithmeticFractureSquare.PostnikovTower.base hX hab (k + 1)
  have hπ : ∀ j < k + 2, Subsingleton (HomotopyGroup (Fin j)
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.Cov hX hab k)
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.covBase hX hab k)) := by
    intro j hj
    exact StableAdams.ArithmeticFractureSquare.ConnectedCover.subsingleton_homotopyGroup_Cov_lt_base
      hX hab k j hj
  have hzero : CategoryTheory.Limits.IsZero
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.ConnectedCover.Cov hX hab k) (b + 1)) :=
    TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
      (n := k + 2) hπ (ULift.{u} ℤ) (by omega) (by omega)
  exact hzero.of_iso
    ((StableAdams.ArithmeticFractureSquare.SerreSingularTransport.nHIso (ULift.{u} ℤ) (b + 1)
      (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fibreIso y _ rfl)).symm ≪≫
      (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.monodromy (ULift.{u} ℤ) (b + 1) p
        (PathConnectedSpace.somePath b₀ (TopCat.toSSetObj₀Equiv y))).symm ≪≫
      StableAdams.ArithmeticFractureSquare.SerreSS.abutmentIso (ULift.{u} ℤ)
        (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) (b + 1))

open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
set_option linter.style.haveILetI false in
/-- The mapping-path projection of the Postnikov unit preserves integral homology through
the stage's homotopy degree. -/
theorem bijective_postnikov_totProj_homology {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (hX : Telescope.HasPointedCWType X x)
    (hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (k n : ℕ) (hn : n ≤ k + 1) :
    Function.Bijective
      (SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (StableAdams.ArithmeticFractureSquare.ConnectedCover.totProj hX hab k)))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).hom := by
  let p : TopCat.of (StableAdams.ArithmeticFractureSquare.ConnectedCover.Tot hX hab k) ⟶
      StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1) :=
    TopCat.ofHom (StableAdams.ArithmeticFractureSquare.ConnectedCover.totProj hX hab k)
  letI : Fibration (TopCat.toSSet.map p) :=
    StableAdams.ArithmeticFractureSquare.SerreSingularTransport.isKanFibration_toSSet_map p
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.isSerreFibration_totProj hX hab k)
  letI : PathConnectedSpace (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) :=
    StableAdams.ArithmeticFractureSquare.PostnikovTower.pathConnectedSpace_P hX hab (k + 1)
  let b₀ := StableAdams.ArithmeticFractureSquare.PostnikovTower.base hX hab (k + 1)
  letI : PathConnectedSpace (p.hom ⁻¹' {b₀}) :=
    StableAdams.ArithmeticFractureSquare.ConnectedCover.pathConnectedSpace_Cov hX hab k
  have hC (b : ℕ) (hb : b + 1 ≤ k + 1)
      (y : (TopCat.toSSet.obj (TopCat.of
        (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)))) _⦋0⦌) :
      CategoryTheory.Limits.IsZero
        (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH (ULift.{u} ℤ) (b + 1)
          (fibre (TopCat.toSSet.map p) y : SSet.{u})) := by
    exact isZero_postnikov_unit_vertex_fibre_NH x hX hab k b hb y
  exact BoundedSerre.bijective_homologyMap_through p b₀ (k + 1) n hn hC

/-- In degrees through `k+1`, locality of `X` and locality of its `k+1`-st Postnikov
stage are equivalent. The degree-zero instance is valid under the stated comparison too. -/
theorem local_homology_postnikov_iff {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (hX : Telescope.HasPointedCWType X x)
    (hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (S : Submonoid ℤ) (k n : ℕ) (hn : n ≤ k + 1) :
    LocalizationCalculus.IsLocal S (IntegralHomology X n) ↔
      LocalizationCalculus.IsLocal S
        (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) n) := by
  let eTot : ContinuousMap.HomotopyEquiv X
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.Tot hX hab k) :=
    StableAdams.ArithmeticFractureSquare.MappingPathCW.mappingPathHomotopyEquiv
      (StableAdams.ArithmeticFractureSquare.PostnikovTower.unit hX hab (k + 1))
  let eStage : IntegralHomology (StableAdams.ArithmeticFractureSquare.ConnectedCover.Tot hX hab k) n ≃+
      IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) n :=
    (LinearEquiv.ofBijective
      (SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (StableAdams.ArithmeticFractureSquare.ConnectedCover.totProj hX hab k)))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).hom
      (bijective_postnikov_totProj_homology x hX hab k n hn)).toAddEquiv
  constructor
  · intro hXn
    exact local_of_addEquiv S eStage.symm
      (local_homology_of_homotopyEquiv S eTot n hXn)
  · intro hPn
    exact local_homology_of_homotopyEquiv S eTot.symm n
      (local_of_addEquiv S eStage hPn)

set_option maxHeartbeats 400000 in
open Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
set_option linter.style.haveILetI false in
/-- The five-term sequence transfers locality of the two relevant total and
Postnikov-stage degrees to the first homology of the connected cover. -/
theorem local_connectedCover_first_homology_of_stage {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (hX : Telescope.HasPointedCWType X x)
    (hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (S : Submonoid ℤ) (k : ℕ)
    (hXhigh : LocalizationCalculus.IsLocal S (IntegralHomology X (k + 3)))
    (hBhigh : LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) (k + 3)))
    (hXlow : LocalizationCalculus.IsLocal S (IntegralHomology X (k + 2)))
    (hBlow : LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) (k + 2))) :
    LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.ConnectedCover.Cov hX hab k) (k + 2)) := by
  let p : TopCat.of (StableAdams.ArithmeticFractureSquare.ConnectedCover.Tot hX hab k) ⟶
      StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1) :=
    TopCat.ofHom (StableAdams.ArithmeticFractureSquare.ConnectedCover.totProj hX hab k)
  letI : Fibration (TopCat.toSSet.map p) :=
    StableAdams.ArithmeticFractureSquare.SerreSingularTransport.isKanFibration_toSSet_map p
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.isSerreFibration_totProj hX hab k)
  letI : SimplyConnectedSpace (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) :=
    simplyConnected_postnikov_stage x hX hab k
  let b₀ := StableAdams.ArithmeticFractureSquare.PostnikovTower.base hX hab (k + 1)
  letI : PathConnectedSpace (p.hom ⁻¹' {b₀}) :=
    StableAdams.ArithmeticFractureSquare.ConnectedCover.pathConnectedSpace_Cov hX hab k
  let eTot : ContinuousMap.HomotopyEquiv X
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.Tot hX hab k) :=
    StableAdams.ArithmeticFractureSquare.MappingPathCW.mappingPathHomotopyEquiv
      (StableAdams.ArithmeticFractureSquare.PostnikovTower.unit hX hab (k + 1))
  have hTotHigh := local_homology_of_homotopyEquiv S eTot (k + 3) hXhigh
  have hTotLow := local_homology_of_homotopyEquiv S eTot (k + 2) hXlow
  have hC (b : ℕ) (hb : b + 1 ≤ k + 1)
      (y : (TopCat.toSSet.obj (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1))) _⦋0⦌) :
      CategoryTheory.Limits.IsZero
        (StableAdams.ArithmeticFractureSquare.SimplicialModel.NH (ULift.{u} ℤ) (b + 1)
          (fibre (TopCat.toSSet.map p) y : SSet.{u})) := by
    exact isZero_postnikov_unit_vertex_fibre_NH x hX hab k b hb y
  have hFromIntegral (Y : TopCat.{u}) (n : ℕ)
      (hY : LocalizationCalculus.IsLocal S (IntegralHomology (Y : Type u) n)) :
      LocalizationCalculus.IsLocal S (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) Y n) := by
    let e := StableAdams.ArithmeticFractureSquare.SerreSS.abutmentEquiv (ULift.{u} ℤ) Y n
    change LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.SerreSS.mathlibH (ULift.{u} ℤ) Y n) at hY
    have hcomm (s : ℤ) (z : StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) Y n) :
        e (s • z) = s • e z := by
      exact (map_zsmul e s z).trans
        (int_smul_eq_zsmul
          (inferInstance : Module ℤ (IntegralHomology (Y : Type u) n)) s (e z)).symm
    intro s hs
    constructor
    · intro a b hab
      apply e.injective
      apply (hY s hs).1
      simpa only [hcomm] using congrArg e hab
    · intro a
      obtain ⟨b, hb⟩ := (hY s hs).2 (e a)
      refine ⟨e.symm b, ?_⟩
      apply e.injective
      simpa only [hcomm, e.apply_symm_apply] using hb
  have hFib := local_fibre_homology_of_five S p b₀ (k + 1) hC
    (hFromIntegral _ _ hTotHigh)
    (hFromIntegral _ _ hBhigh)
    (hFromIntegral _ _ hTotLow)
    (hFromIntegral _ _ hBlow)
  have hFibInt : LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀ : Type u)
        (k + 2)) := by
    let e := StableAdams.ArithmeticFractureSquare.SerreSS.abutmentEquiv (ULift.{u} ℤ)
      (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) (k + 2)
    change LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.SerreSS.mathlibH (ULift.{u} ℤ)
        (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) (k + 2))
    have hcomm (s : ℤ) (z : StableAdams.ArithmeticFractureSquare.SerreSS.mathlibH (ULift.{u} ℤ)
        (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) (k + 2)) :
        e.symm (s • z) = s • e.symm z := by
      exact (congrArg e.symm
        (int_smul_eq_zsmul (inferInstance : Module ℤ
          (StableAdams.ArithmeticFractureSquare.SerreSS.mathlibH (ULift.{u} ℤ)
            (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop p b₀) (k + 2))) s z)).trans
        (map_zsmul e.symm s z)
    intro s hs
    constructor
    · intro a b hab
      apply e.symm.injective
      apply (hFib s hs).1
      simpa only [hcomm] using congrArg e.symm hab
    · intro a
      obtain ⟨b, hb⟩ := (hFib s hs).2 (e.symm a)
      refine ⟨e b, ?_⟩
      apply e.symm.injective
      simpa only [hcomm, e.symm_apply_apply] using hb
  change LocalizationCalculus.IsLocal S
    (IntegralHomology (StableAdams.ArithmeticFractureSquare.ConnectedCover.Cov hX hab k) (k + 2)) at hFibInt
  exact hFibInt

theorem hurewicz_local_iff (S : Submonoid ℤ) (X : Type u)
    [TopologicalSpace X] (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    LocalizationCalculus.IsLocal S (IntegralHomology X (n + 2)) ↔
      LocalizationCalculus.IsLocal S
        (Additive (HomotopyGroup (Fin (n + 2)) X x)) := by
  let e := StableAdams.ArithmeticFractureSquare.AbelianPresentation.hurewiczU (X := X) (x := x) (n := n) hX
  constructor
  · intro hH
    apply local_of_addEquiv S e
    change LocalizationCalculus.IsLocal S (IntegralHomology X (n + 2))
    exact hH
  · intro hπ
    change LocalizationCalculus.IsLocal S
      ↑(HomologicalComplex.homology
        ((TauCeti.singularChains
          StableAdams.ArithmeticFractureSquare.AbelianPresentation.KZ).obj (TopCat.of X)) (n + 2))
    exact local_of_addEquiv S e.symm hπ

set_option maxHeartbeats 400000 in
/-- The forward inductive step: locality of two positive Postnikov-stage degrees
and the corresponding homology of `X` implies locality of `π_{k+2}(X)`. -/
theorem local_high_homotopy_of_stage {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (hX : Telescope.HasPointedCWType X x)
    (hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (S : Submonoid ℤ) (k : ℕ)
    (hXhigh : LocalizationCalculus.IsLocal S (IntegralHomology X (k + 3)))
    (hBhigh : LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) (k + 3)))
    (hXlow : LocalizationCalculus.IsLocal S (IntegralHomology X (k + 2)))
    (hBlow : LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) (k + 2))) :
    LocalizationCalculus.IsLocal S (Additive (HomotopyGroup (Fin (k + 2)) X x)) := by
  have hCovH := local_connectedCover_first_homology_of_stage
    x hX hab S k hXhigh hBhigh hXlow hBlow
  have hlow (j : ℕ) (hj : j < k + 2) :
      Subsingleton (HomotopyGroup (Fin j)
        (StableAdams.ArithmeticFractureSquare.ConnectedCover.Cov hX hab k)
        (StableAdams.ArithmeticFractureSquare.ConnectedCover.covBase hX hab k)) :=
    StableAdams.ArithmeticFractureSquare.ConnectedCover.subsingleton_homotopyGroup_Cov_lt_base
      hX hab k j hj
  have hCovπ := (hurewicz_local_iff S
    (StableAdams.ArithmeticFractureSquare.ConnectedCover.Cov hX hab k)
    (StableAdams.ArithmeticFractureSquare.ConnectedCover.covBase hX hab k) k hlow).mp hCovH
  let f : HomotopyGroup (Fin (k + 2))
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.Cov hX hab k)
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.covBase hX hab k) →*
      HomotopyGroup (Fin (k + 2)) X x :=
    HomotopyGroup.mapHom (N := Fin (k + 2))
      (x := StableAdams.ArithmeticFractureSquare.ConnectedCover.covBase hX hab k) (y := x)
      (StableAdams.ArithmeticFractureSquare.ConnectedCover.coverMap hX hab k) rfl
  have hf : Function.Bijective f :=
    StableAdams.ArithmeticFractureSquare.ConnectedCover.bijective_map_coverMap hX hab k (k + 2) le_rfl
  let e := MulEquiv.ofBijective f hf
  exact local_of_addEquiv S (MulEquiv.toAdditive e).symm hCovπ

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.STorsionEM in
/-- The unnormalized averaging operator is a chain homotopy from multiplication
by the finite group's order to zero on positive homogeneous bar chains. -/
theorem finite_bar_order_chain_homotopy_gen {R : Type u} [CommRing R]
    {H : Type u} [AddCommGroup H] [Fintype H] {q : ℕ}
    (x : Fin (q + 2) → H) (r : R) :
    (HC R H).d (q + 2) (q + 1) (contr R H 1 (q + 1) (gen R x r)) +
      contr R H 1 q ((HC R H).d (q + 1) q (gen R x r)) =
        (Fintype.card H) • gen R x r := by
  rw [d_contr_gen]
  have h3 : contr R H 1 q ((HC R H).d (q + 1) q (gen R x r)) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        (1 : R) • ∑ g : H, gen R (Fin.cons g (x ∘ j.succAbove) : Fin (q + 2) → H) r := by
    rw [HC_d_gen, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    exact congrArg _ (contr_gen (1 : R) (x ∘ j.succAbove) r)
  rw [h3, smul_add, add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
  have h4 : ∀ j : Fin (q + 2),
      (1 : R) • ((-1 : ℤ) ^ ((j : ℕ) + 1) •
        ∑ g : H, gen R (Fin.cons g (x ∘ j.succAbove) : Fin (q + 2) → H) r) +
      (-1 : ℤ) ^ (j : ℕ) • ((1 : R) •
        ∑ g : H, gen R (Fin.cons g (x ∘ j.succAbove) : Fin (q + 2) → H) r) = 0 := by
    intro j
    rw [pow_succ, mul_neg_one, neg_smul, smul_neg, smul_comm, neg_add_cancel]
  rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_const_zero, add_zero, one_smul]

open StableAdams.ArithmeticFractureSquare.HomogeneousBar StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.STorsionEM in
/-- The order homotopy identity holds on every positive homogeneous bar chain. -/
theorem finite_bar_order_chain_homotopy_apply {R : Type u} [CommRing R]
    {H : Type u} [AddCommGroup H] [Fintype H] (q : ℕ)
    (y : (HC R H).X (q + 1)) :
    (HC R H).d (q + 2) (q + 1) (contr R H 1 (q + 1) y) +
      contr R H 1 q ((HC R H).d (q + 1) q y) =
        (Fintype.card H) • y := by
  have h : ((HC R H).d (q + 2) (q + 1)).hom ∘ₗ contr R H 1 (q + 1) +
      contr R H 1 q ∘ₗ ((HC R H).d (q + 1) q).hom =
        (Fintype.card H : R) •
          (LinearMap.id : (HC R H).X (q + 1) →ₗ[R] (HC R H).X (q + 1)) := by
    refine Finsupp.lhom_ext fun z r => ?_
    obtain ⟨x, rfl⟩ := quot_surjective _ z
    change (HC R H).d (q + 2) (q + 1) (contr R H 1 (q + 1) (gen R x r)) +
      contr R H 1 q ((HC R H).d (q + 1) q (gen R x r)) =
        (Fintype.card H : R) • gen R x r
    simpa only [Nat.cast_smul_eq_nsmul] using
      finite_bar_order_chain_homotopy_gen x r
  have hh := congrArg (fun φ => φ y) h
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Nat.cast_smul_eq_nsmul] using hh

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.STorsionEM in
/-- The order of a finite abelian group annihilates its positive homogeneous-bar
homology, over any commutative coefficient ring. -/
theorem finite_bar_order_annihilates_Hc {R : Type u} [CommRing R]
    {H : Type u} [AddCommGroup H] [Fintype H] (q : ℕ)
    (y : StableAdams.ArithmeticFractureSquare.FilteredSpectral.Hc (HC R H) (q + 1)) :
    (Fintype.card H) • y = 0 := by
  let C := HC R H
  let Z := LinearMap.ker (StableAdams.ArithmeticFractureSquare.FilteredSpectral.dO C (q + 1))
  let D := LinearMap.range (StableAdams.ArithmeticFractureSquare.FilteredSpectral.dI C (q + 1))
  change (Fintype.card H) • (y : Z ⧸ D.comap Z.subtype) = 0
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (D.comap Z.subtype) y
  have hz : (C.d (q + 1) q).hom (z : C.X (q + 1)) = 0 := by
    exact LinearMap.mem_ker.mp z.2
  have h := finite_bar_order_chain_homotopy_apply q (z : C.X (q + 1))
  change (StableAdams.ArithmeticFractureSquare.FilteredSpectral.dI C (q + 1))
      (contr R H 1 (q + 1) (z : C.X (q + 1))) +
    contr R H 1 q ((C.d (q + 1) q).hom (z : C.X (q + 1))) =
      (Fintype.card H) • (z : C.X (q + 1)) at h
  rw [hz, map_zero, add_zero] at h
  rw [← map_nsmul]
  apply (Submodule.Quotient.mk_eq_zero (D.comap Z.subtype)).2
  change ((Fintype.card H) • (z : C.X (q + 1))) ∈ D
  exact ⟨contr R H 1 (q + 1) (z : C.X (q + 1)), h⟩

set_option linter.style.haveILetI false in
/-- For a finite `S`-local abelian group, each `s ∈ S` is coprime to its order. -/
theorem finite_local_card_coprime (S : Submonoid ℤ)
    (H : Type u) [AddCommGroup H] [Fintype H]
    (hH : LocalizationCalculus.IsLocal S H) (s : ℤ) (hs : s ∈ S) :
    IsCoprime s (Fintype.card H : ℤ) := by
  have hcNat : s.natAbs.Coprime (Fintype.card H) := by
    apply Nat.coprime_of_dvd
    intro p hp hps hpc
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨x, hord⟩ := exists_prime_addOrderOf_dvd_card p hpc
    have hxne : x ≠ 0 := (addOrderOf_eq_prime_iff.mp hord).2
    have hpd : (p : ℤ) ∣ s := Int.ofNat_dvd_left.mpr hps
    have hszero : s • x = 0 :=
      addOrderOf_dvd_iff_zsmul_eq_zero.mp (hord.symm ▸ hpd)
    have hxzero : x = 0 := by
      apply (hH s hs).1
      simp only [hszero, smul_zero]
    exact hxne hxzero
  apply (Int.isCoprime_iff_nat_coprime).2
  simpa only [Int.natAbs_natCast] using hcNat

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- An additive equivalence of groups induces an isomorphism of their actual
homogeneous-bar chain complexes over any commutative coefficient ring. -/
theorem isIso_HCMap_of_addEquiv {R : Type u} [CommRing R]
    {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : IsIso (HCMap R e.toAddMonoidHom) := by
  refine ⟨HCMap R e.symm.toAddMonoidHom, ?_, ?_⟩
  · rw [← HCMap_comp]
    convert HCMap_id (R := R) (A := A) using 1
    ext a
    simp
  · rw [← HCMap_comp]
    convert HCMap_id (R := R) (A := B) using 1
    ext b
    simp

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- Multiplication by `s` on an `S`-local abelian group acts by an
isomorphism on the actual bar chain complex, hence on every bar homology. -/
theorem isIso_HCMap_zsmul_of_local {R : Type u} [CommRing R]
    (S : Submonoid ℤ) (A : Type u) [AddCommGroup A]
    (hA : LocalizationCalculus.IsLocal S A) (s : ℤ) (hs : s ∈ S) :
    IsIso (HCMap R (zsmulAddGroupHom s : A →+ A)) := by
  let e : A ≃+ A := AddEquiv.ofBijective (zsmulAddGroupHom s) (hA s hs)
  change IsIso (HCMap R e.toAddMonoidHom)
  exact isIso_HCMap_of_addEquiv e

/-- A finitely supported coefficient function on the infinite cyclic group
cannot be invariant under translation by one. This is the injectivity input
for the two-term free resolution of the infinite cyclic group. -/
theorem finsupp_int_eq_zero_of_periodic_one
    {R : Type u} [Zero R] (f : ℤ →₀ R)
    (h : ∀ n : ℤ, f (n + 1) = f n) : f = 0 := by
  have hp : Function.Periodic (fun n : ℤ => f n) 1 := h
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset f.support
  have hkzero : f k = 0 := Finsupp.notMem_support_iff.mp hk
  have hzero : f 0 = 0 := by
    have hc : f k = f 0 := by simpa using hp.zsmul_eq k
    exact hc.symm.trans hkzero
  ext n
  have hc := hp.zsmul_eq n
  simpa [hzero] using hc

/-- A finitely supported function fixed by the unit shift is zero. -/
theorem finsupp_int_eq_zero_of_shift_fixed
    {R : Type u} [AddCommGroup R] (f : ℤ →₀ R)
    (hf : Finsupp.mapDomain (fun n : ℤ => n + 1) f = f) : f = 0 := by
  apply finsupp_int_eq_zero_of_periodic_one f
  intro n
  have hshift : (Finsupp.mapDomain (fun z : ℤ => z + 1) f) (n + 1) = f n :=
    Finsupp.mapDomain_apply_of_injective (add_left_injective (1 : ℤ)) f n
  calc
    f (n + 1) = (Finsupp.mapDomain (fun z : ℤ => z + 1) f) (n + 1) :=
      congrArg (fun g : ℤ →₀ R => g (n + 1)) hf.symm
    _ = f n := hshift

/-- The difference operator `shift - id` on finitely supported functions of
the infinite cyclic group is injective over an arbitrary coefficient group. -/
theorem finsupp_int_shift_sub_id_injective
    {R : Type u} [AddCommGroup R] :
    Function.Injective (fun f : ℤ →₀ R =>
      Finsupp.mapDomain (fun n : ℤ => n + 1) f - f) := by
  intro f g h
  have hfixed : Finsupp.mapDomain (fun n : ℤ => n + 1) (f - g) = f - g := by
    rw [Finsupp.mapDomain_sub]
    apply sub_eq_zero.mp
    calc
      (Finsupp.mapDomain (fun n : ℤ => n + 1) f -
          Finsupp.mapDomain (fun n : ℤ => n + 1) g) - (f - g) =
        (Finsupp.mapDomain (fun n : ℤ => n + 1) f - f) -
          (Finsupp.mapDomain (fun n : ℤ => n + 1) g - g) := by abel
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp (finsupp_int_eq_zero_of_shift_fixed (f - g) hfixed)

private def intShiftDiff (R : Type u) [AddCommGroup R] :
    (ℤ →₀ R) →+ (ℤ →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (fun n : ℤ => n + 1) - AddMonoidHom.id _

private def intAug (R : Type u) [AddCommGroup R] : (ℤ →₀ R) →+ R :=
  Finsupp.liftAddHom (fun _ : ℤ => AddMonoidHom.id R)

private theorem intShiftDiff_single {R : Type u} [AddCommGroup R]
    (n : ℤ) (a : R) :
    intShiftDiff R (Finsupp.single n a) =
      Finsupp.single (n + 1) a - Finsupp.single n a := by
  simp [intShiftDiff, Finsupp.mapDomain_single]

private theorem intAug_single {R : Type u} [AddCommGroup R]
    (n : ℤ) (a : R) :
    intAug R (Finsupp.single n a) = a := by
  simp [intAug]

private theorem intShiftDiff_single_bridge {R : Type u} [AddCommGroup R]
    (n : ℤ) (a : R) :
    ∃ g : ℤ →₀ R,
      intShiftDiff R g = Finsupp.single n a - Finsupp.single 0 a := by
  induction n using Int.induction_on with
  | zero =>
      refine ⟨0, ?_⟩
      simp
  | succ i ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨g + Finsupp.single (i : ℤ) a, ?_⟩
      rw [map_add, hg, intShiftDiff_single]
      abel
  | pred i ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨g - Finsupp.single (-(i : ℤ) - 1) a, ?_⟩
      rw [map_sub, hg, intShiftDiff_single]
      simp only [sub_add_cancel]
      abel

/-- Exactness of the augmentation sequence of the infinite cyclic shift,
expressed directly on finitely supported coefficient functions. -/
theorem finsupp_int_shift_augmentation_exact {R : Type u} [AddCommGroup R]
    (f : ℤ →₀ R) :
    ∃ g : ℤ →₀ R,
      intShiftDiff R g = f - Finsupp.single 0 (intAug R f) := by
  induction f using Finsupp.induction_linear with
  | zero =>
      refine ⟨0, ?_⟩
      simp [intAug]
  | add f h hf hh =>
      obtain ⟨g, hg⟩ := hf
      obtain ⟨k, hk⟩ := hh
      refine ⟨g + k, ?_⟩
      simp only [map_add, Finsupp.single_add, hg, hk]
      abel
  | single n a =>
      simpa only [intAug_single] using intShiftDiff_single_bridge n a

theorem finsupp_int_augmentation_shift_zero {R : Type u} [AddCommGroup R]
    (f : ℤ →₀ R) : intAug R (intShiftDiff R f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      simp only [map_add, hf, hg, zero_add]
  | single n a =>
      rw [intShiftDiff_single, map_sub, intAug_single, intAug_single, sub_self]

/-- The kernel of augmentation is exactly the image of the shift difference. -/
theorem finsupp_int_aug_eq_zero_iff_shift_range {R : Type u} [AddCommGroup R]
    (f : ℤ →₀ R) :
    intAug R f = 0 ↔ ∃ g : ℤ →₀ R, intShiftDiff R g = f := by
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := finsupp_int_shift_augmentation_exact f
    refine ⟨g, ?_⟩
    simpa [hf] using hg
  · rintro ⟨g, rfl⟩
    exact finsupp_int_augmentation_shift_zero g

theorem finsupp_int_augmentation_surjective {R : Type u} [AddCommGroup R] :
    Function.Surjective (intAug R) := by
  intro a
  exact ⟨Finsupp.single 0 a, intAug_single 0 a⟩

private def intShiftDiffLinear (R : Type u) [CommRing R] :
    (ℤ →₀ R) →ₗ[R] (ℤ →₀ R) :=
  Finsupp.lmapDomain R R (fun n : ℤ => n + 1) - LinearMap.id

private def intAugLinear (R : Type u) [CommRing R] :
    (ℤ →₀ R) →ₗ[R] R :=
  Finsupp.lsum R (fun _ : ℤ => LinearMap.id)

private theorem intShiftDiffLinear_apply {R : Type u} [CommRing R]
    (f : ℤ →₀ R) : intShiftDiffLinear R f = intShiftDiff R f := by
  simp [intShiftDiffLinear, intShiftDiff, Finsupp.lmapDomain_apply]

private theorem intAugLinear_apply {R : Type u} [CommRing R]
    (f : ℤ →₀ R) : intAugLinear R f = intAug R f := by
  simp [intAugLinear, intAug, Finsupp.lsum_apply, Finsupp.liftAddHom_apply]

/-- The two-term free-module sequence for the infinite cyclic shift is exact
as an `R`-linear sequence for every commutative ring `R`. -/
theorem finsupp_int_linear_shift_sequence_exact
    (R : Type u) [CommRing R] :
    Function.Injective (intShiftDiffLinear R) ∧
      (∀ f : ℤ →₀ R,
        intAugLinear R f = 0 ↔ ∃ g : ℤ →₀ R, intShiftDiffLinear R g = f) ∧
      Function.Surjective (intAugLinear R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g h
    apply finsupp_int_shift_sub_id_injective
    simpa [intShiftDiffLinear_apply, intShiftDiff] using h
  · intro f
    simpa only [intShiftDiffLinear_apply, intAugLinear_apply] using
      (finsupp_int_aug_eq_zero_iff_shift_range f)
  · intro a
    obtain ⟨f, hf⟩ := finsupp_int_augmentation_surjective (R := R) a
    exact ⟨f, by simpa only [intAugLinear_apply] using hf⟩

private def intCyclicDiffRep (R : Type u) [CommRing R] :
    Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)) ⟶
      Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)) :=
  (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))).applyAsHom
    (Multiplicative.ofAdd (ULift.up (1 : ℤ))) - 𝟙 _

private def intCyclicAugRep (R : Type u) [CommRing R] :
    Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)) ⟶
      Rep.trivial R (Multiplicative (ULift.{u} ℤ)) R :=
  (Rep.trivial R (Multiplicative (ULift.{u} ℤ)) R).leftRegularHom (1 : R)

private theorem intCyclicDiffRep_comp_aug (R : Type u) [CommRing R] :
    intCyclicDiffRep R ≫ intCyclicAugRep R = 0 := by
  let g : Multiplicative (ULift.{u} ℤ) := Multiplicative.ofAdd 1
  have htriv : (Rep.trivial R (Multiplicative (ULift.{u} ℤ)) R).applyAsHom g = 𝟙 _ := by
    ext
    change ((Rep.trivial R (Multiplicative (ULift.{u} ℤ)) R).ρ g) (1 : R) = 1
    exact Rep.trivial_ρ_apply g 1
  change ((Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))).applyAsHom g - 𝟙 _) ≫
    intCyclicAugRep R = 0
  rw [Preadditive.sub_comp,
    Rep.applyAsHom_comm (intCyclicAugRep R) g, htriv]
  simp

private def intCyclicUnderlyingEquiv (R : Type u) [CommRing R] :
    (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))) ≃ₗ[R] (ℤ →₀ R) :=
  (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.domLCongr ((Multiplicative.toAdd : Multiplicative (ULift.{u} ℤ) ≃ ULift.{u} ℤ).trans Equiv.ulift))

private theorem intCyclicUnderlyingEquiv_single {R : Type u} [CommRing R]
    (n : ℤ) (a : R) :
    intCyclicUnderlyingEquiv R
      (MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up n)) a) =
      Finsupp.single n a := by
  simp [intCyclicUnderlyingEquiv, MonoidAlgebra.coeffLinearEquiv_apply]

private theorem intCyclicIndex_ofAdd_down
    (g : Multiplicative (ULift.{u} ℤ)) :
    Multiplicative.ofAdd (ULift.up (Multiplicative.toAdd g).down) = g := by
  cases g
  rfl

private theorem intCyclicDiffRep_single {R : Type u} [CommRing R]
    (n : ℤ) (a : R) :
    intCyclicUnderlyingEquiv R
      ((intCyclicDiffRep R).hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up n)) a)) =
      intShiftDiffLinear R (Finsupp.single n a) := by
  have haction :
      ((Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))).ρ (Multiplicative.ofAdd (ULift.up (1 : ℤ))))
          (MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up n)) a) =
        MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up (n + 1))) a := by
    change (Representation.ofMulAction R (Multiplicative (ULift.{u} ℤ)) (Multiplicative (ULift.{u} ℤ)))
      (Multiplicative.ofAdd (ULift.up (1 : ℤ)))
      (MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up n)) a) = _
    rw [Representation.ofMulAction_single]
    congr 1
    rw [smul_eq_mul]
    change (ULift.up ((1 : ℤ) + n) : ULift.{u} ℤ) =
      ULift.up (n + 1)
    congr 1
    omega
  have hdiff :
      (intCyclicDiffRep R).hom
          (MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up n)) a) =
        MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up (n + 1))) a -
          MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up n)) a := by
    change ((Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))).ρ
      (Multiplicative.ofAdd (ULift.up (1 : ℤ))))
      (MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up n)) a) - _ = _
    rw [haction]
    simp
  rw [hdiff, map_sub, intCyclicUnderlyingEquiv_single,
    intCyclicUnderlyingEquiv_single, intShiftDiffLinear_apply, intShiftDiff_single]

private theorem intCyclicAugRep_single {R : Type u} [CommRing R]
    (n : ℤ) (a : R) :
    (intCyclicAugRep R).hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (ULift.up n)) a) = a := by
  simp [intCyclicAugRep]

private theorem intCyclicDiffRep_intertwine (R : Type u) [CommRing R] :
    (intCyclicUnderlyingEquiv R).toLinearMap.comp
        (intCyclicDiffRep R).hom.toLinearMap =
      (intShiftDiffLinear R).comp (intCyclicUnderlyingEquiv R).toLinearMap := by
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro a
  simpa [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
    intCyclicUnderlyingEquiv, intCyclicIndex_ofAdd_down] using
    (intCyclicDiffRep_single ((Multiplicative.toAdd g).down) a)

private theorem intCyclicAugRep_intertwine (R : Type u) [CommRing R] :
    (intCyclicAugRep R).hom.toLinearMap =
      (intAugLinear R).comp (intCyclicUnderlyingEquiv R).toLinearMap := by
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro a
  simpa [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
    intCyclicUnderlyingEquiv, intAugLinear_apply, intAug_single,
    intCyclicIndex_ofAdd_down] using
    (intCyclicAugRep_single ((Multiplicative.toAdd g).down) a)

/-- Exactness of the infinite-cyclic two-term sequence as a sequence of
representations, checked on the underlying modules via the explicit basis. -/
theorem intCyclic_rep_shift_sequence_exact (R : Type u) [CommRing R] :
    Function.Injective (intCyclicDiffRep R).hom ∧
      (∀ x : Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)),
        (intCyclicAugRep R).hom x = 0 ↔
          ∃ y, (intCyclicDiffRep R).hom y = x) ∧
      Function.Surjective (intCyclicAugRep R).hom := by
  let e := intCyclicUnderlyingEquiv R
  have hd (x : Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))) :
      e ((intCyclicDiffRep R).hom x) = intShiftDiffLinear R (e x) := by
    simpa [e, LinearMap.comp_apply] using
      LinearMap.congr_fun (intCyclicDiffRep_intertwine R) x
  have ha (x : Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))) :
      (intCyclicAugRep R).hom x = intAugLinear R (e x) := by
    simpa [e, LinearMap.comp_apply] using
      LinearMap.congr_fun (intCyclicAugRep_intertwine R) x
  obtain ⟨hinj, hexact, hsurj⟩ := finsupp_int_linear_shift_sequence_exact R
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    apply e.injective
    apply hinj
    calc
      intShiftDiffLinear R (e x) = e ((intCyclicDiffRep R).hom x) := (hd x).symm
      _ = e ((intCyclicDiffRep R).hom y) := congrArg e h
      _ = intShiftDiffLinear R (e y) := hd y
  · intro x
    constructor
    · intro hx
      obtain ⟨g, hg⟩ := (hexact (e x)).1 (by simpa [ha x] using hx)
      refine ⟨e.symm g, ?_⟩
      apply e.injective
      simpa [hd] using hg
    · rintro ⟨y, rfl⟩
      rw [ha, hd]
      exact (hexact _).2 ⟨e y, rfl⟩
  · intro a
    obtain ⟨g, hg⟩ := hsurj a
    exact ⟨e.symm g, by simpa [ha] using hg⟩

private def intCyclicShortComplex (R : Type u) [CommRing R] :
    ShortComplex (Rep R (Multiplicative (ULift.{u} ℤ))) :=
  ShortComplex.mk (intCyclicDiffRep R) (intCyclicAugRep R)
    (intCyclicDiffRep_comp_aug R)

theorem intCyclic_shortComplex_exact (R : Type u) [CommRing R] :
    (intCyclicShortComplex R).Exact := by
  apply (forget₂ _ (ModuleCat R)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ((intCyclic_rep_shift_sequence_exact R).2.1 x).1 hx

theorem intCyclic_shortComplex_shortExact (R : Type u) [CommRing R] :
    (intCyclicShortComplex R).ShortExact := by
  have h := intCyclic_rep_shift_sequence_exact R
  exact ShortComplex.ShortExact.mk'
    (intCyclic_shortComplex_exact R)
    ((Rep.mono_iff_injective (intCyclicDiffRep R)).2 h.1)
    ((Rep.epi_iff_surjective (intCyclicAugRep R)).2 h.2.2)

/-- A trivial group gives a bar model with trivial positive integral homology. -/
theorem local_K1_homology_of_subsingleton (S : Submonoid ℤ)
    (A : Type u) [AddCommGroup A] [Subsingleton A] (n : ℕ) :
    LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A) (n + 1)) := by
  let R := ULift.{u} ℤ
  have hzero : CategoryTheory.Limits.IsZero
      (groupHomology (StableAdams.ArithmeticFractureSquare.HomogeneousBarChains.trivRep R A) (n + 1)) :=
    isZero_groupHomology_succ_of_subsingleton _ n
  have hzeroH : CategoryTheory.Limits.IsZero
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A) (n + 1)) :=
    hzero.of_iso
      (StableAdams.ArithmeticFractureSquare.HomogeneousBarChains.groupHomologyIsoSingK R A (n + 1)).symm
  have hs : Subsingleton (IntegralHomology (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A) (n + 1)) :=
    ModuleCat.subsingleton_of_isZero hzeroH
  intro s hsS
  exact Function.bijective_of_subsingleton' _

set_option linter.style.haveILetI false in
/-- The first Postnikov stage of a simply connected space has local positive homology. -/
theorem local_postnikov_one {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) (hX : Telescope.HasPointedCWType X x)
    (hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (S : Submonoid ℤ) (n : ℕ) :
    LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab 1) (n + 1)) := by
  letI : Subsingleton (HomotopyGroup (Fin 1) X x) :=
    low_homotopy_trivial x 1 (by omega)
  letI : Subsingleton (StableAdams.ArithmeticFractureSquare.PostnikovTower.PiOneAb X x hab) := by
    exact ‹Subsingleton (HomotopyGroup (Fin 1) X x)›
  change LocalizationCalculus.IsLocal S
    (IntegralHomology (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K
      (StableAdams.ArithmeticFractureSquare.PostnikovTower.PiOneAb X x hab)) (n + 1))
  exact local_K1_homology_of_subsingleton S
    (StableAdams.ArithmeticFractureSquare.PostnikovTower.PiOneAb X x hab) n

set_option linter.style.haveILetI false in
/-- A higher Eilenberg–Mac Lane model of the trivial group has trivial positive homology. -/
theorem local_KA_homology_of_subsingleton (S : Submonoid ℤ)
    (A : Type u) [AddCommGroup A] [Subsingleton A] (m n : ℕ) :
    LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) (n + 1)) := by
  letI : TauCeti.CWType
      (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) := inferInstance
  letI : PathConnectedSpace (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) :=
    StableAdams.ArithmeticFractureSquare.HigherEM.pathConnectedSpace_KA A m
  have hπ : ∀ k : ℕ, Subsingleton
      (HomotopyGroup (Fin (k + 1))
        (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) (StableAdams.ArithmeticFractureSquare.HigherEM.kPt A m)) := by
    intro k
    by_cases hlt : k + 1 < m + 2
    · exact StableAdams.ArithmeticFractureSquare.HigherEM.subsingleton_homotopyGroup_KA_lt A m hlt
    by_cases hgt : m + 2 < k + 1
    · exact StableAdams.ArithmeticFractureSquare.HigherEM.subsingleton_homotopyGroup_KA_gt A m hgt
    have heq : k + 1 = m + 2 := by omega
    have h := (StableAdams.ArithmeticFractureSquare.HigherEM.kTheta A m).toEquiv.subsingleton_congr.mpr
      (inferInstance : Subsingleton A)
    rw [heq]
    change Subsingleton (Additive (HomotopyGroup (Fin (m + 2))
      (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) (StableAdams.ArithmeticFractureSquare.HigherEM.kPt A m)))
    exact h
  letI : ContractibleSpace (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) :=
    TauCeti.contractibleSpace_of_subsingleton_homotopyGroup
      (StableAdams.ArithmeticFractureSquare.HigherEM.kPt A m) hπ
  have hzeroH : CategoryTheory.Limits.IsZero
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) (n + 1)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
      (TopCat.of (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m)) (by omega)
  have hs : Subsingleton (IntegralHomology (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) (n + 1)) :=
    ModuleCat.subsingleton_of_isZero hzeroH
  intro s hsS
  exact Function.bijective_of_subsingleton' _

theorem homotopy_local_of_isSLocalHigh (S : Submonoid ℤ) (X : Type u)
    [TopologicalSpace X] (x : X) (hπ : SphereDegree.IsSLocalHigh S x) (k : ℕ) :
    LocalizationCalculus.IsLocal S (Additive (HomotopyGroup (Fin (k + 2)) X x)) := by
  intro s hs
  exact (Additive.ofMul.bijective.comp (hπ s hs k)).comp Additive.toMul.bijective

/-- The Bockstein consequence of the actual long exact homology sequence:
surjectivity in degree `n+1` and injectivity in degree `n` kill positive
homology of the quotient complex. -/
theorem isZero_third_homology_of_epi_mono
    {R : Type u} [CommRing R]
    (T : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ))
    (hT : T.ShortExact) (n : ℕ)
    (hepi : Epi (HomologicalComplex.homologyMap T.f (n + 1)))
    (hmono : Mono (HomologicalComplex.homologyMap T.f n)) :
    CategoryTheory.Limits.IsZero (T.X₃.homology (n + 1)) := by
  have hrel : (ComplexShape.down ℕ).Rel (n + 1) n :=
    ComplexShape.down_mk (n + 1) n (by omega)
  have hg : HomologicalComplex.homologyMap T.g (n + 1) = 0 :=
    (ShortComplex.Exact.epi_f_iff (hT.homology_exact₂ (n + 1))).mp hepi
  have hδ : hT.δ (n + 1) n hrel = 0 :=
    (ShortComplex.Exact.mono_g_iff (hT.homology_exact₁ (n + 1) n hrel)).mp hmono
  exact (ShortComplex.Exact.isZero_X₂_iff
    (hT.homology_exact₃ (n + 1) n hrel)).mpr ⟨hg, hδ⟩

/-- The cokernel of multiplication by an integer on an integral chain complex
forms the quotient term of a short complex. -/
def smulCokernelShortComplex {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (s : ℤ) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (s • 𝟙 K) (cokernel.π (s • 𝟙 K)) (cokernel.condition _)

/-- Degreewise injectivity of multiplication by `s` makes the cokernel sequence
short exact in the category of integral chain complexes. -/
theorem smulCokernelShortComplex_shortExact
    {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (s : ℤ)
    (hreg : ∀ j, Function.Injective (fun z : K.X j => s • z)) :
    (smulCokernelShortComplex K s).ShortExact := by
  let f : K ⟶ K := s • 𝟙 K
  have hfcomp (j : ℕ) : Mono (f.f j) := by
    apply (ModuleCat.mono_iff_injective _).2
    change Function.Injective (fun z : K.X j => s • z)
    exact hreg j
  have hf : Mono f := HomologicalComplex.mono_of_mono_f f hfcomp
  have hg : Epi (cokernel.π f) := inferInstance
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) hf hg

/-- Multiplication on an integral chain complex induces ordinary integer
multiplication on each of its homology modules. -/
theorem homologyMap_smul_id {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (s : ℤ) (j : ℕ) :
    HomologicalComplex.homologyMap (s • 𝟙 K) j = s • (𝟙 (K.homology j)) := by
  change ((HomologicalComplex.homologyFunctor _ _ j).map (s • 𝟙 K)) = _
  rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
  rfl

/-- Bockstein in the forward direction for an integer chain complex: if
multiplication by `s` is invertible on positive homology and injective on
degree-zero homology, its cokernel complex is acyclic in positive degree. -/
theorem isZero_smulCokernel_positive
    {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (s : ℤ)
    (hreg : ∀ j, Function.Injective (fun z : K.X j => s • z))
    (hpos : ∀ j, 0 < j → Function.Bijective
      (fun z : K.homology j => s • z))
    (hzero : Function.Injective (fun z : K.homology 0 => s • z))
    (n : ℕ) :
    CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex K s).X₃.homology (n + 1)) := by
  let T := smulCokernelShortComplex K s
  have hT : T.ShortExact := smulCokernelShortComplex_shortExact K s hreg
  have hepi : Epi (HomologicalComplex.homologyMap T.f (n + 1)) := by
    change Epi (HomologicalComplex.homologyMap (s • 𝟙 K) (n + 1))
    rw [homologyMap_smul_id]
    apply (ModuleCat.epi_iff_surjective _).2
    change Function.Surjective (fun z : K.homology (n + 1) => s • z)
    exact (hpos (n + 1) (by omega)).2
  have hmono : Mono (HomologicalComplex.homologyMap T.f n) := by
    change Mono (HomologicalComplex.homologyMap (s • 𝟙 K) n)
    rw [homologyMap_smul_id]
    apply (ModuleCat.mono_iff_injective _).2
    change Function.Injective (fun z : K.homology n => s • z)
    cases n with
    | zero => exact hzero
    | succ k => exact (hpos (k + 1) (by omega)).1
  exact isZero_third_homology_of_epi_mono T hT n hepi hmono

/-- Bockstein in the reverse direction: positive acyclicity of the actual
cokernel complex makes multiplication by `s` invertible on positive integral
homology. No degree-zero bijectivity is asserted. -/
theorem bijective_smul_homology_of_cokernel_acyclic
    {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (s : ℤ)
    (hreg : ∀ j, Function.Injective (fun z : K.X j => s • z))
    (hQ : ∀ j, 0 < j → CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex K s).X₃.homology j))
    (n : ℕ) (hn : 0 < n) :
    Function.Bijective (fun z : K.homology n => s • z) := by
  let T := smulCokernelShortComplex K s
  have hT : T.ShortExact := smulCokernelShortComplex_shortExact K s hreg
  have hzero_g : HomologicalComplex.homologyMap T.g n = 0 :=
    (hQ n hn).eq_zero_of_tgt _
  have hepi : Epi (HomologicalComplex.homologyMap T.f n) :=
    (ShortComplex.Exact.epi_f_iff (hT.homology_exact₂ n)).2 hzero_g
  have hrel : (ComplexShape.down ℕ).Rel (n + 1) n :=
    ComplexShape.down_mk (n + 1) n (by omega)
  have hzero_δ : hT.δ (n + 1) n hrel = 0 :=
    (hQ (n + 1) (by omega)).eq_zero_of_src _
  have hmono : Mono (HomologicalComplex.homologyMap T.f n) :=
    (ShortComplex.Exact.mono_g_iff (hT.homology_exact₁ (n + 1) n hrel)).2 hzero_δ
  constructor
  · have hi := (ModuleCat.mono_iff_injective _).1 hmono
    change Function.Injective ⇑(ConcreteCategory.hom
      (HomologicalComplex.homologyMap (s • 𝟙 K) n)) at hi
    rw [homologyMap_smul_id] at hi
    change Function.Injective (fun z : K.homology n => s • z) at hi
    exact hi
  · have he := (ModuleCat.epi_iff_surjective _).1 hepi
    change Function.Surjective ⇑(ConcreteCategory.hom
      (HomologicalComplex.homologyMap (s • 𝟙 K) n)) at he
    rw [homologyMap_smul_id] at he
    change Function.Surjective (fun z : K.homology n => s • z) at he
    exact he

/-- Integer multiplication stays injective on a direct sum if it is
injective on each summand. -/
theorem zsmul_injective_directSum (s : ℤ) {ι : Type*} (A : ι → Type*)
    [∀ i, AddCommGroup (A i)]
    (hA : ∀ i, Function.Injective (fun a : A i => s • a)) :
    Function.Injective (fun x : DirectSum ι A => s • x) := by
  let f : (i : ι) → A i →+ A i := fun _ => zsmulAddGroupHom s
  have hf (x : DirectSum ι A) : DirectSum.map f x = s • x := by
    apply DirectSum.ext
    intro i
    change (zsmulAddGroupHom s) (x i) = s • x i
    exact zsmulAddGroupHom_apply s (x i)
  intro x y hxy
  apply (DirectSum.map_injective f).2 (fun i => hA i)
  rw [hf, hf]
  exact hxy

/-- Integer multiplication stays injective on a coproduct of modules. -/
theorem zsmul_injective_coproduct (s : ℤ) {R : Type u} [CommRing R]
    {ι : Type u} (Z : ι → ModuleCat.{u} R)
    (hZ : ∀ i, Function.Injective (fun z : Z i => s • z)) :
    Function.Injective (fun z : (∐ Z : ModuleCat.{u} R) => s • z) := by
  classical
  let e := (ModuleCat.coprodIsoDirectSum Z).toLinearEquiv.toAddEquiv
  intro x y hxy
  apply e.injective
  apply zsmul_injective_directSum s (fun i => (Z i : Type _)) hZ
  simpa only [← map_zsmul] using congrArg e hxy

/-- A nonzero integer acts injectively on the universe-lifted integral
coefficient module. -/
theorem zsmul_injective_ulift_int (s : ℤ) (hs : s ≠ 0) :
    Function.Injective (fun z : ULift.{u} ℤ => s • z) := by
  let e := ULift.moduleEquiv (R := ℤ) (M := ℤ)
  intro a b hab
  apply e.injective
  have h : s • e a = s • e b := by
    simpa only [map_zsmul] using congrArg e hab
  simpa only [Int.zsmul_eq_mul] using (mul_left_cancel₀ hs (by
    simpa only [Int.zsmul_eq_mul] using h))

/-- A nonzero integer acts injectively on every normalized integral singular
chain group of the actual Serre-chain model. -/
theorem singChains_zsmul_injective (X : TopCat.{u}) (s : ℤ) (hs : s ≠ 0)
    (j : ℕ) : Function.Injective
      (fun z : (StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X).X j => s • z) := by
  change Function.Injective (fun z :
    (∐ (fun _ : (TopCat.toSSet.obj X).nonDegenerate j =>
      ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) : ModuleCat.{u} (ULift.{u} ℤ)) => s • z)
  exact zsmul_injective_coproduct s _ (fun _ => zsmul_injective_ulift_int s hs)

/-- Locality of the contract's positive integral homology transports to the
positive homology of the actual normalized singular chain complex. -/
theorem local_singChains_homology_of_integral (S : Submonoid ℤ) (X : TopCat.{u})
    (hH : ∀ n : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (X : Type u) (n + 1))) (n : ℕ) :
    LocalizationCalculus.IsLocal S
      ((StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X).homology (n + 1)) := by
  exact local_of_addEquiv S
    (StableAdams.ArithmeticFractureSquare.SerreSS.abutmentIso (ULift.{u} ℤ) X (n + 1)).toLinearEquiv.toAddEquiv
    (hH n)

set_option linter.style.haveILetI false in
/-- For a connected space, multiplication by a nonzero integer is injective
on normalized integral singular homology in degree zero. -/
theorem singChains_H0_zsmul_injective (X : TopCat.{u}) [PathConnectedSpace X]
    (s : ℤ) (hs : s ≠ 0) : Function.Injective
      (fun z : (StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X).homology 0 => s • z) := by
  let R := ULift.{u} ℤ
  let M := ModuleCat.of R R
  let eps : StableAdams.ArithmeticFractureSquare.SerreSS.mathlibH R X 0 ⟶ M :=
    X.singularHomology₀ε M
  letI : IsIso eps :=
    TopCat.instIsIsoSingularHomology₀εOfPathConnectedSpaceCarrier X M
  let i : (StableAdams.ArithmeticFractureSquare.SerreSS.singChains R X).homology 0 ≅ M :=
    (StableAdams.ArithmeticFractureSquare.SerreSS.abutmentIso R X 0).trans
      (asIso eps)
  let e := i.toLinearEquiv.toAddEquiv
  intro a b hab
  apply e.injective
  apply zsmul_injective_ulift_int s hs
  simpa only [map_zsmul] using congrArg e hab

/-- Positive integral homology locality makes the actual normalized singular
chain complex acyclic after taking the cokernel of multiplication by a
nonzero `s ∈ S`. This is the chain-level Bockstein input for mod-`s` coefficients. -/
theorem isZero_singChains_smulCokernel_positive_of_local
    (S : Submonoid ℤ) (X : TopCat.{u}) [PathConnectedSpace X]
    (hH : ∀ n : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (X : Type u) (n + 1)))
    (s : ℤ) (hsS : s ∈ S) (hs : s ≠ 0) (n : ℕ) :
    CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex
        (StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X) s).X₃.homology (n + 1)) := by
  exact isZero_smulCokernel_positive
    (StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X) s
    (singChains_zsmul_injective X s hs)
    (by
      intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact local_singChains_homology_of_integral S X hH k s hsS)
    (singChains_H0_zsmul_injective X s hs) n

/-- Locality of normalized singular-chain homology transports back to the
contract's exact integral homology object. -/
theorem local_integral_homology_of_singChains (S : Submonoid ℤ) (X : TopCat.{u})
    (n : ℕ)
    (hK : LocalizationCalculus.IsLocal S
      ((StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X).homology n)) :
    LocalizationCalculus.IsLocal S (IntegralHomology (X : Type u) n) := by
  exact local_of_addEquiv S
    (StableAdams.ArithmeticFractureSquare.SerreSS.abutmentIso (ULift.{u} ℤ) X n).toLinearEquiv.toAddEquiv.symm
    hK

/-- Positive acyclicity of every nonzero scalar cokernel complex recovers
positive integral homology locality of the connected space. -/
theorem local_integral_of_singChains_smulCokernel_acyclic
    (S : Submonoid ℤ) (hzero : (0 : ℤ) ∉ S)
    (X : TopCat.{u})
    (hQ : ∀ s ∈ S, ∀ n : ℕ, CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex
        (StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X) s).X₃.homology (n + 1)))
    (n : ℕ) : LocalizationCalculus.IsLocal S
      (IntegralHomology (X : Type u) (n + 1)) := by
  apply local_integral_homology_of_singChains S X (n + 1)
  intro s hsS
  have hs : s ≠ 0 := by
    intro h
    exact hzero (h ▸ hsS)
  apply bijective_smul_homology_of_cokernel_acyclic
    (StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X) s
    (singChains_zsmul_injective X s hs)
    (by
      intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact hQ s hsS k)
    (n + 1) (by omega)

/-- For a connected space and `0 ∉ S`, the contract's positive integral
homology locality is equivalent to positive acyclicity of the scalar
cokernel of its actual normalized integral singular chains. -/
theorem local_integral_iff_singChains_smulCokernel_acyclic
    (S : Submonoid ℤ) (hzero : (0 : ℤ) ∉ S)
    (X : TopCat.{u}) [PathConnectedSpace X] :
    (∀ n : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (X : Type u) (n + 1))) ↔
    (∀ s ∈ S, ∀ n : ℕ, CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex
        (StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X) s).X₃.homology (n + 1))) := by
  constructor
  · intro hH s hsS n
    exact isZero_singChains_smulCokernel_positive_of_local S X hH s hsS
      (by intro hs; exact hzero (hs ▸ hsS)) n
  · intro hQ n
    exact local_integral_of_singChains_smulCokernel_acyclic S hzero X hQ n

set_option linter.style.haveILetI false in
/-- The scalar-cokernel construction preserves a quasi-isomorphism when
integer multiplication is injective degreewise on both chain complexes. -/
theorem quasiIso_smulCokernel_map
    {R : Type u} [CommRing R]
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) (s : ℤ)
    [QuasiIso f]
    (hK : ∀ j, Function.Injective (fun z : K.X j => s • z))
    (hL : ∀ j, Function.Injective (fun z : L.X j => s • z))
    (hsq : (s • 𝟙 K) ≫ f = f ≫ (s • 𝟙 L)) :
    QuasiIso (cokernel.map (s • 𝟙 K) (s • 𝟙 L) f f hsq.symm) := by
  let T := smulCokernelShortComplex K s
  let U := smulCokernelShortComplex L s
  let q := cokernel.map (s • 𝟙 K) (s • 𝟙 L) f f hsq.symm
  have hπ : (cokernel.π (s • 𝟙 K)) ≫ q =
      f ≫ (cokernel.π (s • 𝟙 L)) := by
    change (cokernel.π (s • 𝟙 K)) ≫
      cokernel.desc (s • 𝟙 K) (f ≫ cokernel.π (s • 𝟙 L)) _ = _
    exact cokernel.π_desc _ _ _
  let hTU : T ⟶ U :=
    ShortComplex.homMk f f q
      (by exact hsq.symm)
      (by exact hπ.symm)
  have hT : T.ShortExact := smulCokernelShortComplex_shortExact K s hK
  have hU : U.ShortExact := smulCokernelShortComplex_shortExact L s hL
  have hτ1 : hTU.τ₁ = f := rfl
  have hτ2 : hTU.τ₂ = f := rfl
  have hτ3 : hTU.τ₃ = q := rfl
  haveI : QuasiIso hTU.τ₁ := by
    rw [hτ1]
    exact ‹QuasiIso f›
  haveI : QuasiIso hTU.τ₂ := by
    rw [hτ2]
    exact ‹QuasiIso f›
  have hq : QuasiIso hTU.τ₃ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ hTU hT hU inferInstance inferInstance
  simpa only [hτ3, T, U, smulCokernelShortComplex, q] using hq

set_option linter.style.haveILetI false in
/-- The scalar-cokernel homology vanishes in a degree on one side of a
quasi-isomorphism exactly when it vanishes on the other side. -/
theorem isZero_smulCokernel_homology_iff
    {R : Type u} [CommRing R]
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) (s : ℤ)
    [QuasiIso f]
    (hK : ∀ j, Function.Injective (fun z : K.X j => s • z))
    (hL : ∀ j, Function.Injective (fun z : L.X j => s • z))
    (hsq : (s • 𝟙 K) ≫ f = f ≫ (s • 𝟙 L)) (n : ℕ) :
    CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex K s).X₃.homology n) ↔
    CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex L s).X₃.homology n) := by
  let q := cokernel.map (s • 𝟙 K) (s • 𝟙 L) f f hsq.symm
  haveI : QuasiIso q := quasiIso_smulCokernel_map f s hK hL hsq
  exact (isoOfQuasiIsoAt q n).isZero_iff

open Simplicial in
/-- Nonzero integer multiplication is injective on unnormalized singular
chains with universe-lifted integral coefficients. -/
theorem singChains_unnormalized_zsmul_injective (X : TopCat.{u})
    (s : ℤ) (hs : s ≠ 0) (j : ℕ) :
    Function.Injective (fun z :
      ((TopCat.toSSet.obj X).chainComplex
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).X j => s • z) := by
  let Z := TopCat.toSSet.obj X
  change Function.Injective (fun z :
    (∐ (fun _ : Z _⦋j⦌ =>
      ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) :
        ModuleCat.{u} (ULift.{u} ℤ)) => s • z)
  exact zsmul_injective_coproduct s _ (fun _ => zsmul_injective_ulift_int s hs)

/-- Vanishing of scalar-cokernel homology can be checked on either standard
singular chain complex; both use the original universe-lifted integral coefficient. -/
theorem isZero_singChains_scalar_cokernel_normalization_iff
    (X : TopCat.{u}) (s : ℤ) (hs : s ≠ 0) (n : ℕ) :
    CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex
        ((TopCat.toSSet.obj X).chainComplex
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))) s).X₃.homology n) ↔
    CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex
        (StableAdams.ArithmeticFractureSquare.SerreSS.singChains (ULift.{u} ℤ) X) s).X₃.homology n) := by
  apply isZero_smulCokernel_homology_iff
    ((TopCat.toSSet.obj X).toNormalizedChainComplex
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))) s
    (singChains_unnormalized_zsmul_injective X s hs)
    (singChains_zsmul_injective X s hs)
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- For a connected space, positive integral homology is `S`-local exactly
when the scalar cokernel of its unnormalized singular chains is acyclic in
every positive degree. This uses the same coefficient and universe as the
contract, and makes the unnormalized coefficient comparison available. -/
theorem local_integral_iff_unnormalized_smulCokernel_acyclic
    (S : Submonoid ℤ) (hzero : (0 : ℤ) ∉ S)
    (X : TopCat.{u}) [PathConnectedSpace X] :
    (∀ n : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (X : Type u) (n + 1))) ↔
    (∀ s ∈ S, ∀ n : ℕ, CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex
        ((TopCat.toSSet.obj X).chainComplex
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))) s).X₃.homology (n + 1))) := by
  constructor
  · intro hH s hsS n
    have hs : s ≠ 0 := by
      intro hs0
      exact hzero (hs0 ▸ hsS)
    exact (isZero_singChains_scalar_cokernel_normalization_iff X s hs (n + 1)).2
      ((local_integral_iff_singChains_smulCokernel_acyclic S hzero X).1 hH s hsS n)
  · intro hQ
    apply (local_integral_iff_singChains_smulCokernel_acyclic S hzero X).2
    intro s hsS n
    have hs : s ≠ 0 := by
      intro hs0
      exact hzero (hs0 ▸ hsS)
    exact (isZero_singChains_scalar_cokernel_normalization_iff X s hs (n + 1)).1
      (hQ s hsS n)

/-- Multiplying the coefficient object by an integer induces ordinary
integer multiplication on the full unnormalized simplicial chain complex. -/
theorem unnormalized_coeffMap_zsmul_id {R : Type u} [CommRing R]
    (Z : SSet.{u}) (M : ModuleCat.{u} R) (s : ℤ) :
    ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (s • 𝟙 M)).app Z =
      s • 𝟙 (Z.chainComplex M) := by
  rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id,
    NatTrans.app_zsmul]
  rfl

private theorem sigmaConst_fixed_preservesColimits {R : Type u} [CommRing R]
    (α : Type u) :
    PreservesColimits
      ((sigmaConst : ModuleCat.{u} R ⥤ Type u ⥤ ModuleCat.{u} R) ⋙
        (evaluation (Type u) (ModuleCat.{u} R)).obj α) := by
  change PreservesColimits
    ((Functor.const (Discrete α) : ModuleCat.{u} R ⥤
      (Discrete α ⥤ ModuleCat.{u} R)) ⋙ colim)
  infer_instance

set_option linter.style.haveILetI false in
private theorem unnormalizedChains_preservesCokernels {R : Type u} [CommRing R]
    (Z : SSet.{u}) :
    PreservesColimitsOfShape WalkingParallelPair
      ((SSet.chainComplexFunctor (ModuleCat.{u} R)).flip.obj Z) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingParallelPair
    ((sigmaConst : ModuleCat.{u} R ⥤ Type u ⥤ ModuleCat.{u} R) ⋙
      (evaluation (Type u) (ModuleCat.{u} R)).obj
        (Z.obj (Opposite.op { len := n })))
  letI := sigmaConst_fixed_preservesColimits (R := R)
    (Z.obj (Opposite.op { len := n }))
  infer_instance

set_option linter.style.haveILetI false in
/-- Unnormalized chains turn the cokernel of multiplication on the
coefficient module into the categorical scalar cokernel of the chain complex. -/
noncomputable def unnormalized_scalarCokernel_iso_coeffCokernel
    {R : Type u} [CommRing R] (Z : SSet.{u})
    (M : ModuleCat.{u} R) (s : ℤ) :
    cokernel (s • 𝟙 (Z.chainComplex M)) ≅
      Z.chainComplex (cokernel (s • 𝟙 M)) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} R)).flip.obj Z
  letI : PreservesColimitsOfShape WalkingParallelPair F :=
    unnormalizedChains_preservesCokernels Z
  letI : PreservesColimit (parallelPair (s • 𝟙 M) 0) F := inferInstance
  let e := PreservesCokernel.iso F (s • 𝟙 M)
  have e' : cokernel (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map
      (s • 𝟙 M)).app Z) ≅ Z.chainComplex (cokernel (s • 𝟙 M)) := e.symm
  rw [unnormalized_coeffMap_zsmul_id] at e'
  exact e'

/-- A scalar-cokernel complex is acyclic in degree `n` exactly when
unnormalized chains with its actual coefficient cokernel are acyclic there. -/
theorem isZero_unnormalized_scalarCokernel_iff_coeffCokernel
    {R : Type u} [CommRing R] (Z : SSet.{u})
    (M : ModuleCat.{u} R) (s : ℤ) (n : ℕ) :
    CategoryTheory.Limits.IsZero
      ((smulCokernelShortComplex (Z.chainComplex M) s).X₃.homology n) ↔
    CategoryTheory.Limits.IsZero
      ((Z.chainComplex (cokernel (s • 𝟙 M))).homology n) := by
  exact (HomologicalComplex.homologyMapIso
    (unnormalized_scalarCokernel_iso_coeffCokernel Z M s) n).isZero_iff

/-- The genuine coefficient object obtained by quotienting
universe-lifted integers by multiplication by `s`. -/
abbrev scalarQuotientCoeff (s : ℤ) : ModuleCat.{u} (ULift.{u} ℤ) :=
  cokernel (s • 𝟙 (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)))

/-- The categorical quotient of the regular module by integer multiplication
is the regular module of the principal-ideal quotient ring, after restricting
its scalars to the original ring. -/
noncomputable def scalarCokernelIsoQuotientRing
    {R : Type u} [CommRing R] (s : ℤ) :
    cokernel (s • 𝟙 (ModuleCat.of R R)) ≅
      ModuleCat.of R (R ⧸ Ideal.span {(s : R)}) := by
  let M := ModuleCat.of R R
  let f : M ⟶ M := s • 𝟙 M
  have hf : ModuleCat.Hom.hom f = LinearMap.mul R R (s : R) := by
    ext
    simp [f]
  have hrange : (ModuleCat.Hom.hom f).range = Ideal.span {(s : R)} := by
    rw [hf, Ideal.range_mul']
  let e := ModuleCat.cokernelIsoRangeQuotient f
  rw [hrange] at e
  exact e

/-- The chosen integer is zero in its genuine principal-ideal quotient ring. -/
theorem intCast_eq_zero_quotientRing (s : ℤ) :
    let R := ULift.{u} ℤ
    let Q := R ⧸ Ideal.span {(s : R)}
    (s : Q) = 0 := by
  intro R Q
  change (Ideal.Quotient.mk (Ideal.span {(s : R)})) (s : R) = 0
  exact Ideal.Quotient.mk_singleton_self (s : R)

/-- The quotient regular module agrees with restriction of scalars of the
quotient ring's own regular module. -/
noncomputable def quotientRegularRestrictIso
    {R : Type u} [CommRing R] (s : ℤ) :
    let I : Ideal R := Ideal.span {(s : R)}
    let Q := R ⧸ I
    ModuleCat.of R Q ≅
      (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (ModuleCat.of Q Q) := by
  intro I Q
  exact Iso.refl _

/-- The exact `ULift ℤ` coefficient cokernel is the regular module of its
principal-ideal quotient ring, viewed through restriction of scalars. -/
noncomputable def scalarQuotientCoeffIsoRestrict (s : ℤ) :
    let R := ULift.{u} ℤ
    let I : Ideal R := Ideal.span {(s : R)}
    let Q := R ⧸ I
    scalarQuotientCoeff.{u} s ≅
      (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (ModuleCat.of Q Q) := by
  intro R I Q
  exact (scalarCokernelIsoQuotientRing (R := R) s).trans
    (quotientRegularRestrictIso (R := R) s)

/-- Unnormalized chains with the original coefficient cokernel agree with
quotient-ring chains after the exact restriction-of-scalars functor. -/
noncomputable def scalarQuotientChainIsoRestrict (s : ℤ) (Z : SSet.{u}) :
    let R := ULift.{u} ℤ
    let I : Ideal R := Ideal.span {(s : R)}
    let Q := R ⧸ I
    let F := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
    Z.chainComplex (scalarQuotientCoeff.{u} s) ≅
      (F.mapHomologicalComplex (.down ℕ)).obj
        (Z.chainComplex (ModuleCat.of Q Q)) := by
  intro R I Q F
  letI : ∀ (T : Type u), PreservesColimitsOfShape (Discrete T) F :=
    fun _ => inferInstance
  let e₁ := ((SSet.chainComplexFunctor (ModuleCat.{u} R)).mapIso
    (scalarQuotientCoeffIsoRestrict.{u} s)).app Z
  let e₂ := (SSet.chainComplexFunctorObjCompMapIso F
    (ModuleCat.of Q Q)).symm.app Z
  exact e₁.trans e₂

/-- Restriction of scalars reflects exactness because the underlying additive
groups and the functions in the short complex are unchanged. -/
theorem restrictScalars_exact_iff {R Q : Type u} [CommRing R] [CommRing Q]
    (f : R →+* Q) (S : ShortComplex (ModuleCat.{u} Q)) :
    (S.map (ModuleCat.restrictScalars f)).Exact ↔ S.Exact := by
  rw [ShortComplex.moduleCat_exact_iff, ShortComplex.moduleCat_exact_iff]
  rfl

/-- Restriction of scalars preserves and reflects vanishing homology in each
degree, without changing the underlying chain-level exactness. -/
theorem isZero_homology_restrictScalars_iff
    {R Q : Type u} [CommRing R] [CommRing Q]
    (f : R →+* Q) (K : ChainComplex (ModuleCat.{u} Q) ℕ) (n : ℕ) :
    CategoryTheory.Limits.IsZero
      ((((ModuleCat.restrictScalars f).mapHomologicalComplex (.down ℕ)).obj K).homology n) ↔
    CategoryTheory.Limits.IsZero (K.homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff, HomologicalComplex.exactAt_iff]
  change ((K.sc n).map (ModuleCat.restrictScalars f)).Exact ↔ (K.sc n).Exact
  exact restrictScalars_exact_iff f (K.sc n)

/-- Acyclicity with the original scalar-cokernel coefficient object is
equivalent, degree by degree, to acyclicity over the genuine quotient ring. -/
theorem isZero_scalarQuotientCoeff_iff_quotientRing
    (s : ℤ) (Z : SSet.{u}) (n : ℕ) :
    let R := ULift.{u} ℤ
    let I : Ideal R := Ideal.span {(s : R)}
    let Q := R ⧸ I
    CategoryTheory.Limits.IsZero
      ((Z.chainComplex (scalarQuotientCoeff.{u} s)).homology n) ↔
    CategoryTheory.Limits.IsZero
      ((Z.chainComplex (ModuleCat.of Q Q)).homology n) := by
  intro R I Q
  let e := scalarQuotientChainIsoRestrict.{u} s Z
  exact (HomologicalComplex.homologyMapIso e n).isZero_iff.trans
    (isZero_homology_restrictScalars_iff (Ideal.Quotient.mk I)
      (Z.chainComplex (ModuleCat.of Q Q)) n)

/-- For a connected space and `0 ∉ S`, the contract's positive integral
homology is local exactly when singular chains with the actual coefficient
quotient by each `s ∈ S` are acyclic in every positive degree. -/
theorem local_integral_iff_scalarQuotientCoeff_acyclic
    (S : Submonoid ℤ) (hzero : (0 : ℤ) ∉ S)
    (X : TopCat.{u}) [PathConnectedSpace X] :
    (∀ n : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (X : Type u) (n + 1))) ↔
    (∀ s ∈ S, ∀ n : ℕ, CategoryTheory.Limits.IsZero
      (((TopCat.toSSet.obj X).chainComplex
        (scalarQuotientCoeff.{u} s)).homology (n + 1))) := by
  constructor
  · intro hH s hsS n
    exact (isZero_unnormalized_scalarCokernel_iff_coeffCokernel
      (TopCat.toSSet.obj X)
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) s (n + 1)).1
      ((local_integral_iff_unnormalized_smulCokernel_acyclic S hzero X).1
        hH s hsS n)
  · intro hQ
    apply (local_integral_iff_unnormalized_smulCokernel_acyclic S hzero X).2
    intro s hsS n
    exact (isZero_unnormalized_scalarCokernel_iff_coeffCokernel
      (TopCat.toSSet.obj X)
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) s (n + 1)).2
      (hQ s hsS n)

/-- Positive integral locality is equivalent to positive singular-homology
acyclicity over each genuine principal-ideal quotient ring. This is a proved
comparison with the contract's original coefficient object and excludes H₀. -/
theorem local_integral_iff_quotientRing_acyclic
    (S : Submonoid ℤ) (hzero : (0 : ℤ) ∉ S)
    (X : TopCat.{u}) [PathConnectedSpace X] :
    (∀ n : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (X : Type u) (n + 1))) ↔
    (∀ s ∈ S, ∀ n : ℕ,
      let R := ULift.{u} ℤ
      let I : Ideal R := Ideal.span {(s : R)}
      let Q := R ⧸ I
      CategoryTheory.Limits.IsZero
        (((singularHomologyFunctor (ModuleCat.{u} Q) (n + 1)).obj
          (ModuleCat.of Q Q)).obj X)) := by
  constructor
  · intro hH s hsS n
    exact (isZero_scalarQuotientCoeff_iff_quotientRing s
      (TopCat.toSSet.obj X) (n + 1)).1
      ((local_integral_iff_scalarQuotientCoeff_acyclic S hzero X).1 hH s hsS n)
  · intro hQ
    apply (local_integral_iff_scalarQuotientCoeff_acyclic S hzero X).2
    intro s hsS n
    exact (isZero_scalarQuotientCoeff_iff_quotientRing s
      (TopCat.toSSet.obj X) (n + 1)).2 (hQ s hsS n)

/-- For a connected space, positive singular acyclicity over a coefficient
ring supplies the reduced acyclicity expected by the path-fibration theorem. -/
theorem reducedAcyclic_of_positive_ring {R : Type u} [CommRing R]
    (X : TopCat.{u}) [PathConnectedSpace X]
    (hpos : ∀ n : ℕ, CategoryTheory.Limits.IsZero
      (((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
        (ModuleCat.of R R)).obj X)) :
    ∀ n : ℕ, CategoryTheory.Limits.IsZero
      ((TauCeti.reducedSingularHomologyFunctor
        (ModuleCat.of R R) n).obj X) := by
  exact (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.AcyclicConnected.reducedAcyclic_iff
    (R := R) X).2 ⟨by infer_instance, hpos⟩

/-- The supplied path fibration propagates positive integral locality from
the actual lower Eilenberg--Mac Lane model to the actual higher one. -/
theorem local_KA_homology_of_local_KLower
    (S : Submonoid ℤ) (hzero : (0 : ℤ) ∉ S)
    (A : Type u) [AddCommGroup A] (m : ℕ)
    (hLower : ∀ j : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.EMPathFibration.KLower A m) (j + 1))) :
    ∀ j : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) (j + 1)) := by
  have hPC : PathConnectedSpace (StableAdams.ArithmeticFractureSquare.EMPathFibration.KLower A m) := by
    cases m with
    | zero =>
        change PathConnectedSpace (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A)
        infer_instance
    | succ k => exact StableAdams.ArithmeticFractureSquare.HigherEM.pathConnectedSpace_KA A k
  have hKApc : PathConnectedSpace (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) :=
    StableAdams.ArithmeticFractureSquare.HigherEM.pathConnectedSpace_KA A m
  apply (local_integral_iff_quotientRing_acyclic S hzero
    (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m)).2
  intro s hsS j
  let R := ULift.{u} ℤ
  let I : Ideal R := Ideal.span {(s : R)}
  let Q := R ⧸ I
  have hposLower : ∀ k : ℕ, CategoryTheory.Limits.IsZero
      (((singularHomologyFunctor (ModuleCat.{u} Q) (k + 1)).obj
        (ModuleCat.of Q Q)).obj (StableAdams.ArithmeticFractureSquare.EMPathFibration.KLower A m)) :=
    (local_integral_iff_quotientRing_acyclic S hzero
      (StableAdams.ArithmeticFractureSquare.EMPathFibration.KLower A m)).1 hLower s hsS
  have hredLower := reducedAcyclic_of_positive_ring (R := Q)
    (StableAdams.ArithmeticFractureSquare.EMPathFibration.KLower A m) hposLower
  have hredKA : ∀ k : ℕ, CategoryTheory.Limits.IsZero
      ((TauCeti.reducedSingularHomologyFunctor
        (ModuleCat.of Q Q) k).obj (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m)) :=
    fun k => StableAdams.ArithmeticFractureSquare.STorsionEM.isZero_reduced_KA_of_lower Q A m hredLower k
  exact ((StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.AcyclicConnected.reducedAcyclic_iff
    (R := Q) (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m)).1 hredKA).2 j

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.Bar in
/-- On a degree-one bar generator, the group homology map induced by
integer multiplication applies that multiplication to the group label. -/
theorem groupHomology_H1_map_zsmul_single {R : Type u} [CommRing R]
    (A : Type u) [AddCommGroup A] (s : ℤ)
    (g : Multiplicative A) (r : R) :
    let f := AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A)
    (groupHomology.map f (trivialRes R f) 1)
      (groupHomology.H1π (trivRep R A)
        ((groupHomology.cycles₁IsoOfIsTrivial (trivRep R A)).inv
          (Finsupp.single g r))) =
      groupHomology.H1π (trivRep R A)
        ((groupHomology.cycles₁IsoOfIsTrivial (trivRep R A)).inv
          (Finsupp.single (f g) r)) := by
  intro f
  rw [← ModuleCat.comp_apply, groupHomology.H1π_comp_map,
    ModuleCat.comp_apply]
  congr 1
  apply Subtype.ext
  simp only [groupHomology.mapCycles₁_hom]
  change (groupHomology.chainsMap₁ f (trivialRes R f))
      (((groupHomology.cycles₁IsoOfIsTrivial (trivRep R A)).inv
        (Finsupp.single g r)).1) =
      ((groupHomology.cycles₁IsoOfIsTrivial (trivRep R A)).inv
        (Finsupp.single (f g) r)).1
  rw [groupHomology.cycles₁IsoOfIsTrivial_inv_apply,
    groupHomology.cycles₁IsoOfIsTrivial_inv_apply]
  simp [groupHomology.chainsMap₁, StableAdams.ArithmeticFractureSquare.Bar.trivialRes]

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.Bar in
/-- Integer multiplication on an abelian group kills each degree-one
homology generator when that integer is zero in the coefficient ring. -/
theorem groupHomology_H1_map_zsmul_single_zero {R : Type u} [CommRing R]
    (A : Type u) [AddCommGroup A] (s : ℤ) (hs : (s : R) = 0)
    (g : Multiplicative A) (r : R) :
    let f := AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A)
    (groupHomology.map f (trivialRes R f) 1)
      (groupHomology.H1π (trivRep R A)
        ((groupHomology.cycles₁IsoOfIsTrivial (trivRep R A)).inv
          (Finsupp.single g r))) = 0 := by
  intro f
  rw [groupHomology_H1_map_zsmul_single]
  apply (groupHomology.H1AddEquivOfIsTrivial (trivRep R A)).injective
  rw [map_zero, groupHomology.H1AddEquivOfIsTrivial_single]
  have hf : f g = g ^ s := by
    change Multiplicative.ofAdd (s • Multiplicative.toAdd g) = g ^ s
    simp [ofAdd_zsmul]
  rw [hf, map_zpow]
  change (s • Additive.ofMul (Group.Abelianization.of g)) ⊗ₜ[ℤ] r = 0
  rw [TensorProduct.smul_tmul]
  have hsr : s • r = 0 := by simp [zsmul_eq_mul, hs]
  rw [hsr, tmul_zero]

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.Bar in
/-- With coefficients on which `s` vanishes, multiplication by `s` on any
abelian group induces the zero map on its actual degree-one group homology. -/
theorem groupHomology_H1_map_zsmul_zero {R : Type u} [CommRing R]
    (A : Type u) [AddCommGroup A] (s : ℤ) (hs : (s : R) = 0) :
    let f := AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A)
    groupHomology.map f (trivialRes R f) 1 = 0 := by
  intro f
  let V := trivRep R A
  let e := groupHomology.cycles₁IsoOfIsTrivial V
  have hv (v : Multiplicative A →₀ R) :
      (groupHomology.map f (trivialRes R f) 1)
        (groupHomology.H1π V (e.inv v)) = 0 := by
    induction v using Finsupp.induction with
    | zero => simp
    | single_add g r v _ _ ih =>
        simpa only [map_add, zero_add] using
          congrArg₂ (· + ·) (groupHomology_H1_map_zsmul_single_zero A s hs g r) ih
  apply ModuleCat.hom_ext
  ext y
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (groupHomology.H1π V)).1
    (inferInstance : Epi (groupHomology.H1π V)) y
  have hz : z = e.inv (e.hom z) := by simp [e]
  rw [hz]
  simpa using hv (e.hom z)

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- Finite local groups are acyclic in positive degrees with any coefficient
ring where a local scalar vanishes. The averaging homotopy kills homology
by the group order, and coprimality supplies a Bézout identity. -/
theorem isZero_finite_local_HC_positive_scalar_zero {R : Type u} [CommRing R]
    (S : Submonoid ℤ) (H : Type u) [AddCommGroup H] [Fintype H]
    (hH : LocalizationCalculus.IsLocal S H)
    (s : ℤ) (hsS : s ∈ S) (hsR : (s : R) = 0) (n : ℕ) :
    IsZero ((HC R H).homology (n + 1)) := by
  let C := HC R H
  let e := StableAdams.ArithmeticFractureSquare.SimplicialModel.hcEquivHomology C (n + 1)
  obtain ⟨a, b, hab⟩ := finite_local_card_coprime S H hH s hsS
  have hcycle (y : StableAdams.ArithmeticFractureSquare.FilteredSpectral.Hc C (n + 1)) : y = 0 := by
    have hsY : s • y = 0 := by
      rw [← Int.cast_smul_eq_zsmul R s y, hsR, zero_smul]
    have hcard : (Fintype.card H) • y = 0 := finite_bar_order_annihilates_Hc n y
    calc
      y = (1 : ℤ) • y := (one_smul ℤ y).symm
      _ = (a * s + b * (Fintype.card H : ℤ)) • y := by rw [hab]
      _ = 0 := by
        rw [add_smul, mul_smul, mul_smul, hsY]
        have hcardZ : (Fintype.card H : ℤ) • y = 0 := by simpa using hcard
        rw [hcardZ, smul_zero, smul_zero, zero_add]
  have hzero (y : C.homology (n + 1)) : y = 0 := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hcycle x, map_zero]
  have hsub : Subsingleton (C.homology (n + 1)) :=
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The cyclic shift short complex, restricted along projection from
`ℤ × A`, is the relative shift sequence needed for a product calculation. -/
private def intCyclicProductShortComplex (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] :
    ShortComplex (Rep R (Multiplicative (ULift.{u} ℤ) × Multiplicative A)) :=
  (intCyclicShortComplex R).map
    (Rep.resFunctor (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A)))

/-- The relative shift sequence is short exact for every abelian factor. -/
theorem intCyclicProductShortComplex_shortExact (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] :
    (intCyclicProductShortComplex R A).ShortExact := by
  exact (Rep.shortExact_res
    (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))).2
      (intCyclic_shortComplex_shortExact R)

/-- Its quotient representation is the genuine trivial representation of
the product group. -/
theorem intCyclicProductShortComplex_X3 (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] :
    (intCyclicProductShortComplex R A).X₃ =
      Rep.trivial R (Multiplicative (ULift.{u} ℤ) × Multiplicative A) R := by
  rfl

/-- The second factor as a subgroup of the product, for the Shapiro
comparison with the relative shift sequence. -/
private def intCyclicProductSecondSubgroup (A : Type u) [AddCommGroup A] :
    Subgroup (Multiplicative (ULift.{u} ℤ) × Multiplicative A) :=
  (MonoidHom.inr (Multiplicative (ULift.{u} ℤ)) (Multiplicative A)).range

/-- The second factor identifies with that subgroup without changing its
group structure. -/
noncomputable def intCyclicProductSecondEquiv (A : Type u) [AddCommGroup A] :
    Multiplicative A ≃* intCyclicProductSecondSubgroup A :=
  MonoidHom.ofInjective (by
    intro x y h
    exact congrArg Prod.snd h)

/-- Projection to the infinite cyclic factor is trivial on the embedded
second factor. -/
theorem intCyclicProduct_fst_second_one (A : Type u) [AddCommGroup A] :
    (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A)).comp
      (intCyclicProductSecondSubgroup A).subtype = 1 := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a, ha⟩ := x.2
  change (x.1).1 = 1
  rw [← ha]
  rfl

/-- The second factor fixes the unit basis vector in the restricted cyclic
regular representation; this supplies the adjunction unit for induction. -/
theorem intCyclicProductSecond_fixed_basis (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A]
    (g : intCyclicProductSecondSubgroup A) :
    ((Rep.res
      (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
      (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))).ρ (g :
        Multiplicative (ULift.{u} ℤ) × Multiplicative A))
      (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1 := by
  let p := MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A)
  have hp : p (g : Multiplicative (ULift.{u} ℤ) × Multiplicative A) = 1 := by
    change p ((intCyclicProductSecondSubgroup A).subtype g) = 1
    have h := congrArg (fun f : intCyclicProductSecondSubgroup A →*
      Multiplicative (ULift.{u} ℤ) => f g)
      (intCyclicProduct_fst_second_one A)
    simpa only [MonoidHom.comp_apply, MonoidHom.one_apply] using h
  change ((Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))).ρ (p g))
    (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  rw [hp, map_one]
  rfl

/-- The unit basis vector gives a morphism from the trivial second-factor
representation into the restricted regular representation. -/
noncomputable def intCyclicProductFixedBasisHom (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] :
    Rep.trivial R (intCyclicProductSecondSubgroup A) R ⟶
      Rep.res (intCyclicProductSecondSubgroup A).subtype
        (Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
          (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))) := by
  let S := intCyclicProductSecondSubgroup A
  let p := MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A)
  let P := Rep.res p (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))
  let v : MonoidAlgebra R (Multiplicative (ULift.{u} ℤ)) := MonoidAlgebra.single 1 1
  let L : R →ₗ[R] MonoidAlgebra R (Multiplicative (ULift.{u} ℤ)) :=
    (LinearMap.id : R →ₗ[R] R).smulRight v
  refine Rep.ofHom ⟨L, ?_⟩
  intro g
  apply LinearMap.ext
  intro r
  change L r = P.ρ (g : Multiplicative (ULift.{u} ℤ) × Multiplicative A) (L r)
  change r • v = P.ρ (g : Multiplicative (ULift.{u} ℤ) × Multiplicative A) (r • v)
  rw [map_smul, intCyclicProductSecond_fixed_basis R A g]

/-- The Frobenius adjunction sends the fixed basis vector to a map from
the representation induced from the second factor. -/
noncomputable def intCyclicProductIndToRegular (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] :
    Rep.ind (intCyclicProductSecondSubgroup A).subtype
      (Rep.trivial R (intCyclicProductSecondSubgroup A) R) ⟶
    Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
      (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))) :=
  (Rep.indResHomEquiv (intCyclicProductSecondSubgroup A).subtype
    (Rep.trivial R (intCyclicProductSecondSubgroup A) R)
    (Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
      (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))))).symm
        (intCyclicProductFixedBasisHom R A)

theorem intCyclicProductFixedBasisHom_apply (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] (r : R) :
    (intCyclicProductFixedBasisHom R A).hom r =
      r • (MonoidAlgebra.single 1 1 : MonoidAlgebra R (Multiplicative (ULift.{u} ℤ))) := by
  rfl

/-- The induced-to-regular map sends the canonical induced generator to
the unit basis vector of the cyclic group algebra. -/
theorem intCyclicProductIndToRegular_mk_one (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] (r : R) :
    (intCyclicProductIndToRegular R A).hom
      (Representation.IndV.mk (intCyclicProductSecondSubgroup A).subtype
        (Rep.trivial R (intCyclicProductSecondSubgroup A) R).ρ 1 r) =
      r • (MonoidAlgebra.single 1 1 : MonoidAlgebra R (Multiplicative (ULift.{u} ℤ))) := by
  let S := intCyclicProductSecondSubgroup A
  let p := MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A)
  let P := Rep.res p (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))
  have h := congrArg (fun φ : Rep.trivial R S R ⟶ Rep.res S.subtype P => φ.hom r)
    ((Rep.indResHomEquiv S.subtype (Rep.trivial R S R) P).apply_symm_apply
      (intCyclicProductFixedBasisHom R A))
  rw [Rep.indResHomEquiv_apply] at h
  change (intCyclicProductIndToRegular R A).hom
      (Representation.IndV.mk S.subtype (Rep.trivial R S R).ρ 1 r) =
        (intCyclicProductFixedBasisHom R A).hom r at h
  rw [intCyclicProductFixedBasisHom_apply R A r] at h
  exact h

/-- The induced-to-regular map is determined on every induced generator by
the product-group action on the unit basis vector. -/
theorem intCyclicProductIndToRegular_mk (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A]
    (h : Multiplicative (ULift.{u} ℤ) × Multiplicative A) (r : R) :
    (intCyclicProductIndToRegular R A).hom
      (Representation.IndV.mk (intCyclicProductSecondSubgroup A).subtype
        (Rep.trivial R (intCyclicProductSecondSubgroup A) R).ρ h r) =
      (Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
        (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))).ρ h⁻¹
          (r • (MonoidAlgebra.single 1 1 :
            MonoidAlgebra R (Multiplicative (ULift.{u} ℤ)))) := by
  let S := intCyclicProductSecondSubgroup A
  let P := Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
    (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))
  let f := intCyclicProductIndToRegular R A
  have hmk :
      (Rep.ind S.subtype (Rep.trivial R S R)).ρ h⁻¹
        (Representation.IndV.mk S.subtype (Rep.trivial R S R).ρ 1 r) =
      Representation.IndV.mk S.subtype (Rep.trivial R S R).ρ h r := by
    simpa only [inv_inv, one_mul] using
      (Representation.ind_mk S.subtype (Rep.trivial R S R).ρ h⁻¹ 1 r)
  rw [← hmk]
  rw [Rep.hom_comm_apply f h⁻¹]
  rw [intCyclicProductIndToRegular_mk_one R A r]

/-- On induced basis generators, the map is the cyclic group-algebra basis
vector at the inverse of the first product coordinate. -/
theorem intCyclicProductIndToRegular_mk_single (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A]
    (h : Multiplicative (ULift.{u} ℤ) × Multiplicative A) (r : R) :
    (intCyclicProductIndToRegular R A).hom
      (Representation.IndV.mk (intCyclicProductSecondSubgroup A).subtype
        (Rep.trivial R (intCyclicProductSecondSubgroup A) R).ρ h r) =
      (MonoidAlgebra.single h.1⁻¹ r :
        MonoidAlgebra R (Multiplicative (ULift.{u} ℤ))) := by
  rw [intCyclicProductIndToRegular_mk]
  change ((Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))).ρ h.1⁻¹)
    (r • MonoidAlgebra.single 1 1) = MonoidAlgebra.single h.1⁻¹ r
  rw [map_smul]
  simp [Representation.ofMulAction_single, MonoidAlgebra.smul_single]

/-- Every basis vector of the restricted cyclic regular representation is
the image of an induced generator. -/
theorem intCyclicProductIndToRegular_epi (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] :
    Epi (intCyclicProductIndToRegular R A) := by
  classical
  let f := intCyclicProductIndToRegular R A
  apply (Rep.epi_iff_surjective f).2
  intro y
  change MonoidAlgebra R (Multiplicative (ULift.{u} ℤ)) at y
  have hsingle (g : Multiplicative (ULift.{u} ℤ)) (r : R) :
      ∃ x, f.hom x = (MonoidAlgebra.single g r :
        MonoidAlgebra R (Multiplicative (ULift.{u} ℤ))) := by
    refine ⟨Representation.IndV.mk (intCyclicProductSecondSubgroup A).subtype
      (Rep.trivial R (intCyclicProductSecondSubgroup A) R).ρ (g⁻¹, 1) r, ?_⟩
    simpa only [inv_inv] using
      (intCyclicProductIndToRegular_mk_single R A (g⁻¹, 1) r)
  apply MonoidAlgebra.induction_on y
  · intro g
    obtain ⟨x, hx⟩ := hsingle g 1
    exact ⟨x, by simpa only [MonoidAlgebra.of_apply] using hx⟩
  · intro x y hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  · intro r x hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨r • a, by rw [map_smul, ha]⟩

/-- In the induced trivial representation, the second product coordinate
does not change an induced generator. -/
theorem intCyclicProductInd_mk_second_eq (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A]
    (h : Multiplicative (ULift.{u} ℤ) × Multiplicative A) (r : R) :
    Representation.IndV.mk (intCyclicProductSecondSubgroup A).subtype
      (Rep.trivial R (intCyclicProductSecondSubgroup A) R).ρ h r =
    Representation.IndV.mk (intCyclicProductSecondSubgroup A).subtype
      (Rep.trivial R (intCyclicProductSecondSubgroup A) R).ρ (h.1, 1) r := by
  let S := intCyclicProductSecondSubgroup A
  let g : S := ⟨(1, h.2⁻¹), ⟨h.2⁻¹, rfl⟩⟩
  let ρ := (Representation.leftRegular R
    (Multiplicative (ULift.{u} ℤ) × Multiplicative A)).comp S.subtype
  let τ := (Rep.trivial R S R).ρ
  have hr := Representation.Coinvariants.mk_inv_tmul ρ τ
    (MonoidAlgebra.single (h.1, 1) 1) r g
  simpa [Representation.IndV.mk, ρ, τ, g,
    Representation.ofMulAction_single, MonoidAlgebra.smul_single] using hr

/-- A linear inverse candidate defined on the cyclic group-algebra basis. -/
noncomputable def intCyclicProductRegularToInd (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] :
    MonoidAlgebra R (Multiplicative (ULift.{u} ℤ)) →ₗ[R]
      (Rep.ind (intCyclicProductSecondSubgroup A).subtype
        (Rep.trivial R (intCyclicProductSecondSubgroup A) R)) := by
  let S := intCyclicProductSecondSubgroup A
  exact ((Finsupp.lift (Representation.IndV S.subtype (Rep.trivial R S R).ρ)
    R (Multiplicative (ULift.{u} ℤ)))
      (fun z => Representation.IndV.mk S.subtype (Rep.trivial R S R).ρ
        (z⁻¹, 1) 1)).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem intCyclicProductRegularToInd_single (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A]
    (z : Multiplicative (ULift.{u} ℤ)) (r : R) :
    intCyclicProductRegularToInd R A (MonoidAlgebra.single z r) =
      Representation.IndV.mk (intCyclicProductSecondSubgroup A).subtype
        (Rep.trivial R (intCyclicProductSecondSubgroup A) R).ρ (z⁻¹, 1) r := by
  simp only [intCyclicProductRegularToInd, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, Finsupp.lift_apply, Finsupp.sum_single_index,
    zero_smul]
  rw [← map_smul]
  congr 1
  change r •
    ((MonoidAlgebra.single (z⁻¹, 1) 1 :
      MonoidAlgebra R (Multiplicative (ULift.{u} ℤ) × Multiplicative A)) ⊗ₜ[R] (1 : R)) =
    (MonoidAlgebra.single (z⁻¹, 1) 1 :
      MonoidAlgebra R (Multiplicative (ULift.{u} ℤ) × Multiplicative A)) ⊗ₜ[R] r
  simpa only [smul_eq_mul, mul_one] using
    (TensorProduct.tmul_smul (R := R) (R' := R) r
      (MonoidAlgebra.single (z⁻¹, 1) 1 :
        MonoidAlgebra R (Multiplicative (ULift.{u} ℤ) × Multiplicative A)) (1 : R)).symm

theorem intCyclicProductIndToRegular_leftInverse (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] :
    (intCyclicProductRegularToInd R A).comp
      (intCyclicProductIndToRegular R A).hom.toLinearMap = LinearMap.id := by
  let S := intCyclicProductSecondSubgroup A
  apply Representation.IndV.hom_ext S.subtype (Rep.trivial R S R).ρ
  intro h
  apply LinearMap.ext
  intro r
  change intCyclicProductRegularToInd R A
      ((intCyclicProductIndToRegular R A).hom
        (Representation.IndV.mk S.subtype (Rep.trivial R S R).ρ h r)) =
    Representation.IndV.mk S.subtype (Rep.trivial R S R).ρ h r
  rw [intCyclicProductIndToRegular_mk_single,
    intCyclicProductRegularToInd_single]
  simpa only [inv_inv] using
    (intCyclicProductInd_mk_second_eq R A h r).symm

/-- The relative cyclic regular representation is the genuine representation
induced from the trivial representation of the second factor. -/
theorem intCyclicProductIndToRegular_isIso (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] :
    IsIso (intCyclicProductIndToRegular R A) := by
  let f := intCyclicProductIndToRegular R A
  have hleft : Function.LeftInverse (intCyclicProductRegularToInd R A) f.hom := by
    intro x
    have h := congrArg (fun L :
      (Rep.ind (intCyclicProductSecondSubgroup A).subtype
        (Rep.trivial R (intCyclicProductSecondSubgroup A) R)) →ₗ[R]
        (Rep.ind (intCyclicProductSecondSubgroup A).subtype
          (Rep.trivial R (intCyclicProductSecondSubgroup A) R)) => L x)
      (intCyclicProductIndToRegular_leftInverse R A)
    exact h
  have : Mono f := (Rep.mono_iff_injective f).2 hleft.injective
  have : Epi f := intCyclicProductIndToRegular_epi R A
  exact isIso_of_mono_of_epi f

/-- Shapiro identifies the homology of the relative cyclic regular
representation with the homology of the second-factor subgroup. -/
noncomputable def intCyclicProductHomologyIso (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] (n : ℕ) :
    groupHomology
      (Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
        (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))) n ≅
      groupHomology (Rep.trivial R (intCyclicProductSecondSubgroup A) R) n := by
  classical
  let f := intCyclicProductIndToRegular R A
  letI : IsIso f := intCyclicProductIndToRegular_isIso R A
  exact ((groupHomology.functor R
    (Multiplicative (ULift.{u} ℤ) × Multiplicative A) n).mapIso (asIso f)).symm ≪≫
      groupHomology.indIso (intCyclicProductSecondSubgroup A)
        (Rep.trivial R (intCyclicProductSecondSubgroup A) R) n

/-- The subgroup in Shapiro's comparison is the actual second abelian
factor, so the middle-term homology agrees with its group homology. -/
noncomputable def intCyclicProductHomologySecondIso (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] (n : ℕ) :
    groupHomology
      (Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
        (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))) n ≅
      groupHomology (Rep.trivial R (Multiplicative A) R) n :=
  intCyclicProductHomologyIso R A n ≪≫
    groupHomology.mapIso (intCyclicProductSecondEquiv A).symm
      (LinearEquiv.refl R R) (by intro g; rfl) n

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- The finite local-group averaging argument also vanishes the genuine
group homology of its trivial representation. -/
theorem isZero_finite_local_groupHomology_positive_scalar_zero
    (R : Type u) [CommRing R] (S : Submonoid ℤ)
    (A : Type u) [AddCommGroup A] [Fintype A]
    (hA : LocalizationCalculus.IsLocal S A)
    (s : ℤ) (hsS : s ∈ S) (hsR : (s : R) = 0) (n : ℕ) :
    IsZero (groupHomology (Rep.trivial R (Multiplicative A) R) (n + 1)) := by
  have hHC := isZero_finite_local_HC_positive_scalar_zero S A hA s hsS hsR n
  exact hHC.of_iso (((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso
    (inhomIso R A)).symm)

/-- Scalar multiplication on the second factor, fixing the cyclic factor. -/
private def intCyclicProductSecondScalar (A : Type u) [AddCommGroup A] (s : ℤ) :
    Multiplicative (ULift.{u} ℤ) × Multiplicative A →*
      Multiplicative (ULift.{u} ℤ) × Multiplicative A :=
  (MonoidHom.id (Multiplicative (ULift.{u} ℤ))).prodMap
    (AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A))

/-- Restricting the relative shift sequence along a scalar map on the
second factor leaves that sequence unchanged. -/
theorem intCyclicProductShortComplex_res_secondScalar
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] (s : ℤ) :
    (intCyclicProductShortComplex R A).map
      (Rep.resFunctor (intCyclicProductSecondScalar A s)) =
    intCyclicProductShortComplex R A := by
  rfl

/-- Group-chain maps respect a commuting square of representation maps
when the group homomorphism acts on both coefficient objects. -/
theorem groupChainsMap_naturality_of_rep_square
    {R G : Type u} [CommRing R] [Group G] (ψ : G →* G)
    {A B : Rep R G} (uA : A ⟶ Rep.res ψ A)
    (uB : B ⟶ Rep.res ψ B) (f : A ⟶ B)
    (h : uA ≫ (Rep.resFunctor ψ).map f = f ≫ uB) :
    groupHomology.chainsMap ψ uA ≫
      groupHomology.chainsMap (MonoidHom.id G) f =
    groupHomology.chainsMap (MonoidHom.id G) f ≫
      groupHomology.chainsMap ψ uB := by
  rw [← groupHomology.chainsMap_comp, ← groupHomology.chainsMap_comp]
  rw [h]
  apply groupHomology.chainsMap_congr
  · simp
  · rfl

/-- The same commuting representation square gives naturality on actual
group homology. -/
theorem groupHomologyMap_naturality_of_rep_square
    {R G : Type u} [CommRing R] [Group G] (ψ : G →* G)
    {A B : Rep R G} (uA : A ⟶ Rep.res ψ A)
    (uB : B ⟶ Rep.res ψ B) (f : A ⟶ B)
    (h : uA ≫ (Rep.resFunctor ψ).map f = f ≫ uB) (n : ℕ) :
    groupHomology.map ψ uA n ≫
      groupHomology.map (MonoidHom.id G) f n =
    groupHomology.map (MonoidHom.id G) f n ≫
      groupHomology.map ψ uB n := by
  have hc := groupChainsMap_naturality_of_rep_square ψ uA uB f h
  have hh := congrArg (fun q => HomologicalComplex.homologyMap q n) hc
  simpa only [groupHomology, groupHomology.map,
    HomologicalComplex.homologyMap_comp] using hh

/-- Nilpotence propagates through the middle of an exact sequence when the
three self-maps commute with its two maps. -/
theorem iterate_zero_of_exact
    {M N P : Type*} [Zero M] [Zero N] [Zero P]
    (f : M → N) (g : N → P) (u : M → M) (v : N → N) (w : P → P)
    (hex : Function.Exact f g)
    (hf : ∀ x, f (u x) = v (f x))
    (hg : ∀ x, g (v x) = w (g x))
    (hf0 : f 0 = 0) (k l : ℕ)
    (hu : ∀ x, u^[k] x = 0) (hw : ∀ x, w^[l] x = 0) :
    ∀ x, v^[k + l] x = 0 := by
  have hfu (m : ℕ) (x : M) : f (u^[m] x) = v^[m] (f x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', hf, ih,
          Function.iterate_succ_apply']
  have hgw (m : ℕ) (x : N) : g (v^[m] x) = w^[m] (g x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', hg, ih,
          Function.iterate_succ_apply']
  intro x
  have hm : v^[l] x ∈ Set.range f := by
    apply (hex _).mp
    rw [hgw, hw]
  obtain ⟨y, hy⟩ := hm
  rw [Function.iterate_add_apply, ← hy, ← hfu, hu, hf0]

/-- The preceding nilpotence lemma in the exact short-complex language used
by the group-homology long exact sequence. -/
theorem iterate_zero_of_moduleCat_exact
    {R : Type*} [CommRing R] (S : ShortComplex (ModuleCat R))
    (hS : S.Exact) (u : S.X₁ ⟶ S.X₁)
    (v : S.X₂ ⟶ S.X₂) (w : S.X₃ ⟶ S.X₃)
    (huv : u ≫ S.f = S.f ≫ v) (hvw : v ≫ S.g = S.g ≫ w)
    (k l : ℕ)
    (hu : ∀ x : S.X₁, (u.hom : S.X₁ → S.X₁)^[k] x = 0)
    (hw : ∀ x : S.X₃, (w.hom : S.X₃ → S.X₃)^[l] x = 0) :
    ∀ x : S.X₂, (v.hom : S.X₂ → S.X₂)^[k + l] x = 0 := by
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
  apply iterate_zero_of_exact S.f.hom S.g.hom u.hom v.hom w.hom
    hex ?_ ?_ (by simp) k l hu hw
  · intro x
    have h := congrArg (fun q : S.X₁ ⟶ S.X₂ => q.hom x) huv
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] using h
  · intro x
    have h := congrArg (fun q : S.X₂ ⟶ S.X₃ => q.hom x) hvw
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] using h

/-- The second-factor scalar group map acts on the genuine relative group-chain
short complex, compatibly with both the shift and augmentation maps. -/
noncomputable def intCyclicProductSecondScalarChainShortMap
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] (s : ℤ) :
    (intCyclicProductShortComplex R A).map
      (groupHomology.chainsFunctor R
        (Multiplicative (ULift.{u} ℤ) × Multiplicative A)) ⟶
    (intCyclicProductShortComplex R A).map
      (groupHomology.chainsFunctor R
        (Multiplicative (ULift.{u} ℤ) × Multiplicative A)) := by
  let X := intCyclicProductShortComplex R A
  let ψ := intCyclicProductSecondScalar A s
  refine ShortComplex.Hom.mk
    (groupHomology.chainsMap ψ (𝟙 X.X₁))
    (groupHomology.chainsMap ψ (𝟙 X.X₂))
    (groupHomology.chainsMap ψ (𝟙 X.X₃)) ?_ ?_
  · exact groupChainsMap_naturality_of_rep_square ψ
      (𝟙 X.X₁) (𝟙 X.X₂) X.f (by rfl)
  · exact groupChainsMap_naturality_of_rep_square ψ
      (𝟙 X.X₂) (𝟙 X.X₃) X.g (by rfl)

/-- The connecting homomorphism of the relative product sequence commutes
with scalar multiplication on the second group factor. -/
theorem intCyclicProductSecondScalar_delta_naturality
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    let X := intCyclicProductShortComplex R A
    let ψ := intCyclicProductSecondScalar A s
    groupHomology.δ (intCyclicProductShortComplex_shortExact R A)
        (n + 1) n rfl ≫ groupHomology.map ψ (𝟙 X.X₁) n =
      groupHomology.map ψ (𝟙 X.X₃) (n + 1) ≫
        groupHomology.δ (intCyclicProductShortComplex_shortExact R A)
          (n + 1) n rfl := by
  let hX := intCyclicProductShortComplex_shortExact R A
  let hC := groupHomology.map_chainsFunctor_shortExact hX
  change hC.δ (n + 1) n rfl ≫
      HomologicalComplex.homologyMap
        (intCyclicProductSecondScalarChainShortMap R A s).τ₁ n =
    HomologicalComplex.homologyMap
        (intCyclicProductSecondScalarChainShortMap R A s).τ₃ (n + 1) ≫
      hC.δ (n + 1) n rfl
  exact HomologicalComplex.HomologySequence.δ_naturality
    (intCyclicProductSecondScalarChainShortMap R A s)
    hC hC (n + 1) n rfl

/-- The map from the relative regular representation to the trivial
product representation also commutes with a scalar map on the second factor. -/
theorem intCyclicProductSecondScalar_g_naturality
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    let X := intCyclicProductShortComplex R A
    let ψ := intCyclicProductSecondScalar A s
    groupHomology.map (A := X.X₂) (B := X.X₂) ψ (𝟙 X.X₂) n ≫
      groupHomology.map (MonoidHom.id _) X.g n =
    groupHomology.map (MonoidHom.id _) X.g n ≫
      groupHomology.map (A := X.X₃) (B := X.X₃) ψ (𝟙 X.X₃) n := by
  let X := intCyclicProductShortComplex R A
  let ψ := intCyclicProductSecondScalar A s
  exact groupHomologyMap_naturality_of_rep_square ψ
    (𝟙 X.X₂) (𝟙 X.X₃) X.g (by rfl) n

/-- Nilpotence on the two relative regular-representation homology terms
implies nilpotence on the corresponding product-group homology term. -/
theorem intCyclicProductSecondScalar_nilpotent_step
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n k l : ℕ) :
    let X := intCyclicProductShortComplex R A
    let ψ := intCyclicProductSecondScalar A s
    (∀ x : groupHomology X.X₂ (n + 1),
      (groupHomology.map (A := X.X₂) (B := X.X₂) ψ (𝟙 X.X₂)
        (n + 1)).hom^[k] x = 0) →
    (∀ x : groupHomology X.X₁ n,
      (groupHomology.map (A := X.X₁) (B := X.X₁) ψ (𝟙 X.X₁)
        n).hom^[l] x = 0) →
    ∀ x : groupHomology X.X₃ (n + 1),
      (groupHomology.map (A := X.X₃) (B := X.X₃) ψ (𝟙 X.X₃)
        (n + 1)).hom^[k + l] x = 0 := by
  let X := intCyclicProductShortComplex R A
  let ψ := intCyclicProductSecondScalar A s
  let hX := intCyclicProductShortComplex_shortExact R A
  let C := groupHomology.mapShortComplex₃ hX (i := n + 1) (j := n) rfl
  intro h₂ h₁
  have hC : C.Exact := groupHomology.mapShortComplex₃_exact hX rfl
  apply iterate_zero_of_moduleCat_exact C hC
    (groupHomology.map ψ (𝟙 X.X₂) (n + 1))
    (groupHomology.map ψ (𝟙 X.X₃) (n + 1))
    (groupHomology.map ψ (𝟙 X.X₁) n)
  · exact intCyclicProductSecondScalar_g_naturality R A s (n + 1)
  · exact (intCyclicProductSecondScalar_delta_naturality R A s n).symm

/-- The unit basis vector defines a representation map directly from the
second product factor into the restricted cyclic regular representation. -/
noncomputable def intCyclicProductSecondFactorHom
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] :
    Rep.trivial R (Multiplicative A) R ⟶
      Rep.res (MonoidHom.inr (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
        (Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
          (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))) := by
  let C := Multiplicative (ULift.{u} ℤ)
  let p := MonoidHom.fst C (Multiplicative A)
  let i := MonoidHom.inr C (Multiplicative A)
  let P := Rep.res p (Rep.leftRegular R C)
  let v : MonoidAlgebra R C := MonoidAlgebra.single 1 1
  let L : R →ₗ[R] MonoidAlgebra R C :=
    (LinearMap.id : R →ₗ[R] R).smulRight v
  refine Rep.ofHom ⟨L, ?_⟩
  intro a
  apply LinearMap.ext
  intro r
  change r • v = P.ρ (i a) (r • v)
  change r • v = (Rep.leftRegular R C).ρ (p (i a)) (r • v)
  have hp : p (i a) = 1 := rfl
  rw [hp, map_one]
  rfl

/-- The canonical map from the second factor's group homology to the
relative regular-representation group homology. -/
noncomputable def intCyclicProductSecondFactorHomologyMap
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] (n : ℕ) :
    groupHomology (Rep.trivial R (Multiplicative A) R) n ⟶
      groupHomology
        (Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
          (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))) n :=
  groupHomology.map
    (MonoidHom.inr (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
    (intCyclicProductSecondFactorHom R A) n

/-- Projection to the second factor, using augmentation of the cyclic regular
representation, gives a map back from relative homology. -/
noncomputable def intCyclicProductSecondFactorHomologyRetraction
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] (n : ℕ) :
    groupHomology
      (Rep.res (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
        (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))) n ⟶
      groupHomology (Rep.trivial R (Multiplicative A) R) n :=
  groupHomology.map
    (MonoidHom.snd (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
    (intCyclicProductShortComplex R A).g n

/-- The projection and augmentation retract the canonical map from the
second factor on group homology. -/
theorem intCyclicProductSecondFactorHomologyMap_retraction
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] (n : ℕ) :
    intCyclicProductSecondFactorHomologyMap R A n ≫
      intCyclicProductSecondFactorHomologyRetraction R A n = 𝟙 _ := by
  let C := Multiplicative (ULift.{u} ℤ)
  let i := MonoidHom.inr C (Multiplicative A)
  let p := MonoidHom.snd C (Multiplicative A)
  let P := Rep.res (MonoidHom.fst C (Multiplicative A)) (Rep.leftRegular R C)
  let T := Rep.trivial R (Multiplicative A) R
  let F := intCyclicProductSecondFactorHom R A
  let Q : P ⟶ Rep.res p T := (intCyclicProductShortComplex R A).g
  have hpi : p.comp i = MonoidHom.id (Multiplicative A) := by
    ext a
    rfl
  have hFQ : F ≫ (Rep.resFunctor i).map Q = 𝟙 T := by
    ext
    change (intCyclicAugRep R).hom
      ((1 : R) • (MonoidAlgebra.single 1 1 : MonoidAlgebra R C)) = 1
    rw [map_smul]
    simp [intCyclicAugRep]
  change groupHomology.map i F n ≫ groupHomology.map p Q n = 𝟙 _
  rw [← groupHomology.map_comp i p F Q n, hpi]
  change (groupHomology.functor R (Multiplicative A) n).map
    (F ≫ (Rep.resFunctor i).map Q) = 𝟙 _
  rw [hFQ]
  exact (groupHomology.functor R (Multiplicative A) n).map_id T

/-- Scaling the second factor commutes with its inclusion in the product. -/
theorem intCyclicProductSecondScalar_inr
    (A : Type u) [AddCommGroup A] (s : ℤ) :
    (MonoidHom.inr (Multiplicative (ULift.{u} ℤ)) (Multiplicative A)).comp
      (AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A)) =
    (intCyclicProductSecondScalar A s).comp
      (MonoidHom.inr (Multiplicative (ULift.{u} ℤ)) (Multiplicative A)) := by
  apply MonoidHom.ext
  intro a
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical second-factor homology map intertwines integer scalar maps
on the second factor and on the product group. -/
theorem intCyclicProductSecondFactorHomologyMap_natural
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    let e := AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A)
    let ψ := intCyclicProductSecondScalar A s
    let P := Rep.res
      (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
      (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))
    groupHomology.map e (𝟙 (Rep.trivial R (Multiplicative A) R)) n ≫
      intCyclicProductSecondFactorHomologyMap R A n =
    intCyclicProductSecondFactorHomologyMap R A n ≫
      groupHomology.map ψ (𝟙 P) n := by
  let e := AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A)
  let i := MonoidHom.inr (Multiplicative (ULift.{u} ℤ)) (Multiplicative A)
  let ψ := intCyclicProductSecondScalar A s
  let T := Rep.trivial R (Multiplicative A) R
  let P := Rep.res
    (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
    (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))
  let F := intCyclicProductSecondFactorHom R A
  dsimp only [intCyclicProductSecondFactorHomologyMap]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  apply groupHomology.map_congr
  · exact intCyclicProductSecondScalar_inr A s
  · rfl

/-- The middle module of an exact pair is finite when its two neighboring
modules are finite. -/
theorem finite_of_moduleCat_exact
    (R : Type u) [CommRing R]
    (C : ShortComplex (ModuleCat.{u} R)) (hC : C.Exact)
    [Finite C.X₁] [Finite C.X₃] : Finite C.X₂ := by
  classical
  letI : Fintype C.X₁ := Fintype.ofFinite C.X₁
  letI : Fintype C.X₃ := Fintype.ofFinite C.X₃
  let f := (ModuleCat.Hom.hom C.f).toAddMonoidHom
  let g := (ModuleCat.Hom.hom C.g).toAddMonoidHom
  have h : g.ker ≤ f.range := by
    change (ModuleCat.Hom.hom C.g).ker ≤ (ModuleCat.Hom.hom C.f).range
    rw [(ShortComplex.Exact.moduleCat_range_eq_ker hC)]
  letI : Fintype C.X₂ := AddGroup.fintypeOfKerLeRange f g h
  infer_instance

/-- Zeroth homology of a trivial representation has the same finite
underlying type as its finite coefficient ring. -/
theorem finite_groupHomology_trivial_zero
    (R : Type u) [CommRing R] [Finite R]
    (G : Type u) [Group G] :
    Finite (groupHomology (Rep.trivial R G R) 0) := by
  let e := (groupHomology.H0IsoOfIsTrivial (Rep.trivial R G R)).symm
  exact Finite.of_equiv R e.toLinearEquiv.toEquiv

/-- A split injection between isomorphic finite modules is an isomorphism. -/
theorem isIso_of_retraction_and_finite_of_iso
    (R : Type u) [CommRing R] {M N : ModuleCat.{u} R}
    [Finite M] (e : M ≅ N) (f : M ⟶ N) (g : N ⟶ M)
    (h : f ≫ g = 𝟙 M) : IsIso f := by
  have hleft : Function.LeftInverse (ModuleCat.Hom.hom g)
      (ModuleCat.Hom.hom f) := by
    intro x
    have hx := congrArg (fun q : M ⟶ M => q x) h
    exact hx
  have hinj : Function.Injective (ModuleCat.Hom.hom f) := hleft.injective
  have hsurj : Function.Surjective (ModuleCat.Hom.hom f) :=
    hinj.surjective_of_finite e.toLinearEquiv.toEquiv
  letI : Mono f := (ModuleCat.mono_iff_injective f).2 hinj
  letI : Epi f := (ModuleCat.epi_iff_surjective f).2 hsurj
  exact isIso_of_mono_of_epi f

/-- Nilpotence transfers through a natural isomorphism of module endomorphisms. -/
theorem iterate_zero_of_moduleCat_iso
    (R : Type u) [CommRing R] {M N : ModuleCat.{u} R}
    (f : M ⟶ N) [IsIso f] (a : M ⟶ M) (b : N ⟶ N)
    (h : a ≫ f = f ≫ b) (k : ℕ)
    (ha : ∀ x : M, a.hom^[k] x = 0) :
    ∀ y : N, b.hom^[k] y = 0 := by
  have hcomm (x : M) : f.hom (a.hom x) = b.hom (f.hom x) := by
    exact congrArg (fun q : M ⟶ N => q x) h
  have hpow (j : ℕ) (x : M) :
      f.hom (a.hom^[j] x) = b.hom^[j] (f.hom x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', hcomm, ih,
          Function.iterate_succ_apply']
  have hf : Function.Surjective f.hom :=
    (ModuleCat.epi_iff_surjective f).mp (inferInstance : Epi f)
  intro y
  obtain ⟨x, rfl⟩ := hf y
  rw [← hpow k x, ha x, map_zero]

/-- The actual quotient coefficient ring by a nonzero lifted integer is
finite, allowing the finite-coefficient Shapiro comparison above. -/
theorem finite_liftedInteger_quotientRing (s : ℤ) (hs : s ≠ 0) :
    Finite (ULift.{u} ℤ ⧸ Ideal.span {(s : ULift.{u} ℤ)}) := by
  letI : NeZero s := ⟨hs⟩
  let e : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  have h : Ideal.span {s} =
      Ideal.map e.toRingHom (Ideal.span {(s : ULift.{u} ℤ)}) := by
    simp [Ideal.map_span, e]
  exact Finite.of_equiv (ℤ ⧸ Ideal.span {s})
    (Ideal.quotientEquiv (Ideal.span {(s : ULift.{u} ℤ)})
      (Ideal.span {s}) e h).symm.toEquiv

/-- The actual scalar-induced endomorphism on second-factor group homology. -/
noncomputable def intCyclicSecondHomologyScalar
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    groupHomology (Rep.trivial R (Multiplicative A) R) n ⟶
      groupHomology (Rep.trivial R (Multiplicative A) R) n :=
  groupHomology.map
    (AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A))
    (𝟙 (Rep.trivial R (Multiplicative A) R)) n

/-- The actual second-coordinate scalar endomorphism on relative group
homology for a product with an infinite cyclic group. -/
noncomputable def intCyclicRelativeHomologyScalar
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    let P := Rep.res
      (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
      (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ)))
    groupHomology P n ⟶ groupHomology P n :=
  groupHomology.map (intCyclicProductSecondScalar A s)
    (𝟙 (Rep.res
      (MonoidHom.fst (Multiplicative (ULift.{u} ℤ)) (Multiplicative A))
      (Rep.leftRegular R (Multiplicative (ULift.{u} ℤ))))) n

private def nilpotentModuleEnd (R : Type u) [CommRing R]
    {M : ModuleCat.{u} R} (f : M ⟶ M) (k : ℕ) : Prop :=
  ∀ x : M, f.hom^[k] x = 0

set_option backward.isDefEq.respectTransparency false in
theorem intCyclicScalarHomologyEnd_natural
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    intCyclicSecondHomologyScalar R A s n ≫
      intCyclicProductSecondFactorHomologyMap R A n =
    intCyclicProductSecondFactorHomologyMap R A n ≫
      intCyclicRelativeHomologyScalar R A s n := by
  exact intCyclicProductSecondFactorHomologyMap_natural R A s n

/-- The endomorphism on product-group homology that fixes the newly added
cyclic coordinate and scales the second factor. -/
noncomputable def intCyclicProductHomologySecondScalar
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    let X := intCyclicProductShortComplex R A
    groupHomology X.X₃ n ⟶ groupHomology X.X₃ n :=
  let X := intCyclicProductShortComplex R A
  groupHomology.map (intCyclicProductSecondScalar A s) (𝟙 X.X₃) n

set_option backward.isDefEq.respectTransparency false in
theorem intCyclicProductSecondScalar_nilpotent_step_short
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n k l : ℕ)
    (h₂ : nilpotentModuleEnd R (intCyclicRelativeHomologyScalar R A s (n + 1)) k)
    (h₁ : nilpotentModuleEnd R (intCyclicRelativeHomologyScalar R A s n) l) :
    nilpotentModuleEnd R
      (intCyclicProductHomologySecondScalar R A s (n + 1)) (k + l) := by
  exact intCyclicProductSecondScalar_nilpotent_step R A s n k l h₂ h₁

/-- A commuting postcomposition preserves a known nilpotence exponent. -/
theorem iterate_zero_comp_of_commute
    {M : Type*} [Zero M] (f g : M → M) (k : ℕ)
    (hcomm : Function.Commute f g)
    (hf : ∀ x : M, f^[k] x = 0) :
    ∀ x : M, (f ∘ g)^[k] x = 0 := by
  intro x
  rw [hcomm.comp_iterate]
  exact hf _

/-- Scalar multiplication on the new infinite-cyclic coordinate, fixing the
old factor. -/
private def intCyclicProductFirstScalar
    (A : Type u) [AddCommGroup A] (s : ℤ) :
    Multiplicative (ULift.{u} ℤ) × Multiplicative A →*
      Multiplicative (ULift.{u} ℤ) × Multiplicative A :=
  (AddMonoidHom.toMultiplicative
    (zsmulAddGroupHom s : ULift.{u} ℤ →+ ULift.{u} ℤ)).prodMap
    (MonoidHom.id (Multiplicative A))

/-- Scalar multiplication on both coordinates of the product group. -/
private def intCyclicProductFullScalar
    (A : Type u) [AddCommGroup A] (s : ℤ) :
    Multiplicative (ULift.{u} ℤ) × Multiplicative A →*
      Multiplicative (ULift.{u} ℤ) × Multiplicative A :=
  (AddMonoidHom.toMultiplicative
    (zsmulAddGroupHom s : ULift.{u} ℤ →+ ULift.{u} ℤ)).prodMap
    (AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A))

theorem intCyclicProductFullScalar_eq_comp
    (A : Type u) [AddCommGroup A] (s : ℤ) :
    intCyclicProductFullScalar A s =
      (intCyclicProductSecondScalar A s).comp
        (intCyclicProductFirstScalar A s) := by
  apply MonoidHom.ext
  intro x
  cases x
  rfl

theorem intCyclicProductScalars_commute
    (A : Type u) [AddCommGroup A] (s : ℤ) :
    Function.Commute
      (intCyclicProductSecondScalar A s)
      (intCyclicProductFirstScalar A s) := by
  intro x
  rfl

noncomputable def intCyclicProductHomologyFirstScalar
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    let X := intCyclicProductShortComplex R A
    groupHomology X.X₃ n ⟶ groupHomology X.X₃ n :=
  let X := intCyclicProductShortComplex R A
  groupHomology.map (intCyclicProductFirstScalar A s) (𝟙 X.X₃) n

noncomputable def intCyclicProductHomologyFullScalar
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    let X := intCyclicProductShortComplex R A
    groupHomology X.X₃ n ⟶ groupHomology X.X₃ n :=
  let X := intCyclicProductShortComplex R A
  groupHomology.map (intCyclicProductFullScalar A s) (𝟙 X.X₃) n

set_option backward.isDefEq.respectTransparency false in
theorem intCyclicProductHomologyFullScalar_eq_comp
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    intCyclicProductHomologyFullScalar R A s n =
      intCyclicProductHomologyFirstScalar R A s n ≫
        intCyclicProductHomologySecondScalar R A s n := by
  dsimp only [intCyclicProductHomologyFullScalar,
    intCyclicProductHomologyFirstScalar,
    intCyclicProductHomologySecondScalar]
  rw [← groupHomology.map_comp]
  apply groupHomology.map_congr
  · exact intCyclicProductFullScalar_eq_comp A s
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem intCyclicProductHomologyScalars_commute
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n : ℕ) :
    intCyclicProductHomologyFirstScalar R A s n ≫
      intCyclicProductHomologySecondScalar R A s n =
    intCyclicProductHomologySecondScalar R A s n ≫
      intCyclicProductHomologyFirstScalar R A s n := by
  dsimp only [intCyclicProductHomologyFirstScalar,
    intCyclicProductHomologySecondScalar]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  apply groupHomology.map_congr
  · apply MonoidHom.ext
    intro x
    exact intCyclicProductScalars_commute A s x
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- Scaling the old factors nilpotently forces nilpotence for scaling all
factors, since the new-coordinate scalar map commutes with it. -/
theorem intCyclicProductFullScalar_nilpotent_of_second
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n k : ℕ)
    (h : nilpotentModuleEnd R (intCyclicProductHomologySecondScalar R A s n) k) :
    nilpotentModuleEnd R (intCyclicProductHomologyFullScalar R A s n) k := by
  let X := intCyclicProductShortComplex R A
  let f := intCyclicProductHomologySecondScalar R A s n
  let g := intCyclicProductHomologyFirstScalar R A s n
  let fg := intCyclicProductHomologyFullScalar R A s n
  have hcomm : Function.Commute f.hom g.hom := by
    intro x
    have hq := congrArg (fun q : groupHomology X.X₃ n ⟶ groupHomology X.X₃ n => q x)
      (intCyclicProductHomologyScalars_commute R A s n)
    exact hq
  have hfg : (fg.hom : groupHomology X.X₃ n → groupHomology X.X₃ n) =
      f.hom ∘ g.hom := by
    funext x
    exact congrArg (fun q : groupHomology X.X₃ n ⟶ groupHomology X.X₃ n => q x)
      (intCyclicProductHomologyFullScalar_eq_comp R A s n)
  intro x
  rw [hfg]
  exact iterate_zero_comp_of_commute f.hom g.hom k hcomm h x

theorem iso_inv_naturality_of_hom_naturality
    (R : Type u) [CommRing R] {M N : ModuleCat.{u} R}
    (e : M ≅ N) (a : M ⟶ M) (b : N ⟶ N)
    (h : a ≫ e.hom = e.hom ≫ b) :
    b ≫ e.inv = e.inv ≫ a := by
  calc
    b ≫ e.inv = e.inv ≫ (e.hom ≫ b) ≫ e.inv := by simp
    _ = e.inv ≫ (a ≫ e.hom) ≫ e.inv := by rw [h]
    _ = e.inv ≫ a := by simp

/-- The canonical second-factor map is an isomorphism whenever that
degree's second-factor homology is finite. -/
theorem intCyclicProductSecondFactorHomologyMap_isIso_of_homology_finite
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] (n : ℕ)
    [Finite (groupHomology (Rep.trivial R (Multiplicative A) R) n)] :
    IsIso (intCyclicProductSecondFactorHomologyMap R A n) := by
  exact isIso_of_retraction_and_finite_of_iso R
    (intCyclicProductHomologySecondIso R A n).symm
    (intCyclicProductSecondFactorHomologyMap R A n)
    (intCyclicProductSecondFactorHomologyRetraction R A n)
    (intCyclicProductSecondFactorHomologyMap_retraction R A n)

set_option backward.isDefEq.respectTransparency false in
/-- Scalar nilpotence transfers to the relative regular-representation term
for any abelian second factor with finite homology in the given degree. -/
theorem intCyclicRelativeScalar_nilpotent_of_homology_finite
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n k : ℕ)
    [Finite (groupHomology (Rep.trivial R (Multiplicative A) R) n)]
    (h : nilpotentModuleEnd R (intCyclicSecondHomologyScalar R A s n) k) :
    nilpotentModuleEnd R (intCyclicRelativeHomologyScalar R A s n) k := by
  let f := intCyclicProductSecondFactorHomologyMap R A n
  letI : IsIso f :=
    intCyclicProductSecondFactorHomologyMap_isIso_of_homology_finite R A n
  exact iterate_zero_of_moduleCat_iso R f
    (intCyclicSecondHomologyScalar R A s n)
    (intCyclicRelativeHomologyScalar R A s n)
    (intCyclicScalarHomologyEnd_natural R A s n) k h

/-- Positive-degree scalar nilpotence propagates across the product
relative sequence whenever the two needed second-factor homology groups
are finite. -/
theorem intCyclicProductSecondScalar_nilpotent_of_homology_finite
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n k l : ℕ)
    [Finite (groupHomology (Rep.trivial R (Multiplicative A) R) (n + 1))]
    [Finite (groupHomology (Rep.trivial R (Multiplicative A) R) n)]
    (h₂ : nilpotentModuleEnd R (intCyclicSecondHomologyScalar R A s (n + 1)) k)
    (h₁ : nilpotentModuleEnd R (intCyclicSecondHomologyScalar R A s n) l) :
    nilpotentModuleEnd R
      (intCyclicProductHomologySecondScalar R A s (n + 1)) (k + l) := by
  exact intCyclicProductSecondScalar_nilpotent_step_short R A s n k l
    (intCyclicRelativeScalar_nilpotent_of_homology_finite R A s (n + 1) k h₂)
    (intCyclicRelativeScalar_nilpotent_of_homology_finite R A s n l h₁)

/-- A finite local abelian group has finite group homology in every degree
over a finite coefficient ring annihilated by a local scalar. -/
theorem finite_groupHomology_finiteLocal
    (R : Type u) [CommRing R] [Finite R]
    (S : Submonoid ℤ) (A : Type u) [AddCommGroup A] [Fintype A]
    (hA : LocalizationCalculus.IsLocal S A)
    (s : ℤ) (hsS : s ∈ S) (hsR : (s : R) = 0) (n : ℕ) :
    Finite (groupHomology (Rep.trivial R (Multiplicative A) R) n) := by
  cases n with
  | zero => exact finite_groupHomology_trivial_zero R _
  | succ n =>
      letI : Subsingleton
          (groupHomology (Rep.trivial R (Multiplicative A) R) (n + 1)) :=
        ModuleCat.subsingleton_of_isZero
          (isZero_finite_local_groupHomology_positive_scalar_zero
            R S A hA s hsS hsR n)
      infer_instance

/-- Finiteness of every second-factor homology group passes to its product
with one lifted infinite cyclic group. -/
theorem finite_intCyclicProduct_groupHomology_of_second
    (R : Type u) [CommRing R] [Finite R]
    (A : Type u) [AddCommGroup A]
    (hA : ∀ n : ℕ,
      Finite (groupHomology (Rep.trivial R (Multiplicative A) R) n))
    (n : ℕ) :
    Finite (groupHomology
      (Rep.trivial R
        (Multiplicative (ULift.{u} ℤ) × Multiplicative A) R) n) := by
  cases n with
  | zero => exact finite_groupHomology_trivial_zero R _
  | succ n =>
      let X := intCyclicProductShortComplex R A
      let hX := intCyclicProductShortComplex_shortExact R A
      let C := groupHomology.mapShortComplex₃ hX (i := n + 1) (j := n) rfl
      have h₂ : Finite (groupHomology X.X₂ (n + 1)) := by
        let e := (intCyclicProductHomologySecondIso R A (n + 1)).symm
        exact Finite.of_equiv
          (groupHomology (Rep.trivial R (Multiplicative A) R) (n + 1))
          e.toLinearEquiv.toEquiv
      have h₁ : Finite (groupHomology X.X₁ n) := by
        let e := (intCyclicProductHomologySecondIso R A n).symm
        exact Finite.of_equiv
          (groupHomology (Rep.trivial R (Multiplicative A) R) n)
          e.toLinearEquiv.toEquiv
      letI : Finite C.X₁ := h₂
      letI : Finite C.X₃ := h₁
      exact finite_of_moduleCat_exact R C
        (groupHomology.mapShortComplex₃_exact hX rfl)

/-- A finite free tower with an arbitrary abelian group at its base. -/
private def intCyclicTowerOver (H : Type u) [AddCommGroup H] : ℕ → Type u
  | 0 => H
  | n + 1 => ULift.{u} ℤ × intCyclicTowerOver H n

private instance intCyclicTowerOver_addCommGroup
    (H : Type u) [AddCommGroup H] (n : ℕ) :
    AddCommGroup (intCyclicTowerOver H n) := by
  induction n with
  | zero =>
      dsimp [intCyclicTowerOver]
      infer_instance
  | succ n ih =>
      dsimp [intCyclicTowerOver]
      letI := ih
      infer_instance

set_option maxHeartbeats 1000000 in
/-- Finite homology of the base passes through any finite free tower. -/
theorem finite_intCyclicTowerOver_groupHomology
    (R : Type u) [CommRing R] [Finite R]
    (H : Type u) [AddCommGroup H]
    (hH : ∀ n : ℕ,
      Finite (groupHomology (Rep.trivial R (Multiplicative H) R) n))
    (r n : ℕ) :
    Finite (groupHomology
      (Rep.trivial R (Multiplicative (intCyclicTowerOver H r)) R) n) := by
  induction r generalizing n with
  | zero => exact hH n
  | succ r ih =>
      let A := intCyclicTowerOver H r
      have hprod := finite_intCyclicProduct_groupHomology_of_second R A
        (fun j => ih j) n
      let e : groupHomology
          (Rep.trivial R (Multiplicative (intCyclicTowerOver H (r + 1))) R) n ≅
          groupHomology
            (Rep.trivial R (Multiplicative (ULift.{u} ℤ) × Multiplicative A) R) n :=
        groupHomology.mapIso
          (MulEquiv.prodMultiplicative (ULift.{u} ℤ) A)
          (LinearEquiv.refl R R) (by intro g; rfl) n
      exact Finite.of_equiv _ e.symm.toLinearEquiv.toEquiv

/-- The successor of a cyclic tower over `H` respects scalar maps in its
product presentation. -/
theorem intCyclicTowerOverSucc_scalar_square
    (H : Type u) [AddCommGroup H] (r : ℕ) (s : ℤ) :
    let A := intCyclicTowerOver H r
    let e := MulEquiv.prodMultiplicative (ULift.{u} ℤ) A
    (intCyclicProductFullScalar A s).comp e.toMonoidHom =
      e.toMonoidHom.comp
        (AddMonoidHom.toMultiplicative
          (zsmulAddGroupHom s : intCyclicTowerOver H (r + 1) →+
            intCyclicTowerOver H (r + 1))) := by
  apply MonoidHom.ext
  intro x
  rfl

/-- Group homology of a successor cyclic tower over `H` in its product
presentation. -/
noncomputable def intCyclicTowerOverSuccHomologyIso
    (R : Type u) [CommRing R] (H : Type u) [AddCommGroup H] (r n : ℕ) :
    groupHomology
      (Rep.trivial R (Multiplicative (intCyclicTowerOver H (r + 1))) R) n ≅
    groupHomology
      (Rep.trivial R
        (Multiplicative (ULift.{u} ℤ) ×
          Multiplicative (intCyclicTowerOver H r)) R) n :=
  groupHomology.mapIso
    (MulEquiv.prodMultiplicative (ULift.{u} ℤ) (intCyclicTowerOver H r))
    (LinearEquiv.refl R R) (by intro g; rfl) n

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem intCyclicTowerOverSuccHomologyIso_scalar_natural
    (R : Type u) [CommRing R] (H : Type u) [AddCommGroup H]
    (r : ℕ) (s : ℤ) (n : ℕ) :
    intCyclicSecondHomologyScalar R (intCyclicTowerOver H (r + 1)) s n ≫
      (intCyclicTowerOverSuccHomologyIso R H r n).hom =
    (intCyclicTowerOverSuccHomologyIso R H r n).hom ≫
      intCyclicProductHomologyFullScalar R (intCyclicTowerOver H r) s n := by
  simp only [intCyclicSecondHomologyScalar,
    intCyclicProductHomologyFullScalar,
    intCyclicTowerOverSuccHomologyIso, groupHomology.mapIso_hom]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  apply groupHomology.map_congr
  · exact (intCyclicTowerOverSucc_scalar_square H r s).symm
  · rfl

/-- Transfer of scalar nilpotence back from a product presentation to a
successor cyclic tower over `H`. -/
theorem intCyclicTowerOverSuccScalar_nilpotent_of_product
    (R : Type u) [CommRing R] (H : Type u) [AddCommGroup H]
    (r : ℕ) (s : ℤ) (n k : ℕ)
    (h : nilpotentModuleEnd R
      (intCyclicProductHomologyFullScalar R (intCyclicTowerOver H r) s n) k) :
    nilpotentModuleEnd R
      (intCyclicSecondHomologyScalar R (intCyclicTowerOver H (r + 1)) s n) k := by
  let e := intCyclicTowerOverSuccHomologyIso R H r n
  let a := intCyclicSecondHomologyScalar R (intCyclicTowerOver H (r + 1)) s n
  let b := intCyclicProductHomologyFullScalar R (intCyclicTowerOver H r) s n
  have hnat : a ≫ e.hom = e.hom ≫ b :=
    intCyclicTowerOverSuccHomologyIso_scalar_natural R H r s n
  exact iterate_zero_of_moduleCat_iso R e.inv b a
    (iso_inv_naturality_of_hom_naturality R e a b hnat) k h

set_option maxHeartbeats 1000000 in
/-- Positive-degree scalar nilpotence passes from an acyclic, finite-homology
abelian base through every finite free tower. -/
theorem intCyclicTowerOverScalar_nilpotent_positive
    (R : Type u) [CommRing R] [Finite R] (s : ℤ) (hs : (s : R) = 0)
    (H : Type u) [AddCommGroup H]
    (hfin : ∀ n : ℕ,
      Finite (groupHomology (Rep.trivial R (Multiplicative H) R) n))
    (hzero : ∀ n : ℕ,
      IsZero (groupHomology (Rep.trivial R (Multiplicative H) R) (n + 1))) :
    ∀ (r n : ℕ), ∃ k : ℕ,
      nilpotentModuleEnd R
        (intCyclicSecondHomologyScalar R (intCyclicTowerOver H r) s (n + 1)) k := by
  intro r
  induction r with
  | zero =>
      intro n
      have hz : IsZero (groupHomology
          (Rep.trivial R (Multiplicative (intCyclicTowerOver H 0)) R) (n + 1)) :=
        hzero n
      letI : Subsingleton (groupHomology
          (Rep.trivial R (Multiplicative (intCyclicTowerOver H 0)) R) (n + 1)) :=
        ModuleCat.subsingleton_of_isZero hz
      refine ⟨0, ?_⟩
      intro x
      exact Subsingleton.elim x 0
  | succ r ih =>
      intro n
      cases n with
      | zero =>
          let A := intCyclicTowerOver H (r + 1)
          let f := AddMonoidHom.toMultiplicative (zsmulAddGroupHom s : A →+ A)
          have hrep : StableAdams.ArithmeticFractureSquare.Bar.trivialRes R f =
              𝟙 (Rep.trivial R (Multiplicative A) R) := by
            ext
            rfl
          have hzeroMap : intCyclicSecondHomologyScalar R A s 1 = 0 := by
            have h := groupHomology_H1_map_zsmul_zero (R := R) A s hs
            change groupHomology.map f (StableAdams.ArithmeticFractureSquare.Bar.trivialRes R f) 1 = 0 at h
            rw [hrep] at h
            exact h
          refine ⟨1, ?_⟩
          intro x
          change (intCyclicSecondHomologyScalar R A s 1).hom^[1] x = 0
          simp [hzeroMap]
      | succ n =>
          let A := intCyclicTowerOver H r
          letI : Finite (groupHomology
              (Rep.trivial R (Multiplicative A) R) (n + 2)) :=
            finite_intCyclicTowerOver_groupHomology R H hfin r (n + 2)
          letI : Finite (groupHomology
              (Rep.trivial R (Multiplicative A) R) (n + 1)) :=
            finite_intCyclicTowerOver_groupHomology R H hfin r (n + 1)
          obtain ⟨k, hk⟩ := ih (n + 1)
          obtain ⟨l, hl⟩ := ih n
          refine ⟨k + l, ?_⟩
          exact intCyclicTowerOverSuccScalar_nilpotent_of_product R H r s
            (n + 2) (k + l)
            (intCyclicProductFullScalar_nilpotent_of_second R A s (n + 2) (k + l)
              (intCyclicProductSecondScalar_nilpotent_of_homology_finite R A s
                (n + 1) k l hk hl))

/-- Adding any finite number of free cyclic coordinates to a finite local
abelian group preserves positive-degree scalar nilpotence. -/
theorem intCyclicTowerOver_finiteLocal_nilpotent_positive
    (R : Type u) [CommRing R] [Finite R]
    (S : Submonoid ℤ) (H : Type u) [AddCommGroup H] [Fintype H]
    (hH : LocalizationCalculus.IsLocal S H)
    (s : ℤ) (hsS : s ∈ S) (hsR : (s : R) = 0) (r n : ℕ) :
    ∃ k : ℕ,
      nilpotentModuleEnd R
        (intCyclicSecondHomologyScalar R (intCyclicTowerOver H r) s (n + 1)) k := by
  exact intCyclicTowerOverScalar_nilpotent_positive R s hsR H
    (finite_groupHomology_finiteLocal R S H hH s hsS hsR)
    (isZero_finite_local_groupHomology_positive_scalar_zero R S H hH s hsS hsR)
    r n

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.Bar in
/-- Scalar nilpotence on genuine group homology transfers to the supplied
homogeneous-bar complex through the natural comparison. -/
theorem HCMap_nilpotent_of_groupHomology_scalar
    (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    (s : ℤ) (n k : ℕ)
    (h : nilpotentModuleEnd R (intCyclicSecondHomologyScalar R A s n) k) :
    ∀ x : (HC R A).homology n,
      (HomologicalComplex.homologyMap
        (HCMap R (zsmulAddGroupHom s : A →+ A)) n).hom^[k] x = 0 := by
  let f : A →+ A := zsmulAddGroupHom s
  let e := HomologicalComplex.homologyMapIso (inhomIso R A) n
  let a := HomologicalComplex.homologyMap (HCMap R f) n
  let b := intCyclicSecondHomologyScalar R A s n
  let fm := AddMonoidHom.toMultiplicative f
  have hrep : trivialRes R fm = 𝟙 (Rep.trivial R (Multiplicative A) R) := by
    ext
    rfl
  have hnat := congrArg
    (fun φ => HomologicalComplex.homologyMap φ n)
    (inhomIso_naturality (R := R) f)
  simp only [HomologicalComplex.homologyMap_comp] at hnat
  change a ≫ e.hom = e.hom ≫ groupHomology.map fm (trivialRes R fm) n at hnat
  rw [hrep] at hnat
  exact iterate_zero_of_moduleCat_iso R e.inv b a
    (iso_inv_naturality_of_hom_naturality R e a b hnat) k h

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- A finite local torsion base with finitely many free coordinates has
nilpotent scalar action on positive homogeneous-bar homology. -/
theorem intCyclicTowerOver_finiteLocal_HC_nilpotent_positive
    (R : Type u) [CommRing R] [Finite R]
    (S : Submonoid ℤ) (H : Type u) [AddCommGroup H] [Fintype H]
    (hH : LocalizationCalculus.IsLocal S H)
    (s : ℤ) (hsS : s ∈ S) (hsR : (s : R) = 0) (r n : ℕ) :
    ∃ k : ℕ, ∀ x : (HC R (intCyclicTowerOver H r)).homology (n + 1),
      (HomologicalComplex.homologyMap
        (HCMap R (zsmulAddGroupHom s : intCyclicTowerOver H r →+
          intCyclicTowerOver H r)) (n + 1)).hom^[k] x = 0 := by
  obtain ⟨k, hk⟩ := intCyclicTowerOver_finiteLocal_nilpotent_positive
    R S H hH s hsS hsR r n
  exact ⟨k, HCMap_nilpotent_of_groupHomology_scalar R
    (intCyclicTowerOver H r) s (n + 1) k hk⟩

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- An additive equivalence intertwines integer multiplication on the
actual homogeneous-bar complexes. -/
theorem HCMap_zsmul_naturality_addEquiv
    (R : Type u) [CommRing R] {A B : Type u}
    [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (s : ℤ) :
    HCMap R (zsmulAddGroupHom s : A →+ A) ≫ HCMap R e.toAddMonoidHom =
      HCMap R e.toAddMonoidHom ≫ HCMap R (zsmulAddGroupHom s : B →+ B) := by
  rw [← HCMap_comp, ← HCMap_comp]
  congr 1
  ext x
  exact map_zsmul e s x

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- Positive-degree bar scalar nilpotence is invariant under additive
equivalence of the underlying groups. -/
theorem HCMap_zsmul_nilpotent_of_addEquiv
    (R : Type u) [CommRing R] {A B : Type u}
    [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (s : ℤ) (n k : ℕ)
    (h : ∀ x : (HC R A).homology n,
      (HomologicalComplex.homologyMap
        (HCMap R (zsmulAddGroupHom s : A →+ A)) n).hom^[k] x = 0) :
    ∀ y : (HC R B).homology n,
      (HomologicalComplex.homologyMap
        (HCMap R (zsmulAddGroupHom s : B →+ B)) n).hom^[k] y = 0 := by
  let f := HCMap R e.toAddMonoidHom
  letI : IsIso f := isIso_HCMap_of_addEquiv e
  let fH := HomologicalComplex.homologyMap f n
  have hnat := congrArg
    (fun φ => HomologicalComplex.homologyMap φ n)
    (HCMap_zsmul_naturality_addEquiv R e s)
  simp only [HomologicalComplex.homologyMap_comp] at hnat
  exact iterate_zero_of_moduleCat_iso R fH _ _ hnat k h

/-- Split a finite tuple of integers into its first coordinate and tail,
as an additive equivalence of the actual finitely supported function type. -/
private def finFinsuppConsAddEquiv (n : ℕ) :
    (ℤ × (Fin n →₀ ℤ)) ≃+ (Fin (n + 1) →₀ ℤ) where
  toFun p := Finsupp.cons p.1 p.2
  invFun f := (f 0, f.tail)
  left_inv := by
    intro ⟨z, f⟩
    simp only [Finsupp.cons_zero, Finsupp.tail_cons]
  right_inv := by
    intro f
    exact Finsupp.cons_tail f
  map_add' := by
    intro p q
    ext i
    cases i using Fin.cases with
    | zero => simp [Finsupp.cons_zero]
    | succ i => simp [Finsupp.cons_succ]

/-- The lifted integers and integers have the same additive group. -/
private def uliftIntAddEquiv : ULift.{u} ℤ ≃+ ℤ where
  toFun := ULift.down
  invFun := ULift.up
  left_inv := by intro ⟨z⟩; rfl
  right_inv := by intro z; rfl
  map_add' := by intro ⟨x⟩ ⟨y⟩; rfl

/-- Additive equivalence between a group and its universe lift. -/
private def uliftAddEquiv (H : Type) [AddCommGroup H] : ULift.{u} H ≃+ H where
  toFun := ULift.down
  invFun := ULift.up
  left_inv := by intro ⟨h⟩; rfl
  right_inv := by intro h; rfl
  map_add' := by intro ⟨x⟩ ⟨y⟩; rfl

/-- A zero-coordinate free part contributes no additive data. -/
private def finZeroProdAddEquiv (H : Type u) [AddCommGroup H] :
    H ≃+ (Fin 0 →₀ ℤ) × H where
  toFun h := (0, h)
  invFun := Prod.snd
  left_inv := by intro h; rfl
  right_inv := by
    intro ⟨f, h⟩
    have hf : f = 0 := by
      ext i
      exact Fin.elim0 i
    simp [hf]
  map_add' := by intro x y; simp

/-- A cyclic tower over `H` is the standard finite free part paired with
`H`; this is the structural bridge for finitely generated abelian stages. -/
private def intCyclicTowerOverEquivFinsupp
    (H : Type u) [AddCommGroup H] :
    (n : ℕ) → intCyclicTowerOver H n ≃+ (Fin n →₀ ℤ) × H
  | 0 => finZeroProdAddEquiv H
  | n + 1 =>
      (AddEquiv.prodCongr uliftIntAddEquiv (intCyclicTowerOverEquivFinsupp H n)).trans
        ((AddEquiv.prodAssoc).symm.trans
          (AddEquiv.prodCongr (finFinsuppConsAddEquiv n) (AddEquiv.refl H)))

/-- A finite abelian group embedded in an `S`-local abelian group is itself
`S`-local. -/
theorem local_of_embedded_finite
    (S : Submonoid ℤ) (A : Type u) [AddCommGroup A]
    (hA : LocalizationCalculus.IsLocal S A)
    (H : Type u) [AddCommGroup H] [Finite H]
    (i : H →+ A) (hi : Function.Injective i) :
    LocalizationCalculus.IsLocal S H := by
  intro s hs
  have hinj : Function.Injective (fun h : H => s • h) := by
    intro x y hxy
    apply hi
    apply (hA s hs).1
    simpa only [map_zsmul] using congrArg i hxy
  exact hinj.bijective_of_finite

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- Every finitely generated subgroup of a local abelian group has
nilpotent scalar action on its positive-degree homogeneous-bar homology. -/
theorem fgStage_HCMap_nilpotent_positive
    (R : Type u) [CommRing R] [Finite R]
    (S : Submonoid ℤ) (A : Type u) [AddCommGroup A]
    (hA : LocalizationCalculus.IsLocal S A)
    (T : AddSubgroup A) [AddGroup.FG T]
    (s : ℤ) (hsS : s ∈ S) (hsR : (s : R) = 0) (n : ℕ) :
    ∃ k : ℕ, ∀ x : (HC R T).homology (n + 1),
      (HomologicalComplex.homologyMap
        (HCMap R (zsmulAddGroupHom s : T →+ T)) (n + 1)).hom^[k] x = 0 := by
  classical
  obtain ⟨r, ι, hι, p, hp, exp, ⟨ψ⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod T
  letI : Fintype ι := hι
  let H : Type := DirectSum ι (fun i => ZMod (p i ^ exp i))
  letI (i : ι) : NeZero (p i ^ exp i) :=
    ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI (i : ι) : Fintype (ZMod (p i ^ exp i)) := ZMod.fintype _
  letI : Fintype H := Fintype.ofEquiv
    ((i : ι) → ZMod (p i ^ exp i))
    (DirectSum.addEquivProd (fun i : ι => ZMod (p i ^ exp i))).symm.toEquiv
  let HL := ULift.{u} H
  letI : Fintype HL := Fintype.ofEquiv H (Equiv.ulift).symm
  let d : HL ≃+ H := uliftAddEquiv H
  let j : HL →+ A :=
    T.subtype.comp (ψ.symm.toAddMonoidHom.comp
      ((AddMonoidHom.inr (Fin r →₀ ℤ) H).comp d.toAddMonoidHom))
  have hj : Function.Injective j := by
    intro x y hxy
    have ht : ψ.symm (0, d x) = ψ.symm (0, d y) :=
      Subtype.val_injective hxy
    have hpq := ψ.symm.injective ht
    exact d.injective (congrArg Prod.snd hpq)
  have hHL : LocalizationCalculus.IsLocal S HL :=
    local_of_embedded_finite S A hA HL j hj
  let e : T ≃+ (Fin r →₀ ℤ) × HL :=
    ψ.trans (AddEquiv.prodCongr (AddEquiv.refl (Fin r →₀ ℤ)) d.symm)
  let et : T ≃+ intCyclicTowerOver HL r :=
    e.trans (intCyclicTowerOverEquivFinsupp HL r).symm
  obtain ⟨k, hk⟩ := intCyclicTowerOver_finiteLocal_HC_nilpotent_positive
    R S HL hHL s hsS hsR r n
  exact ⟨k, HCMap_zsmul_nilpotent_of_addEquiv R et.symm s (n + 1) k hk⟩

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- Scalar multiplication commutes with a map of additive groups on the
supplied homogeneous-bar chain complexes. -/
theorem HCMap_zsmul_naturality
    (R : Type u) [CommRing R] {A B : Type u}
    [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (s : ℤ) :
    HCMap R (zsmulAddGroupHom s : A →+ A) ≫ HCMap R f =
      HCMap R f ≫ HCMap R (zsmulAddGroupHom s : B →+ B) := by
  rw [← HCMap_comp, ← HCMap_comp]
  congr 1
  ext x
  exact map_zsmul f s x

/-- A nilpotent source endomorphism has zero image through a natural map
whose target endomorphism is injective. -/
theorem map_zero_of_nilpotent_source_and_injective_target
    (R : Type u) [CommRing R] {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (a : M ⟶ M) (b : N ⟶ N)
    (h : a ≫ f = f ≫ b) (k : ℕ)
    (ha : ∀ x : M, a.hom^[k] x = 0)
    (hb : Function.Injective b.hom) : f = 0 := by
  have hcomm (x : M) : f.hom (a.hom x) = b.hom (f.hom x) :=
    congrArg (fun q : M ⟶ N => q x) h
  have hpow (j : ℕ) (x : M) :
      f.hom (a.hom^[j] x) = b.hom^[j] (f.hom x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', hcomm, ih,
          Function.iterate_succ_apply']
  have hbzero (j : ℕ) : b.hom^[j] (0 : N) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', ih, map_zero]
  apply ModuleCat.hom_ext
  ext x
  apply hb.iterate k
  change b.hom^[k] (f.hom x) = b.hom^[k] (0 : N)
  rw [← hpow k x, ha x, map_zero, hbzero]

set_option maxHeartbeats 1000000 in
open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- Over a finite coefficient ring annihilated by a local scalar, every
positive-degree homogeneous-bar homology group of an `S`-local abelian
group vanishes. -/
theorem isZero_HC_positive_of_local_finite_scalar_zero
    (R : Type u) [CommRing R] [Finite R]
    (S : Submonoid ℤ) (A : Type u) [AddCommGroup A]
    (hA : LocalizationCalculus.IsLocal S A)
    (s : ℤ) (hsS : s ∈ S) (hsR : (s : R) = 0) (n : ℕ) :
    IsZero ((HC R A).homology (n + 1)) := by
  classical
  let T : Finset A → AddSubgroup A := fun i => AddSubgroup.closure (i : Set A)
  have hdir : Directed (· ≤ ·) T := by
    intro i j
    refine ⟨i ∪ j, ?_, ?_⟩
    · exact AddSubgroup.closure_mono (by intro a ha; exact Finset.mem_union_left j ha)
    · exact AddSubgroup.closure_mono (by intro a ha; exact Finset.mem_union_right i ha)
  have hcov : ∀ a : A, ∃ i, a ∈ T i := by
    intro a
    refine ⟨{a}, ?_⟩
    exact AddSubgroup.subset_closure (by simp)
  let b := HomologicalComplex.homologyMap
    (HCMap R (zsmulAddGroupHom s : A →+ A)) (n + 1)
  letI : IsIso (HCMap R (zsmulAddGroupHom s : A →+ A)) :=
    isIso_HCMap_zsmul_of_local S A hA s hsS
  letI : IsIso b := inferInstance
  have hbinj : Function.Injective b.hom :=
    (ModuleCat.mono_iff_injective b).1 inferInstance
  have hzero (x : (HC R A).homology (n + 1)) : x = 0 := by
    obtain ⟨i, xi, hxi⟩ := homology_exists_stage R hdir hcov (n + 1) x
    letI : AddGroup.FG (T i) := inferInstance
    obtain ⟨k, hk⟩ := fgStage_HCMap_nilpotent_positive
      R S A hA (T i) s hsS hsR n
    let a := HomologicalComplex.homologyMap
      (HCMap R (zsmulAddGroupHom s : T i →+ T i)) (n + 1)
    let f := HomologicalComplex.homologyMap (stage R T i) (n + 1)
    have hnat := congrArg
      (fun φ => HomologicalComplex.homologyMap φ (n + 1))
      (HCMap_zsmul_naturality R (T i).subtype s)
    simp only [HomologicalComplex.homologyMap_comp] at hnat
    change a ≫ f = f ≫ b at hnat
    have hf : f = 0 :=
      map_zero_of_nilpotent_source_and_injective_target R f a b hnat k hk hbinj
    calc
      x = f xi := hxi.symm
      _ = 0 := by rw [hf]; rfl
  letI : Subsingleton ((HC R A).homology (n + 1)) :=
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- The supplied homogeneous-bar `K(A,1)` has positive-degree acyclicity
over the actual quotient of lifted integers by any nonzero local scalar. -/
theorem isZero_HC_quotientRing_positive_of_local
    (S : Submonoid ℤ) (A : Type u) [AddCommGroup A]
    (hA : LocalizationCalculus.IsLocal S A)
    (s : ℤ) (hsS : s ∈ S) (hs : s ≠ 0) (n : ℕ) :
    let Q := ULift.{u} ℤ ⧸ Ideal.span {(s : ULift.{u} ℤ)}
    IsZero ((HC Q A).homology (n + 1)) := by
  let Q := ULift.{u} ℤ ⧸ Ideal.span {(s : ULift.{u} ℤ)}
  letI : Finite Q := finite_liftedInteger_quotientRing s hs
  have hsQ : (s : Q) = 0 := intCast_eq_zero_quotientRing s
  exact isZero_HC_positive_of_local_finite_scalar_zero Q S A hA s hsS hsQ n

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains in
/-- Positive quotient-ring singular homology of the supplied `K(A,1)`
vanishes for a local abelian group and a nonzero local scalar. -/
theorem isZero_K1_quotientRing_positive_of_local
    (S : Submonoid ℤ) (A : Type u) [AddCommGroup A]
    (hA : LocalizationCalculus.IsLocal S A)
    (s : ℤ) (hsS : s ∈ S) (hs : s ≠ 0) (n : ℕ) :
    let Q := ULift.{u} ℤ ⧸ Ideal.span {(s : ULift.{u} ℤ)}
    IsZero (((singularHomologyFunctor (ModuleCat.{u} Q) (n + 1)).obj
      (ModuleCat.of Q Q)).obj
        (TopCat.of (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A))) := by
  let Q := ULift.{u} ℤ ⧸ Ideal.span {(s : ULift.{u} ℤ)}
  let C := StableAdams.ArithmeticFractureSquare.HomogeneousBarChains.HC Q A
  have hC : IsZero (C.homology (n + 1)) :=
    isZero_HC_quotientRing_positive_of_local S A hA s hsS hs n
  exact hC.of_iso (singHomIso Q A (n + 1)).symm

/-- The actual bar `K(A,1)` of an `S`-local abelian group has `S`-local
integral homology in every positive degree when `0 ∉ S`. -/
theorem local_K1_homology_of_local_nonzero
    (S : Submonoid ℤ) (hzero : (0 : ℤ) ∉ S)
    (A : Type u) [AddCommGroup A]
    (hA : LocalizationCalculus.IsLocal S A) :
    ∀ n : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A) (n + 1)) := by
  haveI : PathConnectedSpace (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A) := inferInstance
  apply (local_integral_iff_quotientRing_acyclic S hzero
    (TopCat.of (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A))).2
  intro s hsS n
  have hs : s ≠ 0 := by
    intro heq
    exact hzero (heq ▸ hsS)
  exact isZero_K1_quotientRing_positive_of_local S A hA s hsS hs n

/-- Every positive integral homology group of the supplied `K(A,1)` is
`S`-local when its abelian homotopy group `A` is `S`-local. -/
theorem local_K1_homology_of_local_all
    (S : Submonoid ℤ) (A : Type u) [AddCommGroup A]
    (hA : LocalizationCalculus.IsLocal S A) :
    ∀ n : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A) (n + 1)) := by
  by_cases hzero : (0 : ℤ) ∈ S
  · haveI : Subsingleton A := by
      constructor
      intro x y
      apply (hA 0 hzero).1
      simp
    intro n
    exact local_K1_homology_of_subsingleton S A n
  · exact local_K1_homology_of_local_nonzero S hzero A hA

/-- Every higher Eilenberg–Mac Lane model of a local abelian group has
`S`-local integral homology in all positive degrees. -/
theorem local_KA_homology_of_local_all
    (S : Submonoid ℤ) (A : Type u) [AddCommGroup A]
    (hA : LocalizationCalculus.IsLocal S A) :
    ∀ m j : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.HigherEM.KA A m) (j + 1)) := by
  by_cases hzero : (0 : ℤ) ∈ S
  · haveI : Subsingleton A := ⟨by
      intro a b
      apply (hA 0 hzero).1
      simp⟩
    intro m j
    exact local_KA_homology_of_subsingleton S A m j
  · intro m
    induction m with
    | zero =>
        apply local_KA_homology_of_local_KLower S hzero A 0
        intro j
        change LocalizationCalculus.IsLocal S
          (IntegralHomology (StableAdams.ArithmeticFractureSquare.HomogeneousBar.K A) (j + 1))
        exact local_K1_homology_of_local_all S A hA j
    | succ k ih =>
        apply local_KA_homology_of_local_KLower S hzero A (k + 1)
        intro j
        change LocalizationCalculus.IsLocal S
          (IntegralHomology (StableAdams.ArithmeticFractureSquare.HigherEM.KA A k) (j + 1))
        exact ih j

/-- `Reverse` for every simply connected pointed CW-type space, using the
actual Postnikov fibres and higher Eilenberg–Mac Lane homology. -/
theorem reverse_of_local_homotopy
    (S : Submonoid ℤ) (X : Type u) [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X)
    (hX : Telescope.HasPointedCWType X x)
    (hπ : SphereDegree.IsSLocalHigh S x) :
    ∀ n : ℕ, LocalizationCalculus.IsLocal S (IntegralHomology X (n + 1)) := by
  have hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a := by
    intro a b
    have hπ1 : Subsingleton (HomotopyGroup (Fin 1) X x) :=
      low_homotopy_trivial x 1 (by omega)
    exact Subsingleton.elim _ _
  have hStage : ∀ k j : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) (j + 1)) := by
    intro k
    induction k with
    | zero => exact fun j => local_postnikov_one x hX hab S j
    | succ k ih =>
        intro j
        have hB (a : ℕ) (ha : 0 < a) : LocalizationCalculus.IsLocal S
            (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) a) := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
          exact ih t
        have hK (b : ℕ) (hb : 0 < b) : LocalizationCalculus.IsLocal S
            (IntegralHomology
              (StableAdams.ArithmeticFractureSquare.HigherEM.KA
                (Additive (HomotopyGroup (Fin (k + 2)) X x)) k) b) := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          exact local_KA_homology_of_local_all S
            (Additive (HomotopyGroup (Fin (k + 2)) X x))
            (homotopy_local_of_isSLocalHigh S X x hπ k) k t
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
          local_postnikov_stage_of_local_fibre x hX hab S k hB hK j
  intro n
  exact (local_homology_postnikov_iff x hX hab S n (n + 1) (by omega)).2
    (hStage n n)

/-- Locality of the first `k` higher homotopy groups makes all positive
integral homology of the corresponding Postnikov stage local. -/
theorem local_postnikov_stage_of_local_lower_pi
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) (hX : Telescope.HasPointedCWType X x)
    (hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (S : Submonoid ℤ) (k : ℕ)
    (hlow : ∀ j < k, LocalizationCalculus.IsLocal S
      (Additive (HomotopyGroup (Fin (j + 2)) X x)))
    (n : ℕ) :
    LocalizationCalculus.IsLocal S
      (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) (n + 1)) := by
  revert hlow n
  induction k with
  | zero =>
      intro hlow n
      exact local_postnikov_one x hX hab S n
  | succ k ih =>
      intro hlow n
      have hB (a : ℕ) (ha : 0 < a) : LocalizationCalculus.IsLocal S
          (IntegralHomology (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) a) := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        exact ih (fun j hj => hlow j (by omega)) t
      have hK (b : ℕ) (hb : 0 < b) : LocalizationCalculus.IsLocal S
          (IntegralHomology
            (StableAdams.ArithmeticFractureSquare.HigherEM.KA
              (Additive (HomotopyGroup (Fin (k + 2)) X x)) k) b) := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        exact local_KA_homology_of_local_all S
          (Additive (HomotopyGroup (Fin (k + 2)) X x))
          (hlow k (by omega)) k t
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
        local_postnikov_stage_of_local_fibre x hX hab S k hB hK n

/-- Local positive integral homology forces locality of the next higher
homotopy group once all lower higher homotopy groups are local. -/
theorem local_high_homotopy_of_local_lower
    (S : Submonoid ℤ) (X : Type u) [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X)
    (hX : Telescope.HasPointedCWType X x) (k : ℕ)
    (hlow : ∀ j < k, LocalizationCalculus.IsLocal S
      (Additive (HomotopyGroup (Fin (j + 2)) X x)))
    (hH : ∀ n : ℕ, LocalizationCalculus.IsLocal S
      (IntegralHomology X (n + 1))) :
    LocalizationCalculus.IsLocal S
      (Additive (HomotopyGroup (Fin (k + 2)) X x)) := by
  have hab : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a := by
    intro a b
    have hπ1 : Subsingleton (HomotopyGroup (Fin 1) X x) :=
      low_homotopy_trivial x 1 (by omega)
    exact Subsingleton.elim _ _
  have hStage (n : ℕ) : LocalizationCalculus.IsLocal S
      (IntegralHomology
        (StableAdams.ArithmeticFractureSquare.PostnikovTower.P hX hab (k + 1)) (n + 1)) :=
    local_postnikov_stage_of_local_lower_pi x hX hab S k hlow n
  exact local_high_homotopy_of_stage x hX hab S k
    (by simpa only [Nat.add_assoc] using hH (k + 2))
    (by simpa only [Nat.add_assoc] using hStage (k + 2))
    (by simpa only [Nat.add_assoc] using hH (k + 1))
    (by simpa only [Nat.add_assoc] using hStage (k + 1))

/-- `Forward` for every simply connected pointed CW-type space. -/
theorem forward_of_local_homology
    (S : Submonoid ℤ) (X : Type u) [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X)
    (hX : Telescope.HasPointedCWType X x)
    (hH : ∀ n : ℕ, LocalizationCalculus.IsLocal S (IntegralHomology X (n + 1))) :
    SphereDegree.IsSLocalHigh S x := by
  have hπlocal : ∀ k : ℕ, LocalizationCalculus.IsLocal S
      (Additive (HomotopyGroup (Fin (k + 2)) X x)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        exact local_high_homotopy_of_local_lower S X x hX k
          (fun j hj => ih j hj) hH
  intro s hs k
  exact (Additive.toMul.bijective.comp (hπlocal k s hs)).comp
    Additive.ofMul.bijective


end ForwardProof

theorem forward : Forward.{u} := by
  intro S X _ _ x hX hH
  exact ForwardProof.forward_of_local_homology S X x hX hH

theorem reverse : Reverse.{u} := by
  intro S X _ _ x hX hπ
  exact ForwardProof.reverse_of_local_homotopy S X x hX hπ

end StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment
