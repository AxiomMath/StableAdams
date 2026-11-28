module

public import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisConnecting
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegreeRestriction
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.Cohomology.LocalLifting
import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisExactness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher sheaf cohomology classes vanish locally

For a flasque coresolution `F → R^•`, every class in
`H^{n+1}(R^•(U))` dies on a neighbourhood of each point of `U` (local exactness of `R^•`). Transported along
`extSecEquiv`, every class in `Ext^{n+1}(ℤ_U, F)` restricts to zero near each point.

* `secH_locally_zero`, **`ext_locally_zero`**;
* unconditional forms via Mathlib injective resolutions: `injRes`, `injη`, `injη_d`, `mono_injη`, `injη_exact`,
  `injRes_exact`, `injRes_flasque`, **`ext_locally_zero'`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

section locVanish

variable {X : TopCat.{u}} {R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ}
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)

include hex in
/-- **Section cohomology classes of an exact complex vanish locally.** -/
theorem secH_locally_zero (U : Opens X) (n : ℕ) (c : secH R U (n + 1)) (p : X) (hp : p ∈ U) :
    ∃ (W : Opens X) (hWU : W ≤ U), p ∈ W ∧ secHRes R (homOfLE hWU) n c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨W, hWU, hpW, t, ht⟩ := locally_exact_of_exact _ (hex n) U z.1 z.2 p hp
    refine ⟨W, hWU, hpW, ?_⟩
    change (QuotientAddGroup.mk (secCocycRes R (homOfLE hWU) (n + 1) z) : secH R W (n + 1)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨t, ht⟩

variable {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (η : F ⟶ R.X 0)
  (wη : η ≫ R.d 0 1 = 0) (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) (R.X p))

include hfl η wη hη hex₀ hex in
/-- **Higher sheaf cohomology classes vanish locally**: every `c ∈ Ext^{n+1}(ℤ_U, F)` restricts to zero on a
neighbourhood of each point of `U`. -/
theorem ext_locally_zero (U : Opens X) (n : ℕ) (c : Ext.{u} (freeOpen U) F (n + 1)) (p : X) (hp : p ∈ U) :
    ∃ (W : Opens X) (hWU : W ≤ U), p ∈ W ∧ extRes hWU c = 0 := by
  obtain ⟨W, hWU, hpW, hW⟩ := secH_locally_zero hex U n (extSecEquiv hfl η wη hη hex₀ hex U n c) p hp
  refine ⟨W, hWU, hpW, (extSecEquiv hfl η wη hη hex₀ hex W n).injective ?_⟩
  rw [extSecEquiv_natural, hW, map_zero]

end locVanish

section uncond

/-! Every abelian sheaf has a flasque coresolution: Mathlib's injective resolution (sheaf categories have enough
injectives), whose terms are flasque by `isFlasque_of_injective`. -/

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- The chosen injective resolution of an abelian sheaf. -/
abbrev injRes : InjectiveResolution F := injectiveResolution F

/-- The coaugmentation `F ⟶ I⁰`. -/
def injη : F ⟶ (injRes F).cocomplex.X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ (injRes F).ι.f 0

lemma injη_d : injη F ≫ (injRes F).cocomplex.d 0 1 = 0 := by
  rw [injη, Category.assoc, InjectiveResolution.ι_f_zero_comp_complex_d, comp_zero]

instance mono_injη : Mono (injη F) := by
  rw [injη]; exact mono_comp _ _

lemma injη_exact : (ShortComplex.mk (injη F) ((injRes F).cocomplex.d 0 1) (injη_d F)).Exact := by
  refine ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit (injRes F).isLimitKernelFork ?_)
  refine Fork.ext (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F) ?_
  change _ ≫ ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ (injRes F).ι.f 0) = (injRes F).ι.f 0
  rw [Iso.hom_inv_id_assoc]

lemma injRes_exact (n : ℕ) : (ShortComplex.mk ((injRes F).cocomplex.d n (n + 1)) ((injRes F).cocomplex.d (n + 1) (n + 2))
    (HomologicalComplex.d_comp_d _ _ _ _)).Exact := (injRes F).exact_succ n

lemma injRes_flasque (p : ℕ) : TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) ((injRes F).cocomplex.X p) :=
  isFlasque_of_injective _

/-- **Higher sheaf cohomology classes vanish locally** (unconditional): every `c ∈ Ext^{n+1}(ℤ_U, F)` restricts to
zero on a neighbourhood of each point of `U`. -/
theorem ext_locally_zero' (U : Opens X) (n : ℕ) (c : Ext.{u} (freeOpen U) F (n + 1)) (p : X) (hp : p ∈ U) :
    ∃ (W : Opens X) (hWU : W ≤ U), p ∈ W ∧ extRes hWU c = 0 :=
  ext_locally_zero (injRes_exact F) (injη F) (injη_d F) (mono_injη F) (injη_exact F) (injRes_flasque F) U n c p hp

end uncond

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
