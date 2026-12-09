module

public import StableAdams.Topology.Sheaves.SingularCohomology.CochainResolution
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Hom(ℤ_U, R^•)` is the complex of sections `R^•(U)`

For a cochain complex `R` of abelian sheaves on a space and an
open `U`, the isomorphisms `secEquiv U : (ℤ_U ⟶ F) ≃+ F(U)` identify the cohomology `cohH R ℤ_U` of
`Hom(ℤ_U, R^•)` with the cohomology of the complex of abelian groups `R^•(U)`.

* `secCocyc`, `secCobound`, `secH`: the cohomology of sections;
* **`cohEquivSecH`**;
* **`singExtSecEquiv`**: `Ext^n(ℤ_U, zSheaf0) ≃+ Hⁿ(Q^•(U))` for the singular cochain sheaves.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}} (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)
  (U : Opens X)

/-- Cocycles of the complex of sections `R^•(U)` in degree `m`. -/
def secCocyc (m : ℕ) : AddSubgroup ((R.X m).obj.obj (op U)) :=
  ((R.d m (m + 1)).hom.app (op U)).hom.ker

/-- Coboundaries of `R^•(U)` in degree `m + 1`. -/
def secCobound (m : ℕ) : AddSubgroup ((R.X (m + 1)).obj.obj (op U)) :=
  ((R.d m (m + 1)).hom.app (op U)).hom.range

/-- **The cohomology of sections** `Hᵐ(R^•(U))`: `H⁰ = Z⁰`, `H^{n+1} = Z^{n+1} / B^{n+1}`. -/
def secH : ℕ → Type u
  | 0 => secCocyc R U 0
  | n + 1 => secCocyc R U (n + 1) ⧸ (secCobound R U n).addSubgroupOf (secCocyc R U (n + 1))

instance : (n : ℕ) → AddCommGroup (secH R U n)
  | 0 => inferInstanceAs (AddCommGroup (secCocyc R U 0))
  | n + 1 => inferInstanceAs (AddCommGroup (secCocyc R U (n + 1) ⧸ _))

lemma secEquiv_d (m : ℕ) (a : freeOpen U ⟶ R.X m) :
    secEquiv U (R.X (m + 1)) (a ≫ R.d m (m + 1)) = (R.d m (m + 1)).hom.app (op U) (secEquiv U (R.X m) a) :=
  secEquiv_comp U _ a

lemma map_cocyc (m : ℕ) :
    (CoResolution.cocyc R (freeOpen U) m).map (secEquiv U (R.X m)).toAddMonoidHom = secCocyc R U m := by
  ext x
  simp only [AddSubgroup.mem_map, CoResolution.cocyc, AddMonoidHom.mem_ker, secCocyc,
    AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨a, ha, rfl⟩
    change a ≫ R.d m (m + 1) = 0 at ha
    change (R.d m (m + 1)).hom.app (op U) (secEquiv U (R.X m) a) = 0
    rw [← secEquiv_d, ha, map_zero]
  · intro hx
    refine ⟨(secEquiv U (R.X m)).symm x, ?_, AddEquiv.apply_symm_apply _ _⟩
    change (secEquiv U (R.X m)).symm x ≫ R.d m (m + 1) = 0
    apply (secEquiv U (R.X (m + 1))).injective
    rw [secEquiv_d, AddEquiv.apply_symm_apply, map_zero]
    exact hx

/-- Cocycles of `Hom(ℤ_U, R^•)` are cocycles of `R^•(U)`. -/
def cocycSecEquiv (m : ℕ) : CoResolution.cocyc R (freeOpen U) m ≃+ secCocyc R U m :=
  ((secEquiv U (R.X m)).addSubgroupMap _).trans (AddEquiv.addSubgroupCongr (map_cocyc R U m))

lemma cocycSecEquiv_apply (m : ℕ) (a : CoResolution.cocyc R (freeOpen U) m) :
    (cocycSecEquiv R U m a).1 = secEquiv U (R.X m) a.1 := rfl

lemma map_cobound (n : ℕ) :
    ((CoResolution.cobound R (freeOpen U) n).addSubgroupOf (CoResolution.cocyc R (freeOpen U) (n + 1))).map
        (cocycSecEquiv R U (n + 1)).toAddMonoidHom =
      (secCobound R U n).addSubgroupOf (secCocyc R U (n + 1)) := by
  ext ⟨x, hx⟩
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, CoResolution.cobound, secCobound,
    AddMonoidHom.mem_range, AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨g, hg⟩, he⟩
    have h1 : secEquiv U (R.X (n + 1)) a = x := by
      have := congrArg Subtype.val he
      rwa [cocycSecEquiv_apply] at this
    change g ≫ R.d n (n + 1) = a at hg
    refine ⟨secEquiv U (R.X n) g, ?_⟩
    change (R.d n (n + 1)).hom.app (op U) (secEquiv U (R.X n) g) = x
    rw [← secEquiv_d, hg, h1]
  · rintro ⟨y, hy⟩
    refine ⟨(cocycSecEquiv R U (n + 1)).symm ⟨x, hx⟩, ⟨(secEquiv U (R.X n)).symm y, ?_⟩,
      AddEquiv.apply_symm_apply _ _⟩
    change (secEquiv U (R.X n)).symm y ≫ R.d n (n + 1) = ((cocycSecEquiv R U (n + 1)).symm ⟨x, hx⟩).1
    apply (secEquiv U (R.X (n + 1))).injective
    rw [secEquiv_d, AddEquiv.apply_symm_apply]
    have := cocycSecEquiv_apply R U (n + 1) ((cocycSecEquiv R U (n + 1)).symm ⟨x, hx⟩)
    rw [AddEquiv.apply_symm_apply] at this
    rw [← this]
    exact hy

/-- **`Hom(ℤ_U, R^•)` computes the cohomology of sections** `R^•(U)`. -/
def cohEquivSecH : (n : ℕ) → CoResolution.cohH R (freeOpen U) n ≃+ secH R U n
  | 0 => cocycSecEquiv R U 0
  | n + 1 => QuotientAddGroup.congr _ _ (cocycSecEquiv R U (n + 1)) (map_cobound R U n)

section sing

variable (k : Type u) [Field k] (hX : OpensParaNormal X)
  (hloc : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)

include hloc in
/-- **Sheaf cohomology of the singular 0-cocycle sheaf is the cohomology of `Q^•(U)`**, in every degree. -/
def singExtSecEquiv : (n : ℕ) → Ext.{u} (freeOpen U) (zSheaf0 k hX) n ≃+ secH (qCx k hX) U n
  | 0 => (singExtEquivZero k hX hloc U).symm.trans (cohEquivSecH (qCx k hX) U 0)
  | n + 1 => (singExtEquivSucc k hX hloc U n).symm.trans (cohEquivSecH (qCx k hX) U (n + 1))

end sing

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
