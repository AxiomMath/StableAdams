module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Union
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite integral homology of mono-leg pushouts and finite subcomplex unions (any universe)

For a commutative ring `Λ` and simplicial sets in `SSet.{u}`, `FinH Λ K` means that every simplicial
homology module `H_n(K; Λ)` (Mathlib `SSet.homology`, coefficients `Λ`) is finitely generated:

* **`fg_singH_real_iff`**: `H_n(|K|)` (`SerreSS.singH`, normalized singular chains of the realization) is
  finitely generated iff `H_n(K)` is — by the comparison `fg_singH_iff_mathlibH` and the
  realization unit `K ⟶ Sing |K|`, an isomorphism on homology (`isIso_homologyMap_unit`);
* **`finH_pushout`**: for a pushout square `X₁ —t→ X₂`, `X₁ —l→ X₃` with `t` mono, `FinH X₁`, `FinH X₂`,
  `FinH X₃` imply `FinH X₄` — the actual Mayer–Vietoris short exact sequence of chains
  (`SSet.shortExact_mayerVietorisShortComplex`) and its homology sequence, with degree `0` handled by
  surjectivity of `H_0(X₂) ⊕ H_0(X₃) → H_0(X₄)` (`fg_homology_X₃`);
* **`finH_biSup`**: a nonempty finite union of subcomplexes has finite homology when every nonempty
  finite intersection does (induction on the index set through `finH_pushout` of `A ⊓ B ↪ A, B`).
-/

open CategoryTheory Limits StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration StableAdams.ArithmeticFractureSquare.SerreSS

noncomputable section

universe u

namespace StableAdams.RetractiveQuotientConnectivity

variable (Λ : Type u) [CommRing Λ]

/-- Finitely generated simplicial homology in every degree. -/
def FinH (K : SSet.{u}) : Prop := ∀ n : ℕ, FGM (K.homology (ModuleCat.of Λ Λ) n)

/-- **Singular homology of the realization is finitely generated iff simplicial homology is.** -/
theorem fg_singH_real_iff (K : SSet.{u}) (n : ℕ) :
    AddGroup.FG (singH Λ (TopCat.of (SSet.toTop.obj K)) n) ↔
      FGM (K.homology (ModuleCat.of Λ Λ) n) := by
  rw [fg_singH_iff_mathlibH]
  have := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit Λ K n
  exact ⟨fun h => fgm_of_iso (asIso (SSet.homologyMap (sSetTopAdj.unit.app K) _ n)).symm h,
    fun h => fgm_of_iso (asIso (SSet.homologyMap (sSetTopAdj.unit.app K) _ n)) h⟩

theorem moduleFinite_singH_real_iff (K : SSet.{u}) (n : ℕ) :
    Module.Finite ℤ (singH Λ (TopCat.of (SSet.toTop.obj K)) n) ↔
      FGM (K.homology (ModuleCat.of Λ Λ) n) :=
  Module.Finite.iff_addGroup_fg.trans (fg_singH_real_iff Λ K n)

variable {Λ}

theorem finH_of_iso {K L : SSet.{u}} (e : K ≅ L) (h : FinH Λ K) : FinH Λ L := fun n =>
  fgm_of_iso ((SSet.homologyFunctor (ModuleCat.of Λ Λ) n).mapIso e) (h n)

/-- The split short exact sequence `C₂ → C₂ ⊞ C₃ → C₃`. -/
theorem fg_homology_biprod (C₂ C₃ : ChainComplex (ModuleCat.{u} Λ) ℕ) (n : ℕ)
    (h₂ : FGM (C₂.homology n)) (h₃ : FGM (C₃.homology n)) : FGM ((C₂ ⊞ C₃).homology n) := by
  let S : ShortComplex (ChainComplex (ModuleCat.{u} Λ) ℕ) :=
    ShortComplex.mk (biprod.inl : C₂ ⟶ C₂ ⊞ C₃) biprod.snd (by simp)
  let sp : S.Splitting :=
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }
  exact fg_homology_X₂ sp.shortExact n h₂ h₃

/-- **Mayer–Vietoris for a pushout along a mono.** -/
theorem finH_pushout {X₁ X₂ X₃ X₄ : SSet.{u}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄}
    {b : X₃ ⟶ X₄} (sq : IsPushout t l r b) [Mono t] (h₁ : FinH Λ X₁) (h₂ : FinH Λ X₂)
    (h₃ : FinH Λ X₃) : FinH Λ X₄ := by
  intro n
  have hS := SSet.shortExact_mayerVietorisShortComplex (ModuleCat.of Λ Λ) sq
  exact fg_homology_X₃ hS n (fg_homology_biprod _ _ n (h₂ n) (h₃ n)) fun m _ => h₁ m

/-- The union step. -/
theorem finH_sup {K : SSet.{u}} (A B : K.Subcomplex) (hi : FinH Λ (A ⊓ B : K.Subcomplex))
    (hA : FinH Λ A) (hB : FinH Λ B) : FinH Λ (A ⊔ B : K.Subcomplex) := by
  have sq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  exact finH_pushout sq.isPushout hi hA hB

theorem finH_congr {K : SSet.{u}} {A B : K.Subcomplex} (h : A = B) (hA : FinH Λ A) :
    FinH Λ B := by
  subst h; exact hA

/-- **Finite unions.** -/
theorem finH_biSup {K : SSet.{u}} {ι : Type*} [DecidableEq ι] {P : Finset ι} (hP : P.Nonempty) :
    ∀ A : ι → K.Subcomplex,
      (∀ T ⊆ P, T.Nonempty → FinH Λ (⨅ i ∈ T, A i : K.Subcomplex)) →
      FinH Λ (⨆ i ∈ P, A i : K.Subcomplex) := by
  refine Finset.Nonempty.cons_induction (motive := fun P _ => ∀ A : ι → K.Subcomplex,
      (∀ T ⊆ P, T.Nonempty → FinH Λ (⨅ i ∈ T, A i : K.Subcomplex)) →
      FinH Λ (⨆ i ∈ P, A i : K.Subcomplex)) ?_ ?_ hP
  · intro a A hT
    refine finH_congr ?_ (finH_congr (Finset.iInf_singleton a A)
      (hT {a} subset_rfl (Finset.singleton_nonempty a)))
    exact (Finset.iSup_singleton a A).symm
  · intro t P ht hP ih A hT
    have hUA : (⨆ i ∈ Finset.cons t P ht, A i) = A t ⊔ ⨆ i ∈ P, A i := by
      rw [Finset.cons_eq_insert]; exact Finset.iSup_insert t P A
    have hsub : P ⊆ Finset.cons t P ht := Finset.subset_cons ht
    have hP' : FinH Λ (⨆ i ∈ P, A i : K.Subcomplex) :=
      ih A fun T hTP hne => hT T (hTP.trans hsub) hne
    have ht' : FinH Λ (A t) :=
      finH_congr (Finset.iInf_singleton t A)
        (hT {t} (Finset.singleton_subset_iff.2 (Finset.mem_cons_self t P)) (Finset.singleton_nonempty t))
    have hi : FinH Λ (A t ⊓ ⨆ i ∈ P, A i : K.Subcomplex) := by
      refine finH_congr (StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.inf_biSup_eq (A t) A P).symm ?_
      refine ih (fun i => A t ⊓ A i) ?_
      intro T hTP hne
      have hsub' : insert t T ⊆ Finset.cons t P ht := by
        rw [Finset.cons_eq_insert]; exact Finset.insert_subset_insert t hTP
      refine finH_congr ?_ (hT (insert t T) hsub' (Finset.insert_nonempty t T))
      rw [Finset.iInf_insert, StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.biInf_inf_const _ _ hne]
    exact finH_congr hUA.symm (finH_sup (A t) _ hi ht' hP')

end StableAdams.RetractiveQuotientConnectivity

end
