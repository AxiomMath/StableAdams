module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Homology of a subcomplex containing every simplex of dimension `≤ n`

* `isIso_homologyMap_of_isIso_le` / `epi_homologyMap_of_isIso_le`: a chain map of `ℕ`-graded chain complexes in
  an abelian category which is an isomorphism in every degree `≤ n` induces isomorphisms on homology in degrees
  `< n` and an epimorphism in degree `n`;
* `isIso_chainComplexMap_f_of_bijective`: a map of simplicial sets bijective on `k`-simplices induces an
  isomorphism of simplicial `k`-chains (any coefficients);
* `isIso_homologyMap_skeletonOfMono` / `epi_homologyMap_skeletonOfMono`: for `i : X ⟶ Y` the inclusion of
  `skeletonOfMono i (n + 1)` into `Y` induces isomorphisms on homology in degrees `< n` and an epimorphism in
  degree `n`.
-/

open CategoryTheory Limits Simplicial Opposite

noncomputable section

universe u v w

namespace StableAdams.ConnectiveComplexKTheory.Connectivity

section Chain

variable {C : Type v} [Category.{w} C] [Abelian C] {K L : ChainComplex C ℕ} (φ : K ⟶ L)

lemma prev_nat (k : ℕ) : (ComplexShape.down ℕ).prev k = k + 1 := ChainComplex.prev ℕ k

lemma next_nat_le (k : ℕ) : (ComplexShape.down ℕ).next k ≤ k := by
  cases k with
  | zero => rw [ChainComplex.next_nat_zero]
  | succ k => rw [ChainComplex.next_nat_succ]; omega

/-- A chain map that is an isomorphism in degrees `≤ n` is a homology isomorphism in degrees `< n`. -/
theorem isIso_homologyMap_of_isIso_le (n : ℕ) (h : ∀ k ≤ n, IsIso (φ.f k)) (k : ℕ) (hk : k < n) :
    IsIso (HomologicalComplex.homologyMap φ k) := by
  have h₁ : IsIso (φ.f ((ComplexShape.down ℕ).prev k)) := by rw [prev_nat]; exact h _ hk
  have h₂ : IsIso (φ.f k) := h _ hk.le
  have h₃ : IsIso (φ.f ((ComplexShape.down ℕ).next k)) := h _ ((next_nat_le k).trans hk.le)
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
    ((HomologicalComplex.shortComplexFunctor C _ k).map φ) (show Epi (φ.f _) from inferInstance)
    (show IsIso (φ.f _) from inferInstance) (show Mono (φ.f _) from inferInstance)

/-- A chain map that is an isomorphism in degrees `≤ n` is a homology epimorphism in degree `n`. -/
theorem epi_homologyMap_of_isIso_le (n : ℕ) (h : ∀ k ≤ n, IsIso (φ.f k)) :
    Epi (HomologicalComplex.homologyMap φ n) := by
  have h₂ : IsIso (φ.f n) := h _ le_rfl
  have h₃ : IsIso (φ.f ((ComplexShape.down ℕ).next n)) := h _ (next_nat_le n)
  have : IsIso (ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor C _ n).map φ)) :=
    ShortComplex.isIso_cyclesMap_of_isIso_of_mono' _ (show IsIso (φ.f _) from inferInstance)
      (show Mono (φ.f _) from inferInstance)
  exact ShortComplex.epi_homologyMap_of_epi_cyclesMap' _ inferInstance

end Chain

section Simplicial

variable {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- A map bijective on `k`-simplices induces an isomorphism of simplicial `k`-chains. -/
theorem isIso_chainComplexMap_f_of_bijective {X Y : SSet.{u}} (f : X ⟶ Y) (k : ℕ)
    (hf : Function.Bijective (f.app (op ⦋k⦌))) : IsIso ((SSet.chainComplexMap f R).f k) := by
  let e := Equiv.ofBijective _ hf
  let g : (Y.chainComplex R).X k ⟶ (X.chainComplex R).X k :=
    (Y.isColimitChainComplexXCofan R k).desc (Cofan.mk _ fun y => X.ιChainComplex (e.symm y))
  have hg : ∀ y : Y _⦋k⦌, Y.ιChainComplex y ≫ g = X.ιChainComplex (e.symm y) := fun y =>
    (Y.isColimitChainComplexXCofan R k).fac _ ⟨y⟩
  refine ⟨g, ?_, ?_⟩
  · ext x
    rw [SSet.ι_chainComplexMap_f_assoc, Category.comp_id]
    exact (hg _).trans (congrArg X.ιChainComplex (e.symm_apply_apply x))
  · ext y
    rw [reassoc_of% (hg y), SSet.ι_chainComplexMap_f, Category.comp_id]
    exact congrArg Y.ιChainComplex (e.apply_symm_apply y)

variable {X Y : SSet.{u}} (i : X ⟶ Y)

theorem bijective_skeletonOfMono_ι (n k : ℕ) (hk : k ≤ n) :
    Function.Bijective ((SSet.skeletonOfMono i (n + 1)).ι.app (op ⦋k⦌)) := by
  refine ⟨fun a b h => Subtype.ext h, fun y => ⟨⟨y, ?_⟩, rfl⟩⟩
  rw [SSet.skeletonOfMono_obj_eq_top i (Nat.lt_succ_of_le hk)]
  trivial

theorem isIso_homologyMap_skeletonOfMono (n k : ℕ) (hk : k < n) :
    IsIso (SSet.homologyMap (SSet.skeletonOfMono i (n + 1)).ι R k) :=
  isIso_homologyMap_of_isIso_le _ n (fun k hk =>
    isIso_chainComplexMap_f_of_bijective R _ k (bijective_skeletonOfMono_ι i n k hk)) k hk

theorem epi_homologyMap_skeletonOfMono (n : ℕ) :
    Epi (SSet.homologyMap (SSet.skeletonOfMono i (n + 1)).ι R n) :=
  epi_homologyMap_of_isIso_le _ n (fun k hk =>
    isIso_chainComplexMap_f_of_bijective R _ k (bijective_skeletonOfMono_ι i n k hk))

end Simplicial

end StableAdams.ConnectiveComplexKTheory.Connectivity
