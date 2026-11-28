module

public import StableAdams.AlgebraicTopology.Completion.Product.LinearHom
public import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Surjection
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Surjective linear maps of linear cosimplicial simplicial sets are Reedy fibrations

A map `q : K ⟶ Q` of cosimplicial simplicial sets with linear structures (`LinearHom`), which is
surjective in every cosimplicial and simplicial degree, is a Reedy fibration: its relative
matching maps are surjective maps of simplicial modules (correct a lift by the linear matching
section), hence Kan fibrations (Moore).

* `fibration_whiskerRight_of_surjective`: a degreewise surjective map of simplicial modules
  underlies a Kan fibration;
* **`reedyFib_of_linearHom_surjective`**.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy SSet.modelCategoryQuillen
  StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel

attribute [local instance] hasPullbacks_of_small

variable {R : Type u} [Ring R] {K Q : CosimplicialObject SSet.{u}}

/-- A degreewise surjective map of simplicial modules underlies a Kan fibration. -/
lemma fibration_whiskerRight_of_surjective {G H : SimplicialObject (ModuleCat.{u} R)} (f : G ⟶ H)
    (hf : ∀ p, Function.Surjective (f.app p).hom) :
    fibrations SSet.{u} (Functor.whiskerRight f (forget _)) :=
  (ProConvergence.fibration_Umap_of_surjective f hf).mem

/-- Elements of an evaluated pullback of simplicial modules agree when both projections agree. -/
lemma pb_ext {G₁ G₂ G₃ : SimplicialObject (ModuleCat.{u} R)} (f : G₁ ⟶ G₃) (g : G₂ ⟶ G₃)
    (p : SimplexCategoryᵒᵖ) (a b : (pullback f g).obj p)
    (h₁ : ((pullback.fst f g).app p).hom a = ((pullback.fst f g).app p).hom b)
    (h₂ : ((pullback.snd f g).app p).hom a = ((pullback.snd f g).app p).hom b) : a = b := by
  apply (ConcreteCategory.bijective_of_isIso (pullbackObjIso f g p).hom).1
  apply Concrete.limit_ext
  have e₁ : ∀ x, (pullback.fst (f.app p) (g.app p)).hom ((pullbackObjIso f g p).hom.hom x) =
      ((pullback.fst f g).app p).hom x := fun x => by
    rw [← ModuleCat.comp_apply, pullbackObjIso_hom_comp_fst]
  have e₂ : ∀ x, (pullback.snd (f.app p) (g.app p)).hom ((pullbackObjIso f g p).hom.hom x) =
      ((pullback.snd f g).app p).hom x := fun x => by
    rw [← ModuleCat.comp_apply, pullbackObjIso_hom_comp_snd]
  rintro (_ | _ | _)
  · rw [← limit.w (cospan (f.app p) (g.app p)) WalkingCospan.Hom.inl]
    change (f.app p).hom ((pullback.fst (f.app p) (g.app p)).hom _) =
      (f.app p).hom ((pullback.fst (f.app p) (g.app p)).hom _)
    rw [e₁, e₁, h₁]
  · change (pullback.fst (f.app p) (g.app p)).hom _ = (pullback.fst (f.app p) (g.app p)).hom _
    rw [e₁, e₁, h₁]
  · change (pullback.snd (f.app p) (g.app p)).hom _ = (pullback.snd (f.app p) (g.app p)).hom _
    rw [e₂, e₂, h₂]

/-- **Surjective linear maps are Reedy fibrations.** -/
theorem reedyFib_of_linearHom_surjective {LK : LinearStructure R K} {LQ : LinearStructure R Q}
    {q : K ⟶ Q} (h : LinearHom LK LQ q) (hs : ∀ n p, Function.Surjective (h.fL n p)) :
    reedyFib reedy SSet.{u} q := by
  intro x
  induction x using SimplexCategory.rec with | _ n => ?_
  rcases n with _ | k
  · have := isIso_pullback_fst_of_isTerminal (matchMap reedy Q ⦋0⦌) (matchFMap reedy q ⦋0⦌)
      (isTerminalMatchFZero K) (isTerminalMatchFZero Q)
    have h0 : fibrations SSet.{u} (q.app ⦋0⦌) := by
      have hf := fibration_whiskerRight_of_surjective (h.f 0) (hs 0)
      refine ((fibrations SSet.{u}).arrow_mk_iso_iff ?_).1 hf
      exact CategoryTheory.Arrow.isoMk (LK.e 0) (LQ.e 0) (h.comm 0).symm
    refine ((fibrations SSet.{u}).arrow_mk_iso_iff
      (CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk (relMatch reedy q ⦋0⦌))
        (g := CategoryTheory.Arrow.mk (q.app ⦋0⦌)) (Iso.refl _)
        (asIso (pullback.fst (matchMap reedy Q ⦋0⦌) (matchFMap reedy q ⦋0⦌))) ?_)).2 h0
    simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right, Iso.refl_hom,
      Category.id_comp, CategoryTheory.Arrow.mk_hom, asIso_hom]
    exact (relMatch_fst reedy q ⦋0⦌).symm
  · let mQ := LQ.matchingMapMod k
    let mm := h.matchingModMap k
    let mK := LK.matchingMapMod k
    let lift : LK.M (k + 1) ⟶ pullback mQ mm :=
      pullback.lift (h.f (k + 1)) mK (h.matchingMapMod_comp k).symm
    have hsurj : ∀ p, Function.Surjective (lift.app p).hom := by
      intro p z
      let y := ((pullback.fst mQ mm).app p).hom z
      let t := ((pullback.snd mQ mm).app p).hom z
      obtain ⟨x₀, hx₀⟩ := hs (k + 1) p y
      let x := x₀ + ((LK.matchingSection k).app p).hom (t - (mK.app p).hom x₀)
      refine ⟨x, ?_⟩
      have h1 : pullback.snd mQ mm ≫ mm = pullback.fst mQ mm ≫ mQ := pullback.condition.symm
      have h2 : mK ≫ mm = h.f (k + 1) ≫ mQ := h.matchingMapMod_comp k
      have h3 : LK.matchingSection k ≫ h.f (k + 1) = mm ≫ LQ.matchingSection k :=
        h.matchingSection_comp k
      have h4 : LK.matchingSection k ≫ mK = 𝟙 _ := LK.matchingSection_spec k
      have e1 := congrArg (fun φ => (φ.app p).hom z) h1
      have e2 := congrArg (fun φ => (φ.app p).hom x₀) h2
      have e3 := congrArg (fun φ => (φ.app p).hom (t - (mK.app p).hom x₀)) h3
      have e4 := congrArg (fun φ => (φ.app p).hom (t - (mK.app p).hom x₀)) h4
      simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app,
        ModuleCat.hom_id, LinearMap.id_apply] at e1 e2 e3 e4
      have hx₀' : ((h.f (k + 1)).app p).hom x₀ = y := hx₀
      apply pb_ext mQ mm p
      · rw [← ModuleCat.comp_apply, ← NatTrans.comp_app, pullback.lift_fst]
        change ((h.f (k + 1)).app p).hom (x₀ + _) = y
        have ht : (mm.app p).hom t = (mm.app p).hom ((mK.app p).hom x₀) := by
          rw [e2, hx₀']
          exact e1
        rw [map_add, hx₀', e3, map_sub, ht, sub_self, map_zero, add_zero]
      · rw [← ModuleCat.comp_apply, ← NatTrans.comp_app, pullback.lift_snd]
        change (mK.app p).hom (x₀ + _) = t
        rw [map_add, e4]
        abel
    have hfib := fibration_whiskerRight_of_surjective lift hsurj
    have hPB : IsPullback (pullback.fst mQ mm) (pullback.snd mQ mm) mQ mm :=
      IsPullback.of_hasPullback mQ mm
    let Φ := (Functor.whiskeringRight SimplexCategoryᵒᵖ (ModuleCat.{u} R) (Type u)).obj
      (forget (ModuleCat.{u} R))
    have hPB' := hPB.map Φ
    have hcospan : IsPullback
        (Functor.whiskerRight (pullback.fst mQ mm) (forget _) ≫ (LQ.e (k + 1)).hom)
        (Functor.whiskerRight (pullback.snd mQ mm) (forget _) ≫ (LK.matchingIso k).hom ≫
          (matchFIso K k).hom)
        (matchMap reedy Q ⦋k + 1⦌) (matchFMap reedy q ⦋k + 1⦌) := by
      refine IsPullback.of_iso hPB' (Iso.refl _) (LQ.e (k + 1))
        ((LK.matchingIso k) ≪≫ matchFIso K k) ((LQ.matchingIso k) ≪≫ matchFIso Q k)
        (by simp [Φ]) (by simp [Φ]) ?_ ?_
      · simp only [Iso.trans_hom, Φ]
        rw [← matchingMapSSet_matchFIso, ← Category.assoc ((LQ.e (k + 1)).hom),
          ← LQ.matchingIso_comm]
        rfl
      · simp only [Iso.trans_hom, Φ]
        rw [Category.assoc, matchFIso_hom_matchFMap, ← Category.assoc, ← Category.assoc,
          ← h.matchingIso_comm, Category.assoc]
        rfl
    refine ((fibrations SSet.{u}).arrow_mk_iso_iff
      (CategoryTheory.Arrow.isoMk (LK.e (k + 1)) hcospan.isoPullback ?_)).1 hfib
    apply pullback.hom_ext
    · simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
        CategoryTheory.Arrow.mk_hom, Category.assoc, IsPullback.isoPullback_hom_fst, relMatch_fst]
      rw [← Category.assoc, ← Functor.whiskerRight_comp, pullback.lift_fst]
      exact (h.comm (k + 1)).symm
    · simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
        CategoryTheory.Arrow.mk_hom, Category.assoc, IsPullback.isoPullback_hom_snd, relMatch_snd]
      rw [← Category.assoc, ← Functor.whiskerRight_comp, pullback.lift_snd,
        ← Category.assoc, LK.matchingIso_comm, Category.assoc, matchingMapSSet_matchFIso]

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
