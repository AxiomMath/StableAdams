module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.AtParameter
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.IndexedParameter
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.RestrictionComp
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

private theorem cotensor_rank_cast_natural {K L : SSet.{0}} (f : K ⟶ L)
    (Y : PtSSet.{0}) {a b : ℕ} (e : a = b) :
    eqToHom (congrArg (fun n ↦ ptCotensor L (maySingularPower Y n)) e) ≫
        cotensorRestriction f (maySingularPower Y b) =
      cotensorRestriction f (maySingularPower Y a) ≫
        eqToHom (congrArg (fun n ↦ ptCotensor K (maySingularPower Y n)) e) := by
  subst b
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem paste_parameter_secondary {C : Type*} [Category C] {A B D E H I J : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ H)
    (g : D ⟶ I) (k : I ⟶ H) (l : B ⟶ I) (u : A ⟶ J) (v : J ⟶ I)
    (he : c ≫ d = g ≫ k) (hf : b ≫ g = l) (ha : a ≫ l = u ≫ v) :
    (a ≫ b ≫ c) ≫ d = u ≫ v ≫ k := by
  simp only [Category.assoc]
  rw [he, ← Category.assoc b, hf, ← Category.assoc a, ha, Category.assoc]

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def nativePointedFiberAtParameter {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (β : ⦋t⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
    let A := fun k ↦ nativePowerCotensor X t (nativeMaySlotRank X s k)
    orderedTensor (l.map A) ⟶ nativePowerCotensor X t (nativeMaySlotRank X ((mayOperatorBar X).map θ.op s) j) := by
  intro d l A
  exact indexedNativePowerOperator X (nativeMaySlotRank X s) l (nativeMayLabelAtParameter X β s (θ.toOrderHom 0) j) ≫
    eqToHom (congrArg (nativePowerCotensor X t) (mayOperatorBarFiberRank_target X θ s j))

theorem nativePointedFiber_primary_parameter {q r : ℕ}
    (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
    let rank := nativeMaySlotRank X s
    let F := SSet.stdSimplex.{0}.map θ
    nativePointedFiber X θ s j =
      indexedPointedMap (fun i ↦ cotensorRestriction F (maySingularPower (smallPointed X) (rank i))) l ≫
        nativePointedFiberAtParameter X θ θ s j := by
  intro d l rank F
  let is := mayOperatorBarFiberRanks X s (θ.toOrderHom 0) j
  let γ : C(simplexParameter q, SM X is.sum) :=
    (mayOperatorBarFiberRanks_sum X s (θ.toOrderHom 0) j).symm ▸ mayOperatorBarFiberLabel X s (θ.toOrderHom 0) j
  let γ' := γ.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩
  let h := mayOperatorBarFiberRank_target X θ s j
  let c := eqToHom (congrArg (nativePowerCotensor X r) h)
  let a := indexedNativePowerOperator X rank l γ
  let b := cotensorRestriction F (maySingularPower (smallPointed X) is.sum)
  let f := indexedPointedMap (fun i ↦ cotensorRestriction F (maySingularPower (smallPointed X) (rank i))) l
  let a' := indexedNativePowerOperator X rank l γ'
  have ha : a ≫ b = f ≫ a' := indexedNativePowerOperator_parameter X θ rank l (nodup_fibL _ _) γ
  exact (Category.assoc a b c).symm.trans ((congrArg (· ≫ c) ha).trans (Category.assoc f a' c))

theorem nativePointedFiberAtParameter_retag {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (β : ⦋t⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n)
    {n : ℕ} (h : nativeMaySlotRank X ((mayOperatorBar X).map θ.op s) j = n) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
    let rank := nativeMaySlotRank X s
    let i := θ.toOrderHom 0
    let e := (mayOperatorBarFiberRank_target X θ s j).trans h
    nativePointedFiberAtParameter X θ β s j ≫ eqToHom (congrArg (nativePowerCotensor X t) h) =
      indexedNativePowerOperator X rank l (nativeMayLabelAtParameter X β s i j) ≫
        eqToHom (congrArg (nativePowerCotensor X t) e) := by
  intro d l rank i e
  let f := indexedNativePowerOperator X rank l (nativeMayLabelAtParameter X β s i j)
  let A := nativePowerCotensor X t
  let e' := mayOperatorBarFiberRank_target X θ s j
  let c := eqToHom (congrArg A h)
  change (f ≫ eqToHom (congrArg A e')) ≫ c = _
  exact (Category.assoc f (eqToHom (congrArg A e')) c).trans
    (congrArg (f ≫ ·) (eqToHom_trans (congrArg A e') (congrArg A h)))

set_option maxHeartbeats 650000 in
theorem nativePointedFiber_secondary_parameter {q r t : ℕ}
    (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
    let rank := nativeMaySlotRank X s
    let m := nativeMaySlotRank X ((mayOperatorBar X).map θ.op s) j
    let F := SSet.stdSimplex.{0}.map (α ≫ θ)
    nativePointedFiber X θ s j ≫ cotensorRestriction (SSet.stdSimplex.{0}.map α) (maySingularPower (smallPointed X) m) =
      indexedPointedMap (fun i ↦ cotensorRestriction F (maySingularPower (smallPointed X) (rank i))) l ≫
        nativePointedFiberAtParameter X θ (α ≫ θ) s j := by
  intro d l rank m F
  let is := mayOperatorBarFiberRanks X s (θ.toOrderHom 0) j
  let γ : C(simplexParameter q, SM X is.sum) :=
    (mayOperatorBarFiberRanks_sum X s (θ.toOrderHom 0) j).symm ▸ mayOperatorBarFiberLabel X s (θ.toOrderHom 0) j
  let Y := smallPointed X
  let f := SSet.stdSimplex.{0}.map θ
  let g := SSet.stdSimplex.{0}.map α
  let A := maySingularPower Y is.sum
  let T := maySingularPower Y m
  let h := mayOperatorBarFiberRank_target X θ s j
  let c := eqToHom (congrArg (nativePowerCotensor X r) h)
  let c' := eqToHom (congrArg (nativePowerCotensor X t) h)
  let a := indexedNativePowerOperator X rank l γ
  let a' := indexedNativePowerOperator X rank l (γ.comp ⟨_, stdSimplex.continuous_map (α ≫ θ).toOrderHom⟩)
  let F' := indexedPointedMap (fun i ↦ cotensorRestriction F (maySingularPower Y (rank i))) l
  have he : c ≫ cotensorRestriction g T = cotensorRestriction g A ≫ c' :=
    cotensor_rank_cast_natural g Y h
  have hf : g ≫ f = F := ((SSet.stdSimplex.{0}).map_comp α θ).symm
  have hl : l.Nodup := nodup_fibL _ _
  have ha := indexedNativePowerOperator_parameter X (α ≫ θ) rank l hl γ
  have hfg : cotensorRestriction f A ≫ cotensorRestriction g A = cotensorRestriction F A :=
    (cotensorRestriction_comp g f A).symm.trans (congrArg (fun z ↦ cotensorRestriction z A) hf)
  exact paste_parameter_secondary (C := PtSSet.{0}) a (cotensorRestriction f A) c
    (cotensorRestriction g T) (cotensorRestriction g A) c' (cotensorRestriction F A) F' a'
    he hfg ha

end StableAdams.EvenPicardSpectrum.MayRectification
