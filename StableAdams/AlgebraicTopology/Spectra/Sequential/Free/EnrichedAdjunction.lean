module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The enriched free adjunction `F_n^{seq} ⊣ (-)_n`

* `seqFreeTensorEquiv n : Hom(F_n^{seq} A ⊗ K, E) ≃ Hom(A ∧ K₊, E_n)` — the free adjunction with a
  common simplicial parameter `K`, natural in `K` and `E`;
* `seqFreeMapIso n A E : Map(F_n^{seq} A, E) ≅ M(A, E_n)` (underlying simplicial sets) — the
  enriched adjunction; it is an isomorphism of simplicial sets (so commutes with all simplicial
  operators), characterized by `φ ≫ hom = (adjunct of φ)` for every `φ : K ⟶ Map(F_n^{seq}A, E)`,
  and natural in `E`.
-/

open CategoryTheory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)
open StableAdams.GammaSpaceHomotopyTheory.PtSSet (smash smashMap plus)

namespace SeqFreeEnr


/-- The associator `(A ∧ B) ∧ C → A ∧ (B ∧ C)` of pointed simplicial sets. -/
def assocHom (A B C : PtSSet.{0}) : smash (smash A B) C ⟶ smash A (smash B C) where
  app _ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.assocHom _ _ _
  naturality _ _ _ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext_left fun _ _ _ => rfl

variable (K : SSet.{0})

/-! ### Base case: `Σ^∞ A ⊗ K` -/

/-! ### Inductive step: `desusp Y ⊗ K` -/

/-! ### The free adjunction with a simplicial parameter -/

/-! ### Naturality of the currying and `(-)₊` bijections -/

open StableAdams.GammaSpaceHomotopyTheory.PtSSet (curryEquiv plusEquiv mapObj mapObjMap toSSet MapFam app_naturality_toFun)

lemma curryEquiv_naturality_left {A B B' X : PtSSet.{0}} (j : B' ⟶ B) (f : smash A B ⟶ X) :
    curryEquiv (smashMap (𝟙 A) j ≫ f) = j ≫ curryEquiv f := by
  refine NatTrans.ext (funext fun m => Pointed.Hom.ext (funext fun b => ?_))
  refine MapFam.ext (funext fun k => funext fun α => Pointed.Hom.ext (funext fun a => ?_))
  change (f.app k).toFun (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk a ((j.app k).toFun ((B'.map α.op).toFun b))) =
    (f.app k).toFun (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk a ((B.map α.op).toFun ((j.app m).toFun b)))
  rw [app_naturality_toFun]

lemma curryEquiv_naturality_right {A B X X' : PtSSet.{0}} (f : smash A B ⟶ X) (h : X ⟶ X') :
    curryEquiv (f ≫ h) = curryEquiv f ≫ mapObjMap h := rfl

lemma plusEquiv_naturality_left {K' : SSet.{0}} {X : PtSSet.{0}} (j : K' ⟶ K)
    (f : plus.obj K ⟶ X) : plusEquiv (plus.map j ≫ f) = j ≫ plusEquiv f := rfl

lemma plusEquiv_naturality_right {X X' : PtSSet.{0}} (f : plus.obj K ⟶ X) (h : X ⟶ X') :
    plusEquiv (f ≫ h) = plusEquiv f ≫ toSSet.map h := rfl

/-! ### The enriched adjunction -/

end SeqFreeEnr

end StableAdams.SectionedFibrationClassification.SymSp
