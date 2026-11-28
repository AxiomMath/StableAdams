module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Simplices
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem ofPair_eq_fibreInclude {B : Type u} [SmallCategory B] {E : SSet.{u}}
    (q : E ⟶ nerve B) (b : B) {n : ℕ} (s : (CommaRect.Eb q b : SSet.{u}) _⦋n⦌)
    (e : E _⦋n⦌) (he : e = s.val) (h : (q.app _ e).obj (Fin.last n) = b) :
    CommaRect.ofPair q e (eqToHom h) = (CommaRect.incl q b).app _ s := by
  subst e
  apply CommaRect.ext_simplex q
  · rw [CommaRect.fst_ofPair]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (CommaRect.incl_fst q b)
      (op ⦋n⦌)) s).symm
  · rw [CommaRect.snd_ofPair]
    let y : ComposableArrows (Over b) n := (Functor.const (Fin (n + 1))).obj (Over.mk (𝟙 b))
    let x : ComposableArrows B n := y ⋙ Over.forget b
    have hbase : q.app _ s.val = x := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ContrFiber.fib_ι_q q (CommaRect.bv b)) (op ⦋n⦌)) s
    have hconst : CommaRect.overChain x (𝟙 b) = y := (CommaRect.eq_overChain y).symm
    have hright : (CommaRect.LBπ q b).app _ ((CommaRect.incl q b).app _ s) = y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (CommaRect.incl_snd q b) (op ⦋n⦌)) s
    have hleft : CommaRect.overChain (q.app _ s.val) (eqToHom h) = CommaRect.overChain x (𝟙 b) := by
      rw [CommaRect.overChain_congr hbase, eqToHom_trans] <;> rfl
    exact hleft.trans (hconst.trans hright.symm)

end StableAdams.EvenPicardSpectrum.MayRectification
