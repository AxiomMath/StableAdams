module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.BaseChange
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Comparison of fibres of Kan fibrations

`isWeakEquivalence_of_fibre_squares`: given a map of Kan fibrations `r : U ⟶ E`, `r' : U' ⟶ E'`
which is a weak equivalence on total spaces and on bases, and a point `c : T ⟶ E`, the induced
map of the fibres `U ×_E T ⟶ U' ×_{E'} T` (over `c` and `c ≫ e`) is a weak equivalence. The
proof uses right properness (`PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration`) and base change
of weak equivalences between fibrations over a common base
(`KanQuillen.fibrations_baseChange_weakEquivalence`).
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open SSet SSet.modelCategoryQuillen

/-- **Fibre comparison.** -/
theorem isWeakEquivalence_of_fibre_squares {U U' E E' T P P' : SSet.{u}}
    (r : U ⟶ E) (r' : U' ⟶ E') [Fibration r] [Fibration r'] (h : U ⟶ U') (e : E ⟶ E')
    (hcomm : h ≫ r' = r ≫ e) (hh : SSetW.IsWeakEquivalence h) (he : SSetW.IsWeakEquivalence e)
    (c : T ⟶ E) {ι : P ⟶ U} {t : P ⟶ T} (sq : IsPullback ι t r c)
    {ι' : P' ⟶ U'} {t' : P' ⟶ T} (sq' : IsPullback ι' t' r' (c ≫ e)) (φ : P ⟶ P')
    (hφ₁ : φ ≫ ι' = ι ≫ h) (hφ₂ : φ ≫ t' = t) : SSetW.IsWeakEquivalence φ := by
  have hfst : SSetW.IsWeakEquivalence (pullback.fst r' e) :=
    isWeakEquivalence_of_isPullback_fibration (IsPullback.of_hasPullback r' e).flip he
  let g : U ⟶ pullback r' e := pullback.lift h r hcomm
  have hg : SSetW.IsWeakEquivalence g :=
    SSetW.IsWeakEquivalence.of_comp_left hfst (by rw [pullback.lift_fst]; exact hh)
  have hr' : J.rlp r' := (modelCategoryQuillen.fibration_iff r').1 inferInstance
  have : Fibration (pullback.snd r' e) :=
    (modelCategoryQuillen.fibration_iff _).2 (J.rlp.pullback_snd r' e hr')
  have hbc := KanQuillen.fibrations_baseChange_weakEquivalence r (pullback.snd r' e) g
    (pullback.lift_snd _ _ _) hg c
  set bc := pullback.map r c (pullback.snd r' e) c g (𝟙 T) (𝟙 E)
    (by rw [Category.comp_id, pullback.lift_snd]) (by rw [Category.comp_id, Category.id_comp])
  have sq2 : IsPullback (pullback.fst (pullback.snd r' e) c ≫ pullback.fst r' e)
      (pullback.snd (pullback.snd r' e) c) r' (c ≫ e) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback (pullback.snd r' e) c)
      (IsPullback.of_hasPullback r' e)
  let J₁ := sq.isoPullback
  let J₂ := sq'.isoIsPullback _ _ sq2
  have key : φ ≫ J₂.hom = J₁.hom ≫ bc := by
    apply sq2.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, hφ₁]
      simp only [bc, J₁, Category.assoc, pullback.lift_fst_assoc, IsPullback.isoPullback_hom_fst_assoc, g,
        pullback.lift_fst]
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, hφ₂]
      simp only [bc, J₁, Category.assoc, pullback.lift_snd, Category.comp_id,
        IsPullback.isoPullback_hom_snd]
  have : φ = (J₁.hom ≫ bc) ≫ J₂.inv := by rw [← key]; simp
  rw [this]
  exact ((SSetW.isWeakEquivalence_of_isIso _).comp hbc).comp (SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
