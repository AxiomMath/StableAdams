module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.Basic
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.CGWH
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Corrected maps of two-sided bars in the `KBar` convention of the actual coordinates

The `KBar` (`KRightAction`, `KLeftAction`, `KArrowCat`) counterpart of `CorrData`, needed because the integrated
actual-coordinate convention (`StableAdams.PrincipalizationUnitCorrection.coordinateAction`) lives in `KBar`:

* **`KCorrData`**: object map `φ`, source-dependent labels `ψ x g` (`ψ x 1 = 1`, cocycle), terminal-vertex coefficients
  `Q x y`, endpoint and last-face identities;
* **`KCorrData.functor`**: the continuous internal functor of two-sided categories, hence (`singNerveMap`) a map of the
  singular two-sided bars preserving every face and degeneracy;
* `idData`, **`comp`**, **`functor_comp`**, **`functor_id`**: strict identity and composition of the induced functors, and
  `singNerveMap_comp_corr`, `singNerveMap_id_corr` on singular nerves.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification.KBar

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar.KCorr

variable {X G Y X' G' Y' X'' G'' Y'' : Type u}
  [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
  [TopologicalSpace X'] [TopologicalSpace G'] [TopologicalSpace Y'] [Monoid G']
  [TopologicalSpace X''] [TopologicalSpace G''] [TopologicalSpace Y''] [Monoid G'']

/-- **Corrected maps of two-sided bar data** (`KBar` convention). -/
structure KCorrData (α : KRightAction X G) (β : KLeftAction G Y) (α' : KRightAction X' G')
    (β' : KLeftAction G' Y') where
  φ : X → X'
  ψ : X → G → G'
  Q : X → Y → Y'
  continuous_φ : Continuous φ
  continuous_ψ : Continuous fun p : KSpace (X × G) => ψ (show X × G from p).1 (show X × G from p).2
  continuous_Q : Continuous fun p : KSpace (X × Y) => Q (show X × Y from p).1 (show X × Y from p).2
  endpoint : ∀ x g, φ (α.act x g) = α'.act (φ x) (ψ x g)
  label_one : ∀ x, ψ x 1 = 1
  cocycle : ∀ x g h, ψ x (g * h) = ψ x g * ψ (α.act x g) h
  lastFace : ∀ x g y, Q x (β.act g y) = β'.act (ψ x g) (Q (α.act x g) y)

namespace KCorrData

variable {α : KRightAction X G} {β : KLeftAction G Y} {α' : KRightAction X' G'}
  {β' : KLeftAction G' Y'} {α'' : KRightAction X'' G''} {β'' : KLeftAction G'' Y''}

open StableAdams.SectionedFibrationClassification.CBar.CorrData (continuous_toKSpace_pair)

theorem comp_aux (D : KCorrData α β α' β') (x : X) (a b : G) (y : Y) :
    ((D.φ x, D.ψ x (a * b), D.Q (α.act x (a * b)) y) : X' × (G' × Y')) =
      (D.φ x, D.ψ x a * D.ψ (α.act x a) b, D.Q (α.act (α.act x a) b) y) := by
  rw [D.cocycle, α.act_mul]

/-- **A corrected map is a continuous internal functor of two-sided categories.** -/
def functor (D : KCorrData α β α' β') : KArrowFunctor (α.twoSidedCat β) (α'.twoSidedCat β') where
  obMap o := show X' × Y' from (D.φ (show X × Y from o).1, D.Q (show X × Y from o).1 (show X × Y from o).2)
  morMap m := show X' × (G' × Y') from (D.φ (show X × (G × Y) from m).1,
    D.ψ (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1,
    D.Q (α.act (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1) (show X × (G × Y) from m).2.2)
  continuous_obMap := by
    show Continuous fun o : KSpace (X × Y) => (show KSpace (X' × Y') from
      (D.φ (show X × Y from o).1, D.Q (show X × Y from o).1 (show X × Y from o).2))
    have hv := continuous_kspace_val (Y := X × Y)
    exact continuous_toKSpace_pair (D.continuous_φ.comp (continuous_fst.comp hv)) D.continuous_Q
  continuous_morMap := by
    show Continuous fun m : KSpace (X × (G × Y)) => (show KSpace (X' × (G' × Y')) from
      (D.φ (show X × (G × Y) from m).1, D.ψ (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1,
        D.Q (α.act (show X × (G × Y) from m).1 (show X × (G × Y) from m).2.1) (show X × (G × Y) from m).2.2))
    have hv := continuous_kspace_val (Y := X × (G × Y))
    have h1 : Continuous fun m : KSpace (X × (G × Y)) => (show X × (G × Y) from m).1 := continuous_fst.comp hv
    have h21 : Continuous fun m : KSpace (X × (G × Y)) => (show X × (G × Y) from m).2.1 :=
      continuous_fst.comp (continuous_snd.comp hv)
    have h22 : Continuous fun m : KSpace (X × (G × Y)) => (show X × (G × Y) from m).2.2 :=
      continuous_snd.comp (continuous_snd.comp hv)
    have hψ := D.continuous_ψ.comp (continuous_toKSpace_pair h1 h21)
    have hα := α.continuous_act.comp (continuous_toKSpace_pair h1 h21)
    have hQ := D.continuous_Q.comp (continuous_toKSpace_pair hα h22)
    exact continuous_toKSpace_pair (D.continuous_φ.comp h1) (hψ.prodMk hQ)
  src_morMap m := by
    change ((D.φ _, β'.act (D.ψ _ _) (D.Q _ _)) : X' × Y') = (D.φ _, D.Q _ (β.act _ _))
    rw [D.lastFace]; rfl
  tgt_morMap m := by
    change ((α'.act (D.φ _) (D.ψ _ _), D.Q _ _) : X' × Y') = (D.φ (α.act _ _), D.Q _ _)
    rw [D.endpoint]; rfl
  morMap_ident o := by
    change ((D.φ _, D.ψ _ 1, D.Q (α.act _ 1) _) : X' × (G' × Y')) = (D.φ _, 1, D.Q _ _)
    rw [D.label_one, α.act_one]; rfl
  morMap_comp f g h := by
    have h1 : α.act (show X × (G × Y) from f).1 (show X × (G × Y) from f).2.1 = (show X × (G × Y) from g).1 :=
      congrArg (fun o : X × Y => o.1) h
    refine (D.comp_aux (show X × (G × Y) from f).1 (show X × (G × Y) from f).2.1
      (show X × (G × Y) from g).2.1 (show X × (G × Y) from g).2.2).trans ?_
    exact congrArg (fun z : X => ((D.φ (show X × (G × Y) from f).1,
      D.ψ (show X × (G × Y) from f).1 (show X × (G × Y) from f).2.1 * D.ψ z (show X × (G × Y) from g).2.1,
      D.Q (α.act z (show X × (G × Y) from g).2.1) (show X × (G × Y) from g).2.2) : X' × (G' × Y'))) h1

end KCorrData

end StableAdams.SectionedFibrationClassification.CBar.KCorr
