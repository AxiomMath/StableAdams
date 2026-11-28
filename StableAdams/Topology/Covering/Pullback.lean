module

public import Mathlib.Topology.Covering.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Pullbacks of covering maps

* `IsEvenlyCovered.ofFiberHomeomorph`: change the model fibre of an evenly covered point.
* **`IsCoveringMap.pullbackSnd`**: for a covering map `f : E → X` and a continuous `g : Y → X`, the
  projection `{(e, y) | f e = g y} → Y` is a covering map; it has the same fibres as `f`.
-/

open Set Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

/-- Change of model fibre for an evenly covered point. -/
lemma IsEvenlyCovered.ofFiberHomeomorph {f : E → X} {x : X} {I J : Type*} [TopologicalSpace I]
    [TopologicalSpace J] (h : IsEvenlyCovered f x I) (e : I ≃ₜ J) : IsEvenlyCovered f x J := by
  obtain ⟨hd, U, hxU, hU, hfU, H, hH⟩ := h
  have : DiscreteTopology I := hd
  exact ⟨e.discreteTopology, U, hxU, hU, hfU, H.trans ((Homeomorph.refl U).prodCongr e),
    fun z => hH z⟩

/-- The fibre product `{(e, y) | f e = g y}`. -/
abbrev PbSpace (f : E → X) (g : Y → X) : Type _ := {q : E × Y // f q.1 = g q.2}

/-- **Pullbacks of covering maps are covering maps.** -/
theorem IsCoveringMap.pullbackSnd {f : E → X} (hf : IsCoveringMap f) {g : Y → X} (hg : Continuous g) :
    IsCoveringMap fun q : PbSpace f g => q.1.2 := by
  intro y
  set I := f ⁻¹' {g y} with hIdef
  obtain ⟨hd, U, hgyU, hU, hfU, H, hH⟩ : IsEvenlyCovered f (g y) I := hf (g y)
  let pr : PbSpace f g → Y := fun q => q.1.2
  have hpr : Continuous pr := continuous_snd.comp continuous_subtype_val
  let U' : Set Y := g ⁻¹' U
  have hU' : IsOpen U' := hU.preimage hg
  have hmem : ∀ q : pr ⁻¹' U', q.1.1.1 ∈ f ⁻¹' U := fun q => by
    change f q.1.1.1 ∈ U
    rw [q.1.2]; exact q.2
  let toFun : pr ⁻¹' U' → U' × I := fun q =>
    (⟨q.1.1.2, q.2⟩, (H ⟨q.1.1.1, hmem q⟩).2)
  have hinvmem : ∀ (u : U') (i : I), f (H.symm (⟨g u.1, u.2⟩, i)).1 = g u.1 := fun u i => by
    have := hH (H.symm (⟨g u.1, u.2⟩, i))
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  let invFun : U' × I → pr ⁻¹' U' := fun ui =>
    ⟨⟨((H.symm (⟨g ui.1.1, ui.1.2⟩, ui.2)).1, ui.1.1), hinvmem ui.1 ui.2⟩, ui.1.2⟩
  have hHfst : ∀ q : pr ⁻¹' U', (H ⟨q.1.1.1, hmem q⟩).1 = ⟨g q.1.1.2, q.2⟩ := fun q =>
    Subtype.ext ((hH _).trans q.1.2)
  let H' : pr ⁻¹' U' ≃ₜ U' × I :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun q => by
        apply Subtype.ext; apply Subtype.ext
        refine Prod.ext ?_ rfl
        change (H.symm (⟨g q.1.1.2, q.2⟩, (H ⟨q.1.1.1, hmem q⟩).2)).1 = q.1.1.1
        rw [← hHfst q, Prod.mk.eta, Homeomorph.symm_apply_apply]
      right_inv := fun ui => by
        refine Prod.ext rfl ?_
        change (H ⟨(H.symm (⟨g ui.1.1, ui.1.2⟩, ui.2)).1, _⟩).2 = ui.2
        rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
        · refine continuous_snd.comp (H.continuous.comp ?_)
          exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
        · refine continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk ?_ continuous_snd))
          exact (hg.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
        · exact continuous_subtype_val.comp continuous_fst }
  have hev : IsEvenlyCovered pr y I :=
    ⟨hd, U', hgyU, hU', hU'.preimage hpr, H', fun q => rfl⟩
  exact IsEvenlyCovered.ofFiberHomeomorph hev (IsEvenlyCovered.fiberHomeomorph hev)

omit [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] in
/-- Fibres of the pullback projection. -/
lemma finite_fibre_pullbackSnd {f : E → X} {g : Y → X} (hfin : ∀ x, (f ⁻¹' {x}).Finite) (y : Y) :
    ((fun q : PbSpace f g => q.1.2) ⁻¹' {y}).Finite := by
  have hinj : Set.InjOn (fun q : PbSpace f g => q.1.1) ((fun q : PbSpace f g => q.1.2) ⁻¹' {y}) := by
    intro q hq q' hq' h
    apply Subtype.ext
    refine Prod.ext h ?_
    exact hq.trans hq'.symm
  refine Set.Finite.of_finite_image ?_ hinj
  refine (hfin (g y)).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  change f q.1.1 = g y
  rw [q.2]
  exact congrArg g hq

end Artin

end StableAdams.EtaleHomotopyType
