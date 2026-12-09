module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.Topology.Category.CGWH.SequentialColimit
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak contractibility of sequential colimits with null-homotopic legs

* **`map_eq_const_of_homotopic_const`**: a null-homotopic map induces the constant map on every `π_n` (free
  homotopies transport `π_n` along their tracks, `basepointChange_homotopy`);
* **`joined_of_null`**, **`subsingleton_pi_of_null`**: let `G : ℕ ⥤ Top` have closed-embedding transitions and `T₁`
  stages, with colimit `c`. If every leg `G k → c.pt` is null-homotopic, then `c.pt` is
  path connected and all its homotopy groups `π_{n+1}` vanish. A compact cube lands in a stage (`exists_lift`);
* **`realHomotopic`**: a simplicial homotopy realizes to a homotopy;
* **`wcontr_of_seq`**: a sequential colimit of monomorphisms of simplicial sets, with a vertex and realized
  legs null-homotopic, is weakly contractible.
-/

noncomputable section

open CategoryTheory Limits Topology Simplicial unitInterval
open scoped Topology.Homotopy

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

open StableAdams.GammaSpaceHomotopyTheory

/-! ### Null-homotopic maps on homotopy groups -/

section Null

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A null-homotopic map induces the constant map on `π_n`.** -/
theorem map_eq_const_of_homotopic_const {f : C(X, Y)} {y : Y} (H : f.Homotopic (ContinuousMap.const X y))
    (x : X) (n : ℕ) (c : HomotopyGroup (Fin n) X x) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl c = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) Y (f x)) := by
  obtain ⟨H⟩ := H
  let c₀ : HomotopyGroup (Fin n) X x := ⟦GenLoop.const⟧
  have hc : ∀ d : HomotopyGroup (Fin n) X x,
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (ContinuousMap.const X y) rfl d =
        (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) Y y) := by
    intro d
    induction d using Quotient.inductionOn with
    | h γ => exact congrArg _ (GenLoop.ext _ _ fun _ => rfl)
  have e1 := StableAdams.ArithmeticFractureSquare.Serre.basepointChange_homotopy H x n c
  have e2 := StableAdams.ArithmeticFractureSquare.Serre.basepointChange_homotopy H x n c₀
  rw [hc] at e1 e2
  have e3 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl c = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl c₀ :=
    (StableAdams.ArithmeticFractureSquare.Serre.basepointChange _ n).injective (e1.trans e2.symm)
  rw [e3]
  exact congrArg _ (GenLoop.ext _ _ fun _ => rfl)

end Null

/-! ### Sequential colimits in `Top` -/

section Seq

variable {G : ℕ ⥤ TopCat.{0}} {c : Cocone G}

/-- **Points of the colimit are joined** when every leg is null-homotopic. -/
theorem joined_of_null (hc : IsColimit c)
    (hnull : ∀ k, ∃ y : c.pt, (c.ι.app k).hom.Homotopic (ContinuousMap.const _ y)) (x y : c.pt) : Joined x y := by
  obtain ⟨n, hn⟩ := TopModel.exists_mem_range (OrderIso.refl ℕ) hc x
  obtain ⟨m, hm⟩ := TopModel.exists_mem_range (OrderIso.refl ℕ) hc y
  obtain ⟨x', rfl⟩ := TopModel.range_ι_mono (G := G) (le_max_left n m) hn
  obtain ⟨y', rfl⟩ := TopModel.range_ι_mono (G := G) (le_max_right n m) hm
  obtain ⟨z, ⟨H⟩⟩ := hnull (max n m)
  exact ⟨(StableAdams.ArithmeticFractureSquare.Serre.homotopyTrack H x').trans (StableAdams.ArithmeticFractureSquare.Serre.homotopyTrack H y').symm⟩

/-- **All homotopy groups of the colimit vanish** when every leg is null-homotopic. -/
theorem subsingleton_pi_of_null (hG : ∀ n : ℕ, IsClosedEmbedding (G.map (homOfLE n.le_succ)))
    (hT : ∀ n, T1Space (G.obj n)) (hc : IsColimit c)
    (hnull : ∀ k, ∃ y : c.pt, (c.ι.app k).hom.Homotopic (ContinuousMap.const _ y)) (x : c.pt) (n : ℕ) :
    Subsingleton (HomotopyGroup (Fin (n + 1)) c.pt x) := by
  suffices h : ∀ a : HomotopyGroup (Fin (n + 1)) c.pt x, a = ⟦GenLoop.const⟧ from
    ⟨fun a b => (h a).trans (h b).symm⟩
  intro a
  induction a using Quotient.inductionOn with
  | h γ =>
  obtain ⟨k, g', hg'⟩ := TopModel.exists_lift (OrderIso.refl ℕ) (fun n => hG n) (fun n => hT n) hc γ.1
  have hinj := (TopModel.isClosedEmbedding_ι (OrderIso.refl ℕ) (fun n => hG n) hc k).injective
  let t₀ : I^(Fin (n + 1)) := fun _ => 0
  have ht₀ : t₀ ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  let x' : G.obj k := g' t₀
  have hgt : ∀ t, c.ι.app k (g' t) = γ t := fun t => congrArg (fun φ => φ t) hg'
  have hx' : c.ι.app k x' = x := (hgt t₀).trans (GenLoop.boundary γ t₀ ht₀)
  let γ' : Ω^ (Fin (n + 1)) (G.obj k) x' :=
    ⟨g', fun t ht => hinj ((hgt t).trans ((GenLoop.boundary γ t ht).trans hx'.symm))⟩
  obtain ⟨z, H⟩ := hnull k
  have e1 : (⟦γ⟧ : HomotopyGroup (Fin (n + 1)) c.pt x) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (ContinuousMap.id _) hx' (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (c.ι.app k).hom rfl ⟦γ'⟧) :=
    congrArg _ (GenLoop.ext _ _ fun t => (hgt t).symm)
  rw [e1, map_eq_const_of_homotopic_const H x' (n + 1) ⟦γ'⟧]
  exact congrArg _ (GenLoop.ext _ _ fun _ => hx')

end Seq

/-! ### Realized homotopies -/

/-- **A simplicial homotopy realizes to a homotopy.** -/
theorem realHomotopic {X Y : SSet.{0}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    (SSet.toTop.map f).hom.Homotopic (SSet.toTop.map g).hom :=
  KanQuillen.homotopic_of_cyl (SSet.toTop.map H.h).hom
    (fun x => by
      change (SSet.toTop.map SSet.ι₀ ≫ SSet.toTop.map H.h) x = _
      rw [← Functor.map_comp, H.h₀])
    (fun x => by
      change (SSet.toTop.map SSet.ι₁ ≫ SSet.toTop.map H.h) x = _
      rw [← Functor.map_comp, H.h₁])

/-! ### Weak contractibility of a sequential colimit of simplicial sets -/

theorem subsingleton_toTop_zero : Subsingleton (SSet.toTop.obj (Δ[0] : SSet.{0})) :=
  (RealizationPiZero.stdSimplexHomeo 0).symm.injective.subsingleton

/-- **A sequential colimit of monomorphisms, with realized legs null-homotopic, is weakly
contractible.** -/
theorem wcontr_of_seq {F : ℕ ⥤ SSet.{0}} (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ))) {c : Cocone F}
    (hc : IsColimit c) (v : (Δ[0] : SSet.{0}) ⟶ c.pt)
    (hnull : ∀ k, ∃ y : SSet.toTop.obj c.pt, (SSet.toTop.map (c.ι.app k)).hom.Homotopic (ContinuousMap.const _ y)) :
    SignedWordHammockDiagram.ThmA.WContr c.pt := by
  have hc' := isColimitOfPreserves SSet.toTop hc
  have hG : ∀ n : ℕ, IsClosedEmbedding ((F ⋙ SSet.toTop).map (homOfLE n.le_succ)) := fun n => by
    have := hmono n
    exact ClosedMono.isClosedEmbedding_toTop_map _
  have hT : ∀ n, T1Space ((F ⋙ SSet.toTop).obj n) := fun n =>
    @T2Space.t1Space _ _ (Hausdorff.t2Space (F.obj n))
  have hS := subsingleton_toTop_zero
  have hpt : Nonempty (SSet.toTop.obj c.pt) :=
    ⟨SSet.toTop.map v ((RealizationPiZero.stdSimplexHomeo 0) ⟨fun _ => 1, by simp, by simp⟩)⟩
  refine ⟨⟨fun a b _ => ?_, fun b => ?_⟩, fun n x => ⟨fun a b _ => ?_, fun b => ?_⟩⟩
  · induction a using Quotient.inductionOn with
    | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (joined_of_null hc' hnull a b)
  · obtain ⟨p⟩ := hpt
    induction b using Quotient.inductionOn with
    | h b => exact ⟨⟦p⟧, Quotient.sound (by rw [Subsingleton.elim (SSet.toTop.map _ p) b])⟩
  · exact (subsingleton_pi_of_null hG hT hc' hnull x n).elim a b
  · refine ⟨⟦GenLoop.const⟧, ?_⟩
    have : Subsingleton (HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (Δ[0] : SSet.{0}))
        ((SSet.toTop.map (SignedWordHammockDiagram.ThmA.toPt c.pt)) x)) :=
      ⟨fun a b => by
        induction a using Quotient.inductionOn with
        | h a =>
        induction b using Quotient.inductionOn with
        | h b => exact congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)⟩
    exact Subsingleton.elim _ _

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
