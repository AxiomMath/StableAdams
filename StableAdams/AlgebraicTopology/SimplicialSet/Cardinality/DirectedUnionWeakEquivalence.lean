module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.StageSubcomplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Directed unions of weak subcomplexes are weak

A map `g : X → Y` is a weak homotopy equivalence if every compact family in `X` factors through one of a family of
injective maps `e_c : X_c → X` with each `g ∘ e_c` weak. For a directed family of subcomplexes `K_c ⊆ L` whose
inclusions are weak, compact maps into `|⋃ K_c|` factor through a finite subcomplex, hence through some `|K_c|`; so
`⋃ K_c ⊆ L` is weak.
-/

open CategoryTheory Limits Simplicial Opposite Topology
open scoped Topology.Homotopy unitInterval

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open StableAdams.GammaSpaceHomotopyTheory

section Top

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*} {Xc : ι → Type u}
  [∀ c, TopologicalSpace (Xc c)] (e : ∀ c, C(Xc c, X)) (he : ∀ c, Function.Injective (e c))
  (hfac : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (h : C(T, X)), ∃ (c : ι) (h' : C(T, Xc c)), (e c).comp h' = h)
  (g : C(X, Y)) (hg : ∀ c, IsWeakHomotopyEquivalence (g.comp (e c)))

include hfac in
lemma exists_point (x : X) : ∃ (c : ι) (x₀ : Xc c), e c x₀ = x := by
  obtain ⟨c, h', hh⟩ := hfac PUnit (ContinuousMap.const _ x)
  exact ⟨c, h' PUnit.unit, congrArg (fun φ : C(PUnit, X) => φ PUnit.unit) hh⟩

include hfac in
lemma exists_two_points (x x' : X) : ∃ (c : ι) (x₀ x₀' : Xc c), e c x₀ = x ∧ e c x₀' = x' := by
  obtain ⟨c, h', hh⟩ := hfac (PUnit ⊕ PUnit)
    ⟨Sum.elim (fun _ => x) (fun _ => x'), continuous_const.sumElim continuous_const⟩
  exact ⟨c, h' (.inl .unit), h' (.inr .unit), congrArg (fun φ : C(PUnit ⊕ PUnit, X) => φ (.inl .unit)) hh,
    congrArg (fun φ : C(PUnit ⊕ PUnit, X) => φ (.inr .unit)) hh⟩

include he hfac hg in
/-- **Weak homotopy equivalences are detected on compact families.** -/
theorem isWeakHomotopyEquivalence_of_compact_factor [Nonempty ι] : IsWeakHomotopyEquivalence g := by
  refine ⟨⟨fun a b hab => ?_, fun a => ?_⟩, fun n x => ⟨fun α β hαβ => ?_, fun γ => ?_⟩⟩
  · induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h x' => ?_
    obtain ⟨c, x₀, x₀', rfl, rfl⟩ := exists_two_points e hfac x x'
    have h := (hg c).1.1 (a₁ := .mk x₀) (a₂ := .mk x₀') hab
    have := congrArg (zerothMap (e c)) h
    exact this
  · obtain c := Classical.arbitrary ι
    obtain ⟨b, hb⟩ := (hg c).1.2 a
    exact ⟨zerothMap (e c) b, by rw [← hb, zerothMap_comp]; rfl⟩
  · induction α using Quotient.inductionOn with | h p => ?_
    induction β using Quotient.inductionOn with | h q => ?_
    obtain ⟨c, h', hh⟩ := hfac ((I^(Fin (n + 1))) ⊕ (I^(Fin (n + 1))))
      ⟨Sum.elim p.1 q.1, p.1.continuous.sumElim q.1.continuous⟩
    let p' : C(I^(Fin (n + 1)), Xc c) := h'.comp ⟨Sum.inl, continuous_inl⟩
    let q' : C(I^(Fin (n + 1)), Xc c) := h'.comp ⟨Sum.inr, continuous_inr⟩
    have hp' : (e c).comp p' = p.1 := by
      ext y; exact congrArg (fun φ : C(_, X) => φ (Sum.inl y)) hh
    have hq' : (e c).comp q' = q.1 := by
      ext y; exact congrArg (fun φ : C(_, X) => φ (Sum.inr y)) hh
    let y₀ : I^(Fin (n + 1)) := fun _ => 0
    have hy₀ : y₀ ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
    let x₁ := p' y₀
    have hx₁ : e c x₁ = x := (congrArg (fun φ : C(_, X) => φ y₀) hp').trans (p.2 y₀ hy₀)
    have hpl : p' ∈ Ω^ (Fin (n + 1)) (Xc c) x₁ := fun y hy => he c ((congrArg (fun φ : C(_, X) => φ y) hp').trans
      ((p.2 y hy).trans hx₁.symm))
    have hql : q' ∈ Ω^ (Fin (n + 1)) (Xc c) x₁ := fun y hy => he c ((congrArg (fun φ : C(_, X) => φ y) hq').trans
      ((q.2 y hy).trans hx₁.symm))
    subst hx₁
    have ep : (⟨(e c).comp p', fun y hy => by change e c (p' y) = e c x₁; rw [hpl y hy]⟩ :
        Ω^ (Fin (n + 1)) X (e c x₁)) = p := Subtype.ext hp'
    have eq : (⟨(e c).comp q', fun y hy => by change e c (q' y) = e c x₁; rw [hql y hy]⟩ :
        Ω^ (Fin (n + 1)) X (e c x₁)) = q := Subtype.ext hq'
    have key := (hg c).2 n x₁
    rw [homotopyGroupMap_comp] at key
    let a₁ : HomotopyGroup (Fin (n + 1)) (Xc c) x₁ := Quotient.mk _ ⟨p', hpl⟩
    let a₂ : HomotopyGroup (Fin (n + 1)) (Xc c) x₁ := Quotient.mk _ ⟨q', hql⟩
    have h1 : homotopyGroupMap (Fin (n + 1)) (e c) x₁ a₁ = Quotient.mk _ p := by
      rw [homotopyGroupMap_mk]; exact congrArg _ ep
    have h2 : homotopyGroupMap (Fin (n + 1)) (e c) x₁ a₂ = Quotient.mk _ q := by
      rw [homotopyGroupMap_mk]; exact congrArg _ eq
    have := key.1 (a₁ := a₁) (a₂ := a₂) (by
      change homotopyGroupMap _ g _ (homotopyGroupMap _ (e c) x₁ a₁) =
        homotopyGroupMap _ g _ (homotopyGroupMap _ (e c) x₁ a₂)
      rw [h1, h2]
      exact hαβ)
    rw [← h1, ← h2, this]
  · obtain ⟨c, x₀, rfl⟩ := exists_point e hfac x
    obtain ⟨a, ha⟩ := ((hg c).2 n x₀).2 γ
    rw [homotopyGroupMap_comp] at ha
    exact ⟨_, ha⟩

end Top

section SSetUnion

open SSet

lemma toTop_map_comp_hom {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (SSet.toTop.map (f ≫ g)).hom = (SSet.toTop.map g).hom.comp (SSet.toTop.map f).hom := by
  rw [Functor.map_comp, TopCat.hom_comp]

variable {L : SSet.{u}} {ι : Type*} [Nonempty ι] (K : ι → L.Subcomplex) (hK : Directed (· ≤ ·) K)

include hK in
/-- **A directed union of weak subcomplex inclusions is weak.** -/
theorem weak_iSup_of_directed (hw : ∀ c, SSetW.IsWeakEquivalence (K c).ι) :
    SSetW.IsWeakEquivalence (⨆ c, K c).ι := by
  let i : ∀ c, ((K c : L.Subcomplex) : SSet.{u}) ⟶ ((⨆ c, K c : L.Subcomplex) : SSet.{u}) :=
    fun c => Subcomplex.homOfLE (le_iSup K c)
  refine isWeakHomotopyEquivalence_of_compact_factor (Xc := fun c => SSet.toTop.obj (K c : SSet.{u}))
    (fun c => (SSet.toTop.map (i c)).hom) (fun c => (ClosedMono.isClosedEmbedding_toTop_map (i c)).injective) ?_ _ ?_
  · intro T _ _ h
    obtain ⟨A, hA, g', hg'⟩ := CompactFactor.compact_factor h
    have hle : Subcomplex.range (A.ι ≫ (⨆ c, K c).ι) ≤ ⨆ c, K c := by
      rintro U _ ⟨x, rfl⟩
      exact (x.1).2
    obtain ⟨c, hc⟩ := range_le_of_directed (A.ι ≫ (⨆ c, K c).ι) K hK hle
    let l : (A : SSet.{u}) ⟶ (K c : SSet.{u}) := Subcomplex.lift _ hc
    have hl : l ≫ i c = A.ι := by
      rw [← cancel_mono (⨆ c, K c).ι]
      rfl
    refine ⟨c, (SSet.toTop.map l).hom.comp g', ?_⟩
    ext t
    rw [← hg' t, ← hl, Functor.map_comp]
    rfl
  · intro c
    rw [← toTop_map_comp_hom]
    exact hw c

end SSetUnion

end KanFill

end StableAdams.SectionedFibrationClassification
