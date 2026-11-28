module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite products preserve weak equivalences

* `IsWeakHomotopyEquivalence.prodMap`: a product of weak homotopy equivalences of topological
  spaces is a weak homotopy equivalence (path components and cubical homotopy groups of a
  product are computed componentwise);
* `SSetW.isWeakEquivalence_tensorHom`: for simplicial sets, `f ⊗ g` is a weak equivalence when
  `f` and `g` are; in particular `X ↦ X × K` preserves weak equivalences. The realized product is compared with the ordinary
  product by the compact-test homeomorphism `coord`.
-/

open CategoryTheory MonoidalCategory Simplicial
open scoped Topology.Homotopy unitInterval

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

section Top

variable {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A']
  [TopologicalSpace B']

lemma zerothHomotopy_mk_eq_iff {X : Type*} [TopologicalSpace X] {x y : X} :
    (ZerothHomotopy.mk x : ZerothHomotopy X) = ZerothHomotopy.mk y ↔ Joined x y :=
  ⟨fun h => Quotient.exact h, fun h => ZerothHomotopy.sound h.somePath⟩

lemma bijective_zerothMap_prodMap {f : C(A, A')} {g : C(B, B')}
    (hf : Function.Bijective (zerothMap f)) (hg : Function.Bijective (zerothMap g)) :
    Function.Bijective (zerothMap (f.prodMap g)) := by
  constructor
  · intro x y hxy
    induction x with | mk x => ?_
    induction y with | mk y => ?_
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    rw [zerothMap_mk, zerothMap_mk, zerothHomotopy_mk_eq_iff] at hxy
    have ha := hf.1 (show zerothMap f (.mk a) = zerothMap f (.mk a') from
      zerothHomotopy_mk_eq_iff.2 (hxy.map continuous_fst))
    have hb := hg.1 (show zerothMap g (.mk b) = zerothMap g (.mk b') from
      zerothHomotopy_mk_eq_iff.2 (hxy.map continuous_snd))
    exact zerothHomotopy_mk_eq_iff.2 ((zerothHomotopy_mk_eq_iff.1 ha).prod
      (zerothHomotopy_mk_eq_iff.1 hb))
  · intro y
    induction y with | mk y => ?_
    obtain ⟨c, d⟩ := y
    obtain ⟨a, ha⟩ := hf.2 (.mk c)
    obtain ⟨b, hb⟩ := hg.2 (.mk d)
    induction a with | mk a => ?_
    induction b with | mk b => ?_
    refine ⟨.mk (a, b), ?_⟩
    rw [zerothMap_mk, zerothHomotopy_mk_eq_iff]
    exact (zerothHomotopy_mk_eq_iff.1 ha).prod (zerothHomotopy_mk_eq_iff.1 hb)

variable {N : Type*}

/-- Pairing of generalized loops. -/
def loopPair {a : A} {b : B} (p : Ω^ N A a) (q : Ω^ N B b) : Ω^ N (A × B) (a, b) :=
  ⟨p.1.prodMk q.1, fun z hz => Prod.ext (p.2 z hz) (q.2 z hz)⟩

lemma loopPair_fst_snd {a : A} {b : B} (r : Ω^ N (A × B) (a, b)) :
    loopPair (a := a) (b := b) (genLoopMap (ContinuousMap.fst) (a, b) r)
      (genLoopMap (ContinuousMap.snd) (a, b) r) =
      r := by
  apply Subtype.ext
  ext z <;> rfl

lemma homotopic_loopPair {a : A} {b : B} {p p' : Ω^ N A a} {q q' : Ω^ N B b}
    (hp : GenLoop.Homotopic p p') (hq : GenLoop.Homotopic q q') :
    GenLoop.Homotopic (loopPair p q) (loopPair p' q') := by
  obtain ⟨F⟩ := hp
  obtain ⟨G⟩ := hq
  exact ⟨{ toHomotopy := F.toHomotopy.prodMk G.toHomotopy
           prop' := fun t z hz => Prod.ext (F.prop' t z hz) (G.prop' t z hz) }⟩

lemma genLoopMap_prodMap_loopPair (f : C(A, A')) (g : C(B, B')) {a : A} {b : B}
    (p : Ω^ N A a) (q : Ω^ N B b) :
    genLoopMap (f.prodMap g) (a, b) (loopPair p q) =
      loopPair (genLoopMap f a p) (genLoopMap g b q) := by
  apply Subtype.ext
  rfl

lemma homotopic_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : C(X, Y))
    {x : X} {p p' : Ω^ N X x} (hp : GenLoop.Homotopic p p') :
    GenLoop.Homotopic (genLoopMap h x p) (genLoopMap h x p') :=
  hp.comp_continuousMap h

lemma bijective_homotopyGroupMap_prodMap {f : C(A, A')} {g : C(B, B')} (a : A) (b : B)
    (hf : Function.Bijective (homotopyGroupMap N f a))
    (hg : Function.Bijective (homotopyGroupMap N g b)) :
    Function.Bijective (homotopyGroupMap N (f.prodMap g) (a, b)) := by
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with | h r => ?_
    induction y using Quotient.inductionOn with | h r' => ?_
    have hh : GenLoop.Homotopic (genLoopMap (f.prodMap g) (a, b) r)
        (genLoopMap (f.prodMap g) (a, b) r') := Quotient.exact hxy
    have h1 := hf.1 (show homotopyGroupMap N f a ⟦genLoopMap ContinuousMap.fst (a, b) r⟧ =
        homotopyGroupMap N f a ⟦genLoopMap ContinuousMap.fst (a, b) r'⟧ from
      Quotient.sound (homotopic_comp ContinuousMap.fst hh))
    have h2 := hg.1 (show homotopyGroupMap N g b ⟦genLoopMap ContinuousMap.snd (a, b) r⟧ =
        homotopyGroupMap N g b ⟦genLoopMap ContinuousMap.snd (a, b) r'⟧ from
      Quotient.sound (homotopic_comp ContinuousMap.snd hh))
    have := homotopic_loopPair (Quotient.exact h1) (Quotient.exact h2)
    rw [loopPair_fst_snd, loopPair_fst_snd] at this
    exact Quotient.sound this
  · intro y
    induction y using Quotient.inductionOn with | h s => ?_
    obtain ⟨x₁, hx₁⟩ := hf.2 ⟦genLoopMap ContinuousMap.fst (f a, g b) s⟧
    obtain ⟨x₂, hx₂⟩ := hg.2 ⟦genLoopMap ContinuousMap.snd (f a, g b) s⟧
    induction x₁ using Quotient.inductionOn with | h p => ?_
    induction x₂ using Quotient.inductionOn with | h q => ?_
    refine ⟨⟦loopPair p q⟧, ?_⟩
    change ⟦genLoopMap (f.prodMap g) (a, b) (loopPair p q)⟧ = _
    rw [genLoopMap_prodMap_loopPair]
    have := homotopic_loopPair (Quotient.exact hx₁) (Quotient.exact hx₂)
    have e : loopPair (a := f a) (b := g b) (genLoopMap ContinuousMap.fst (f a, g b) s)
        (genLoopMap ContinuousMap.snd (f a, g b) s) = s := loopPair_fst_snd s
    exact Quotient.sound (e ▸ this)

/-- **Products of weak homotopy equivalences are weak homotopy equivalences.** -/
theorem IsWeakHomotopyEquivalence.prodMap {f : C(A, A')} {g : C(B, B')}
    (hf : IsWeakHomotopyEquivalence f) (hg : IsWeakHomotopyEquivalence g) :
    IsWeakHomotopyEquivalence (f.prodMap g) :=
  ⟨bijective_zerothMap_prodMap hf.1 hg.1, fun n x =>
    bijective_homotopyGroupMap_prodMap x.1 x.2 (hf.2 n x.1) (hg.2 n x.2)⟩

end Top

namespace SSetW

open ProdSimplex

/-- **Products of weak equivalences of simplicial sets are weak equivalences.** -/
theorem isWeakEquivalence_tensorHom {X X' Y Y' : SSet.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ⊗ₘ g) := by
  have c := (isCTHomeo_coord X Y).isWeakHomotopyEquivalence
  have c' := (isCTHomeo_coord X' Y').isWeakHomotopyEquivalence
  have hsq : (⟨coord X' Y', continuous_coord X' Y'⟩ : C(_, _)).comp (SSet.toTop.map (f ⊗ₘ g)).hom =
      ((SSet.toTop.map f).hom.prodMap (SSet.toTop.map g).hom).comp
        ⟨coord X Y, continuous_coord X Y⟩ := by
    ext z <;> simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.prodMap_apply] <;> rw [coord_naturality]
  have h := (IsWeakHomotopyEquivalence.prodMap hf hg).comp c
  rw [← hsq] at h
  exact IsWeakHomotopyEquivalence.of_comp_left c' h

/-- `X ↦ X × K` preserves weak equivalences. -/
theorem isWeakEquivalence_whiskerRight {X X' : SSet.{u}} {f : X ⟶ X'} (hf : IsWeakEquivalence f)
    (K : SSet.{u}) : IsWeakEquivalence (f ▷ K) := by
  have := isWeakEquivalence_tensorHom hf (isWeakEquivalence_id K)
  rwa [tensorHom_id] at this

/-- `X ↦ K × X` preserves weak equivalences. -/
theorem isWeakEquivalence_whiskerLeft {X X' : SSet.{u}} {f : X ⟶ X'} (hf : IsWeakEquivalence f)
    (K : SSet.{u}) : IsWeakEquivalence (K ◁ f) := by
  have := isWeakEquivalence_tensorHom (isWeakEquivalence_id K) hf
  rwa [id_tensorHom] at this

end SSetW

end StableAdams.GammaSpaceHomotopyTheory
