module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.FibrationProjection
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.MapHom
import StableAdams.Tactic.Extensions

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory.Whitehead

noncomputable section
universe u

namespace StableAdams.FiberQuotientStableEquivalence

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Set X) (a : A) (y : Y) (f : C(X, Y)) (hf : ∀ x ∈ A, f x = y)

def collapseLoop {n : ℕ} (z : RelGenLoop n X A a) : Ω^ (Fin n) Y y :=
  ⟨f.comp z.val, fun w hw ↦ hf _ (z.property.1 w hw)⟩

@[simp]
theorem collapseLoop_apply {n : ℕ} (z : RelGenLoop n X A a) (w : I^Fin n) :
    collapseLoop A a y f hf z w = f (z.val w) := rfl

theorem collapseLoop_homotopic {n : ℕ} {z z' : RelGenLoop n X A a}
    (h : RelGenLoop.Homotopic z z') :
    GenLoop.Homotopic (collapseLoop A a y f hf z) (collapseLoop A a y f hf z') := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun sz ↦ f (H sz), f.continuous.comp H.continuous⟩, ?_, ?_⟩, ?_⟩
  · intro w
    exact congrArg f (H.map_zero_left w)
  · intro w
    exact congrArg f (H.map_one_left w)
  · intro s w hw
    exact (hf _ ((H.prop s).1 w hw)).trans (hf _ (z.property.1 w hw)).symm

def collapse {n : ℕ} : RelHomotopyGroup n X A a → HomotopyGroup (Fin n) Y y :=
  Quotient.map (collapseLoop A a y f hf) (fun {_ _} h ↦ collapseLoop_homotopic A a y f hf h)

@[simp]
theorem collapse_mk {n : ℕ} (z : RelGenLoop n X A a) :
    collapse A a y f hf ⟦z⟧ = ⟦collapseLoop A a y f hf z⟧ := rfl

theorem collapse_project_eq {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (b : B) (e : fiber p b) {n : ℕ} :
    collapse (fiber p b) e b p (fun _ h ↦ h) (n := n) = project p e := rfl

def collapsePairMap :
    StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.BasedPairMap A (fiber f y) a ⟨a.1, hf a a.property⟩ where
  toContinuousMap := ContinuousMap.id X
  mapsTo' := fun _ hx ↦ hf _ hx
  map_basepoint' := rfl

def collapseHom (n : ℕ) :
    RelHomotopyGroup (n + 2) X A a →* HomotopyGroup (Fin (n + 2)) Y y :=
  (projectHom f ⟨a.1, hf a a.property⟩ n).comp
    (StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.mapHom n (collapsePairMap A a y f hf))

section Naturality

variable {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
  {A' : Set X'} {a' : A'} (y' : Y') (f' : C(X', Y'))
  (hf' : ∀ x ∈ A', f' x = y')
  (r : StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.BasedPairMap A A' a a')
  (g : C(Y, Y')) (hg : g y = y')
  (comm : f'.comp r.toContinuousMap = g.comp f)

include comm in
theorem collapse_pair_natural {n : ℕ} (z : RelHomotopyGroup n X A a) :
    collapse A' a' y' f' hf'
        (StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.map r z) =
      StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.HomotopyGroup.map g hg (collapse A a y f hf z) := by
  induction z using Quotient.inductionOn with
  | h z =>
    apply congrArg (Quotient.mk _)
    apply GenLoop.ext
    intro w
    exact congrArg (fun h : C(X, Y') ↦ h (z.val w)) comm

end Naturality

end StableAdams.FiberQuotientStableEquivalence
