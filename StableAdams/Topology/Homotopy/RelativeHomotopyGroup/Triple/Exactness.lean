module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.Maps
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.BoundaryFaces
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.MapHom
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.BottomKernel
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.MiddleKernel
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.TopKernel
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Compression
import StableAdams.Topology.Homotopy.Cube.BoundaryHEPTimeFirst
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness of the relative cube sequence of a triple

For based inclusions `A₀ = B ⊆ A₁ = A ⊆ A₂ = X` (`X : Type u`, `b ∈ B`), with the literal
pairs `(A₁, A₀) = (↥A, B_A, b_A)`, `(A₂, A₀) = (X, B, b)`, `(A₂, A₁) = (X, A, a)`, the actual maps

  `π_j(A₁,A₀) --I--> π_j(A₂,A₀) --Q--> π_j(A₂,A₁) --j∂--> π_{j-1}(A₁,A₀) --I--> π_{j-1}(A₂,A₀)`

(pair inclusion, identity pair map, `j ∘ ∂`), as homomorphisms of the public relative
groups, are exact at the three interior terms for `j = n + 3 ≥ 3` (`Function.MulExact`; the
degree-two term `π_{n+2}(A₁, A₀)` is the possibly nonabelian group), and natural in strict based
maps of triples.

Route: the pointed-set kernel calculations are
`middle_iff`, `top_iff`, `bottom_iff` (in the StableAdams.CubicalRelativeHomotopy cube model), which are conditional on
(i) the full-boundary compression implication and (ii) the source-boundary extension property.
Here (ii) is `StableAdams.CubeBoundaryHomotopyExtension.timeFirstExtension`, and (i) is the
public compression criterion transported along the model bridge `bridge` (StableAdams.CubicalRelativeHomotopy and the public
model have literally the same cube sets: `relGenLoop_eq`; the bridge is the identity on
representatives and carries `I`, `Q`, `Δ` to the public maps: `bridge_I`, `bridge_Q`,
`bridge_Delta`). No contractibility of `A₀` and no cofibration hypothesis is used.
-/

set_option autoImplicit false

open scoped unitInterval Topology Topology.Homotopy

universe u v

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram.Triple

open StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

/-! ### The model bridge StableAdams.CubicalRelativeHomotopy ↔ public -/

theorem boundaryJar_eq (n : ℕ) :
    StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar n = StableAdams.GammaSpaceHomotopyTheory.Whitehead.Cube.boundaryJar n := by
  cases n <;> rfl

theorem relGenLoop_eq (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (a : A) :
    StableAdams.CubicalRelativeHomotopy.RelGenLoop n X A a = StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelGenLoop n X A a := by
  unfold StableAdams.CubicalRelativeHomotopy.RelGenLoop StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelGenLoop
  rw [boundaryJar_eq]

section Bridge

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

theorem memW {g : C(I^ Fin n, X)} (hg : g ∈ StableAdams.CubicalRelativeHomotopy.RelGenLoop n X A a) :
    g ∈ StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelGenLoop n X A a := by
  rw [← relGenLoop_eq]; exact hg

theorem memS {g : C(I^ Fin n, X)} (hg : g ∈ StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelGenLoop n X A a) :
    g ∈ StableAdams.CubicalRelativeHomotopy.RelGenLoop n X A a := by
  rw [relGenLoop_eq]; exact hg

/-- A StableAdams.CubicalRelativeHomotopy cube as a public cube (same map). -/
def toW (f : StableAdams.CubicalRelativeHomotopy.RelGenLoop n X A a) : StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelGenLoop n X A a :=
  ⟨f.1, memW f.2⟩

/-- A public cube as a StableAdams.CubicalRelativeHomotopy cube (same map). -/
def ofW (f : StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelGenLoop n X A a) : StableAdams.CubicalRelativeHomotopy.RelGenLoop n X A a :=
  ⟨f.1, memS f.2⟩

/-- **The bridge** `π_rel^{StableAdams.CubicalRelativeHomotopy} n X A a ≃ π_rel n X A a`, the identity on representatives. -/
def bridge (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (a : A) :
    StableAdams.CubicalRelativeHomotopy.RelHomotopyGroup n X A a ≃ StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup n X A a :=
  Quotient.congr ⟨toW, ofW, fun _ => rfl, fun _ => rfl⟩ fun _ _ =>
    ⟨fun ⟨H⟩ => ⟨⟨H.toHomotopy, fun s => memW (H.prop s)⟩⟩,
      fun ⟨H⟩ => ⟨⟨H.toHomotopy, fun s => memS (H.prop s)⟩⟩⟩

theorem bridge_mk (f : StableAdams.CubicalRelativeHomotopy.RelGenLoop n X A a) :
    bridge n X A a ⟦f⟧ = ⟦toW f⟧ := rfl

theorem bridge_const :
    bridge n X A a ⟦StableAdams.CubicalRelativeHomotopy.RelGenLoop.const⟧ = ⟦StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelGenLoop.const⟧ := rfl

theorem bridge_symm_mk (f : StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelGenLoop n X A a) :
    (bridge n X A a).symm ⟦f⟧ = ⟦ofW f⟧ := rfl

end Bridge

/-! ### Discharging the two inputs -/

/-- The full-boundary compression implication, from the public criterion. -/
theorem compression {Z : Type u} [TopologicalSpace Z] (S : Set Z) (s : S) :
    StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel.Compression S s := by
  intro d f hf
  have h' : (⟦toW f⟧ : StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup d Z S s) =
      ⟦StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelGenLoop.const⟧ := by
    rw [← bridge_mk, ← bridge_const]; exact congrArg _ hf
  obtain ⟨g, hg, hH⟩ := RelHomotopyGroup.compression_criterion_2 d Z S s (toW f) h'
  exact ⟨g, fun y => hg ⟨y, rfl⟩, hH⟩

/-- The source-boundary extension property, from the time-first extension. -/
theorem sourceExt (Y : Type u) [TopologicalSpace Y] (m : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel.SourceExt Y m :=
  fun F h hh => StableAdams.CubeBoundaryHomotopyExtension.timeFirstExtension.{u} m Y F h hh

/-! ### The public-model maps of the triple -/

section Maps

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (b : B)

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested

/-- The pair inclusion `(A₁, A₀) → (A₂, A₀)`, ambient map the subtype inclusion. -/
def iotaW : BasedPairMap (BA A B) B (bA A B h b) b where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo' := fun _ hz => hz
  map_basepoint' := rfl

/-- The pair map `(A₂, A₀) → (A₂, A₁)`, ambient map the identity. -/
def qW : BasedPairMap B A b (aPt A B h b) where
  toContinuousMap := ContinuousMap.id X
  mapsTo' := fun _ hx => h hx
  map_basepoint' := rfl

/-- `I`. -/
def homI (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup (n + 2) A (BA A B) (bA A B h b) →*
      StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup (n + 2) X B b :=
  RelHomotopyGroup.mapHom n (iotaW A B h b)

/-- `Q`. -/
def homQ (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup (n + 2) X B b →*
      StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup (n + 2) X A (aPt A B h b) :=
  RelHomotopyGroup.mapHom n (qW A B h b)

/-- `j ∂ : π_{n+3}(A₂, A₁) → π_{n+2}(A₁) → π_{n+2}(A₁, A₀)`. -/
def homD (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup (n + 3) X A (aPt A B h b) →*
      StableAdams.GammaSpaceHomotopyTheory.Whitehead.RelHomotopyGroup (n + 2) A (BA A B) (bA A B h b) :=
  (RelHomotopyGroup.jStarHom n A (BA A B) (bA A B h b)).comp
    (RelHomotopyGroup.bdHom (n + 1) X A (aPt A B h b))

theorem bridge_I (d : ℕ) (x : StableAdams.CubicalRelativeHomotopy.RelHomotopyGroup d A (BA A B) (bA A B h b)) :
    bridge d X B b (Imap A B h b d x) =
      RelHomotopyGroup.map (iotaW A B h b) (bridge d A (BA A B) (bA A B h b) x) := by
  induction x using Quotient.inductionOn with | h p => rfl

theorem bridge_Q (d : ℕ) (x : StableAdams.CubicalRelativeHomotopy.RelHomotopyGroup d X B b) :
    bridge d X A (aPt A B h b) (Qmap A B h b d x) =
      RelHomotopyGroup.map (qW A B h b) (bridge d X B b x) := by
  induction x using Quotient.inductionOn with | h p => rfl

theorem bridge_Delta (n : ℕ) (x : StableAdams.CubicalRelativeHomotopy.RelHomotopyGroup (n + 3) X A (aPt A B h b)) :
    bridge (n + 2) A (BA A B) (bA A B h b) (Delta A B h b (n + 2) x) =
      homD A B h b n (bridge (n + 3) X A (aPt A B h b) x) := by
  induction x using Quotient.inductionOn with | h p => rfl

end Maps

/-! ### Exactness -/

section Exact

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (b : B)

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel

theorem bridge_eq_one_iff {d : ℕ} {Y : Type u} [TopologicalSpace Y] {S : Set Y} {s : S}
    (x : StableAdams.CubicalRelativeHomotopy.RelHomotopyGroup (d + 2) Y S s) :
    bridge (d + 2) Y S s x = 1 ↔ x = ⟦StableAdams.CubicalRelativeHomotopy.RelGenLoop.const⟧ := by
  rw [RelHomotopyGroup.one_def, ← bridge_const]
  exact (bridge (d + 2) Y S s).apply_eq_iff_eq

/-- Exactness at `π_{n+3}(A₂, A₀)`: `ker Q = im I`. -/
theorem exact_middle (n : ℕ) : Function.MulExact (homI A B h b (n + 1)) (homQ A B h b (n + 1)) := by
  intro y
  obtain ⟨x, rfl⟩ := (bridge (n + 3) X B b).surjective y
  have key := middle_iff A B h b (compression A (aPt A B h b)) (n + 2) x
  change RelHomotopyGroup.map (qW A B h b) _ = 1 ↔ _
  rw [← bridge_Q, bridge_eq_one_iff, key]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨bridge _ _ _ _ z, (bridge_I A B h b (n + 3) z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨(bridge _ _ _ _).symm z, (bridge (n + 3) X B b).injective ?_⟩
    rw [bridge_I, Equiv.apply_symm_apply]; exact hz

/-- Exactness at `π_{n+3}(A₂, A₁)`: `ker (j∂) = im Q`. -/
theorem exact_top (n : ℕ) : Function.MulExact (homQ A B h b (n + 1)) (homD A B h b n) := by
  intro y
  obtain ⟨x, rfl⟩ := (bridge (n + 3) X A (aPt A B h b)).surjective y
  have key := top_iff A B h b (compression _ (bA A B h b)) (fun m _ => sourceExt X m) (n + 1) x
  rw [← bridge_Delta, bridge_eq_one_iff, key]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨bridge _ _ _ _ z, (bridge_Q A B h b (n + 3) z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨(bridge _ _ _ _).symm z, (bridge (n + 3) X A (aPt A B h b)).injective ?_⟩
    rw [bridge_Q, Equiv.apply_symm_apply]; exact hz

/-- Exactness at `π_{n+2}(A₁, A₀)` (possibly nonabelian when `n = 0`): `ker I = im (j∂)`. -/
theorem exact_bottom (n : ℕ) : Function.MulExact (homD A B h b n) (homI A B h b n) := by
  intro y
  obtain ⟨x, rfl⟩ := (bridge (n + 2) A (BA A B) (bA A B h b)).surjective y
  have key := bottom_iff A B h b (fun d _ => sourceExt A d) (fun d _ => sourceExt X d) (n + 2) x
  change RelHomotopyGroup.map (iotaW A B h b) _ = 1 ↔ _
  rw [← bridge_I, bridge_eq_one_iff, key]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨bridge _ _ _ _ z, (bridge_Delta A B h b n z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨(bridge _ _ _ _).symm z, (bridge (n + 2) A (BA A B) (bA A B h b)).injective ?_⟩
    rw [bridge_Delta, Equiv.apply_symm_apply]; exact hz

end Exact

/-! ### Naturality in strict based maps of triples -/

section Natural

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested

variable {X : Type u} [TopologicalSpace X] {A B : Set X} {h : B ⊆ A} {b : B}
  {X' : Type v} [TopologicalSpace X'] {A' B' : Set X'} {h' : B' ⊆ A'} {b' : B'}

/-- A strict based map of triples `(X, A, B, b) → (X', A', B', b')`. -/
structure TripleMap (A B : Set X) (b : B) (A' B' : Set X') (b' : B') where
  /-- ambient map -/
  f : C(X, X')
  mapsA : Set.MapsTo f A A'
  mapsB : Set.MapsTo f B B'
  base : f b = b'

variable (F : TripleMap A B b A' B' b')

/-- The map of `(A₂, A₀)` pairs. -/
def TripleMap.mapM : BasedPairMap B B' b b' := ⟨F.f, F.mapsB, F.base⟩

/-- The map of `(A₂, A₁)` pairs. -/
def TripleMap.mapN : BasedPairMap A A' (aPt A B h b) (aPt A' B' h' b') := ⟨F.f, F.mapsA, F.base⟩

/-- The map of `(A₁, A₀)` pairs: ambient map the restriction `f_A`. -/
def TripleMap.mapL :
    BasedPairMap (BA A B) (BA A' B') (bA A B h b) (bA A' B' h' b') where
  toContinuousMap := (F.mapN (h := h) (h' := h')).subspaceMap
  mapsTo' := fun _ hz => F.mapsB hz
  map_basepoint' := Subtype.ext F.base

theorem natural_I (n : ℕ) :
    (RelHomotopyGroup.mapHom n F.mapM).comp (homI A B h b n) =
      (homI A' B' h' b' n).comp (RelHomotopyGroup.mapHom n (F.mapL (h := h) (h' := h'))) := by
  ext x; induction x using Quotient.inductionOn with | h p => rfl

theorem natural_Q (n : ℕ) :
    (RelHomotopyGroup.mapHom n (F.mapN (h := h) (h' := h'))).comp (homQ A B h b n) =
      (homQ A' B' h' b' n).comp (RelHomotopyGroup.mapHom n F.mapM) := by
  ext x; induction x using Quotient.inductionOn with | h p => rfl

theorem natural_D (n : ℕ) :
    (RelHomotopyGroup.mapHom n (F.mapL (h := h) (h' := h'))).comp (homD A B h b n) =
      (homD A' B' h' b' n).comp (RelHomotopyGroup.mapHom (n + 1) (F.mapN (h := h) (h' := h'))) := by
  ext x; induction x using Quotient.inductionOn with | h p => rfl

end Natural



end StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram.Triple
