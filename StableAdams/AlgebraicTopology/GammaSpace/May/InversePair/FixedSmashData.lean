module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.InternalCategory
public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Continuous fixed-smash action data

Continuous fixed-smash action data: pointed compactly generated spaces `Vᵢ` with right actions of
topological monoids `Mᵢ` preserving basepoints, `V₀ = M₀ = ∗`, continuous strictly associative and
unital object tensors `Vᵢ × Vⱼ → V_{i+j}` collapsing `∗ × Vⱼ` and `Vᵢ × ∗` for positive ranks (hence
factoring continuously through the pointed smash `Vᵢ ∧ Vⱼ`), compatible continuous monoid tensors,
and symmetries with a fixed invertible label `s_{i,j} ∈ M_{i+j}` independent of the objects. As for
graded topological permutative categories the data are recorded as a continuous internal permutative
category (compactly generated, no separation axiom, no basepoint or identity cofibration condition)
together with homeomorphisms `Ob ≃ ∐ Vᵢ`, `Mor ≃ ∐ Vᵢ ×_k Mᵢ` under which all structure maps are the
displayed action-category formulas; the strict monoidal and symmetry identities (naturality,
symmetry, unit, hexagon) are those of the permutative category. A simplicial family is a functorial
system of such data and coordinate-preserving maps.
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

open KBar

/-- A permutative category internal to compactly generated spaces (no separation axiom): tensor and
symmetry continuous out of the k-ified products. -/
structure KPermCat extends PermCat.{u}, KArrowCat.{u} where
  continuous_tensorOb : @Continuous (Ob × Ob) Ob (compactlyGenerated.{u} (Ob × Ob)) topOb
    (fun p => tensorOb p.1 p.2)
  continuous_tensorMor : @Continuous (Mor × Mor) Mor (compactlyGenerated.{u} (Mor × Mor)) topMor
    (fun p => tensorMor p.1 p.2)
  continuous_sym : @Continuous (Ob × Ob) Mor (compactlyGenerated.{u} (Ob × Ob)) topMor
    (fun p => sym p.1 p.2)

/-- **Continuous fixed-smash action data.** -/
structure FixedSmashData extends KPermCat.{u} where
  /-- the pointed spaces `Vᵢ` -/
  V : ℕ → Type u
  /-- the monoids `Mᵢ` -/
  M : ℕ → Type u
  [monM : ∀ i, Monoid (M i)]
  [topV : ∀ i, TopologicalSpace (V i)]
  [topM : ∀ i, TopologicalSpace (M i)]
  /-- the basepoints -/
  pt : ∀ i, V i
  cgV : ∀ i, UCompactlyGeneratedSpace.{u} (V i)
  subsingleton_V_zero : Subsingleton (V 0)
  subsingleton_M_zero : Subsingleton (M 0)
  continuous_mul : ∀ i, KContinuous₂ (fun g h : M i => g * h)
  /-- the right actions -/
  act : ∀ i, V i → M i → V i
  act_one : ∀ i x, act i x 1 = x
  act_mul : ∀ i x g h, act i x (g * h) = act i (act i x g) h
  act_pt : ∀ i g, act i (pt i) g = pt i
  continuous_act : ∀ i, Continuous fun p : KSpace (V i × M i) =>
    act i (show V i × M i from p).1 (show V i × M i from p).2
  /-- `Ob = ∐ Vᵢ` -/
  obEquiv : Ob ≃ₜ Σ i, V i
  /-- `Mor = ∐ Vᵢ ×_k Mᵢ` -/
  morEquiv : Mor ≃ₜ Σ i, KSpace (V i × M i)
  src_eq : ∀ m, obEquiv (src m) = ⟨(morEquiv m).1, (show V _ × M _ from (morEquiv m).2).1⟩
  tgt_eq : ∀ m, obEquiv (tgt m) =
    ⟨(morEquiv m).1, act _ (show V _ × M _ from (morEquiv m).2).1 (show V _ × M _ from (morEquiv m).2).2⟩
  ident_eq : ∀ a, morEquiv (ident a) = ⟨(obEquiv a).1, show KSpace (V _ × M _) from ((obEquiv a).2, 1)⟩
  comp_eq : ∀ f g (h : tgt f = src g) (e : (morEquiv g).1 = (morEquiv f).1),
    morEquiv (comp f g h) = ⟨(morEquiv f).1, show KSpace (V _ × M _) from
      ((show V _ × M _ from (morEquiv f).2).1,
        (show V _ × M _ from (morEquiv f).2).2 * e ▸ (show V _ × M _ from (morEquiv g).2).2)⟩
  /-- the object tensors -/
  tV : ∀ i j, V i → V j → V (i + j)
  /-- the monoid tensors -/
  tM : ∀ i j, M i → M j → M (i + j)
  tM_one : ∀ i j, tM i j 1 1 = 1
  tM_mul : ∀ i j (g g' : M i) (h h' : M j), tM i j (g * g') (h * h') = tM i j g h * tM i j g' h'
  continuous_tV : ∀ i j, Continuous fun p : KSpace (V i × V j) =>
    tV i j (show V i × V j from p).1 (show V i × V j from p).2
  continuous_tM : ∀ i j, Continuous fun p : KSpace (M i × M j) =>
    tM i j (show M i × M j from p).1 (show M i × M j from p).2
  collapse_left : ∀ i j (y : V j), 0 < i → 0 < j → tV i j (pt i) y = pt (i + j)
  collapse_right : ∀ i j (x : V i), 0 < i → 0 < j → tV i j x (pt j) = pt (i + j)
  unit_eq : obEquiv unit = ⟨0, pt 0⟩
  tensorOb_eq : ∀ a b, obEquiv (tensorOb a b) = ⟨(obEquiv a).1 + (obEquiv b).1, tV _ _ (obEquiv a).2 (obEquiv b).2⟩
  tensorMor_eq : ∀ f g, morEquiv (tensorMor f g) =
    ⟨(morEquiv f).1 + (morEquiv g).1, show KSpace (V _ × M _) from
      (tV _ _ (show V _ × M _ from (morEquiv f).2).1 (show V _ × M _ from (morEquiv g).2).1,
        tM _ _ (show V _ × M _ from (morEquiv f).2).2 (show V _ × M _ from (morEquiv g).2).2)⟩
  /-- the fixed symmetry labels `s_{i,j} ∈ M_{i+j}ˣ` -/
  s : ∀ i j, (M (i + j))ˣ
  /-- the symmetry `σ(x, y)` has label `s_{|x|,|y|}`, independent of the objects -/
  sym_eq : ∀ a b, morEquiv (sym a b) =
    ⟨(obEquiv a).1 + (obEquiv b).1, show KSpace (V _ × M _) from
      (tV _ _ (obEquiv a).2 (obEquiv b).2, (s (obEquiv a).1 (obEquiv b).1 : M _))⟩

namespace FixedSmashData

variable (P : FixedSmashData.{u})

attribute [instance] FixedSmashData.monM FixedSmashData.topV FixedSmashData.topM

/-! ### The tensor factors through the pointed smash -/

/-! ### The labels of the symmetry -/

/-- The grade of an object. -/
def grade (a : P.Ob) : ℕ := (P.obEquiv a).1

end FixedSmashData

/-! ### Maps and simplicial families -/

/-- A map of fixed-smash action data: graded pointed continuous maps of the spaces and continuous
monoid homomorphisms commuting with the actions, tensors and fixed symmetry labels. -/
structure FixedSmashHom (P Q : FixedSmashData.{u}) where
  fV : ∀ i, P.V i → Q.V i
  fM : ∀ i, P.M i →* Q.M i
  continuous_fV : ∀ i, Continuous (fV i)
  continuous_fM : ∀ i, Continuous (fM i)
  fV_pt : ∀ i, fV i (P.pt i) = Q.pt i
  fV_act : ∀ i x g, fV i (P.act i x g) = Q.act i (fV i x) (fM i g)
  fV_tV : ∀ i j x y, fV (i + j) (P.tV i j x y) = Q.tV i j (fV i x) (fV j y)
  fM_tM : ∀ i j g h, fM (i + j) (P.tM i j g h) = Q.tM i j (fM i g) (fM j h)
  fM_s : ∀ i j, fM (i + j) (P.s i j : P.M _) = (Q.s i j : Q.M _)

namespace FixedSmashHom

/-- The identity map. -/
def id (P : FixedSmashData.{u}) : FixedSmashHom P P where
  fV _ x := x
  fM _ := MonoidHom.id _
  continuous_fV _ := continuous_id
  continuous_fM _ := continuous_id
  fV_pt _ := rfl
  fV_act _ _ _ := rfl
  fV_tV _ _ _ _ := rfl
  fM_tM _ _ _ _ := rfl
  fM_s _ _ := rfl

/-- Composition. -/
def comp {P Q R : FixedSmashData.{u}} (f : FixedSmashHom P Q) (g : FixedSmashHom Q R) : FixedSmashHom P R where
  fV i x := g.fV i (f.fV i x)
  fM i := (g.fM i).comp (f.fM i)
  continuous_fV i := (g.continuous_fV i).comp (f.continuous_fV i)
  continuous_fM i := (g.continuous_fM i).comp (f.continuous_fM i)
  fV_pt i := by rw [f.fV_pt, g.fV_pt]
  fV_act i x h := by rw [f.fV_act, g.fV_act]; rfl
  fV_tV i j x y := by rw [f.fV_tV, g.fV_tV]
  fM_tM i j a b := by simp only [MonoidHom.comp_apply, f.fM_tM, g.fM_tM]
  fM_s i j := by simp only [MonoidHom.comp_apply, f.fM_s, g.fM_s]

lemma ext' {P Q : FixedSmashData.{u}} {f g : FixedSmashHom P Q} (hV : ∀ i x, f.fV i x = g.fV i x)
    (hM : ∀ i, f.fM i = g.fM i) : f = g := by
  cases f; cases g
  congr
  · exact funext fun i => funext fun x => hV i x
  · exact funext hM

end FixedSmashHom

end StableAdams.SectionedFibrationClassification
