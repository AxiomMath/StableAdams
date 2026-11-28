module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.Order.CompletePartialOrder
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic closure lemmas for anodyne extensions of simplicial sets

* `anod_chain`: if `S₀ ≤ S₁ ≤ ⋯` are subcomplexes of `Z` with union `Z` and every step
  `Sₙ ⊆ Sₙ₊₁` is anodyne, then `S₀ ⊆ Z` is anodyne (a transfinite composition of shape `ℕ`);
* `anod_attach`: **attaching a family of anodyne extensions**. Let `X ≤ Z'` be subcomplexes of
  `Z` and `πᵢ : Pᵢ ⟶ Z` maps with anodyne `Qᵢ ⊆ Pᵢ` such that `πᵢ⁻¹(X) = Qᵢ`,
  `Z' = X ∪ ⋃ range πᵢ`, and the `πᵢ` are jointly injective off the `Qᵢ`. Then `X ⊆ Z'` is
  anodyne. (This is the pushout of `∐ Qᵢ ⊆ ∐ Pᵢ`; the proof constructs the lifts directly.)
* `anod_iff_range`: a monomorphism is anodyne iff the inclusion of its range is;
* `wcontr_of_weak'`: weak contractibility is transported forward along weak equivalences.
-/

open CategoryTheory Limits MorphismProperty Simplicial Opposite HomotopicalAlgebra

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet

/-! ### Transfinite chains of subcomplexes -/

section Chain

variable {Z : SSet.{u}} (S : ℕ → Z.Subcomplex) (hS : Monotone S)

/-- A monotone sequence of subcomplexes with union `⊤`, as a transfinite composition. -/
noncomputable def chainTC (htop : ⨆ n, S n = ⊤) :
    CategoryTheory.TransfiniteCompositionOfShape ℕ (S 0).ι where
  F := hS.functor ⋙ Subcomplex.toSSetFunctor
  isoBot := Iso.refl _
  incl :=
    { app := fun n => (S n).ι
      naturality := fun _ _ _ => rfl }
  isColimit :=
    IsColimit.ofIsoColimit (isColimitOfPreserves Subcomplex.toSSetFunctor
      (Preorder.colimitCoconeOfIsLUB hS.functor (pt := ⊤)
        (by rw [← htop]; apply isLUB_iSup)).isColimit)
        (Cocone.ext (Subcomplex.topIso _))
  fac := Category.id_comp _

/-- **Chains of anodyne inclusions**: `S₀ ⊆ Z` is anodyne. -/
theorem anod_chain (htop : ⨆ n, S n = ⊤)
    (hstep : ∀ n, anodyneExtensions (Subcomplex.homOfLE (hS (Nat.le_succ n)))) :
    anodyneExtensions (S 0).ι :=
  transfiniteCompositionsOfShape_le anodyneExtensions ℕ _
    ⟨{ chainTC S hS htop with
      map_mem := fun j _ => hstep j }⟩

end Chain

/-! ### Attaching a family of anodyne extensions -/

section Attach

variable {Z : SSet.{u}} (X Z' : Z.Subcomplex) {ι : Type u} (P : ι → SSet.{u})
  (Q : ∀ i, (P i).Subcomplex) (π : ∀ i, P i ⟶ Z)

/-- The hypotheses of `anod_attach`. -/
structure AttachData : Prop where
  /-- `Qᵢ` lands in `X` -/
  sub : ∀ i U (p : (P i).obj U), p ∈ (Q i).obj U → (π i).app U p ∈ X.obj U
  /-- `πᵢ⁻¹(X) ⊆ Qᵢ` -/
  pre : ∀ i U (p : (P i).obj U), (π i).app U p ∈ X.obj U → p ∈ (Q i).obj U
  /-- `Z' = X ∪ ⋃ range πᵢ` -/
  cover : ∀ U (z : Z.obj U), z ∈ Z'.obj U ↔ z ∈ X.obj U ∨ ∃ i p, (π i).app U p = z
  /-- joint injectivity off the `Qᵢ` -/
  inj : ∀ i i' U (p : (P i).obj U) (p' : (P i').obj U), p ∉ (Q i).obj U → p' ∉ (Q i').obj U →
    (π i).app U p = (π i').app U p' → i = i' ∧ HEq p p'

variable {X Z' P Q π}

lemma AttachData.mem (h : AttachData X Z' P Q π) (i : ι) U (p : (P i).obj U) :
    (π i).app U p ∈ Z'.obj U :=
  (h.cover U _).2 (Or.inr ⟨i, p, rfl⟩)

/-- The factorization of `πᵢ` through `Z'`. -/
def πZ (h : AttachData X Z' P Q π) (i : ι) : P i ⟶ (Z' : SSet.{u}) :=
  Subcomplex.lift (π i) (by
    rintro U _ ⟨p, rfl⟩
    exact h.mem i U p)

/-- The restriction of `πᵢ` to `Qᵢ → X`. -/
def πX (h : AttachData X Z' P Q π) (i : ι) : (Q i : SSet.{u}) ⟶ (X : SSet.{u}) :=
  Subcomplex.lift ((Q i).ι ≫ π i) (by
    rintro U _ ⟨p, rfl⟩
    exact h.sub i U p.1 p.2)

lemma AttachData.ex (h : AttachData X Z' P Q π) U (z : (Z' : SSet.{u}).obj U)
    (hx : z.1 ∉ X.obj U) : ∃ ip : Σ i, (P i).obj U, (π ip.1).app U ip.2 = z.1 := by
  obtain ⟨i, p, hp⟩ := ((h.cover U z.1).1 z.2).resolve_left hx
  exact ⟨⟨i, p⟩, hp⟩

section Lift

attribute [local instance] Classical.propDecidable

variable (h : AttachData X Z' P Q π) {E B : SSet.{u}} (pr : E ⟶ B)
  (hl : ∀ i, HasLiftingProperty (Q i).ι pr)
  {hXZ : X ≤ Z'} (t : (X : SSet.{u}) ⟶ E) (b : (Z' : SSet.{u}) ⟶ B)
  (sq : t ≫ pr = Subcomplex.homOfLE hXZ ≫ b)

include sq in
lemma attach_sq (i : ι) : CommSq (πX h i ≫ t) (Q i).ι pr (πZ h i ≫ b) := by
  constructor
  rw [Category.assoc, sq]
  rfl

/-- The lift on the `i`-th cell. -/
noncomputable def cellLift (i : ι) : P i ⟶ E :=
  haveI := hl i
  (attach_sq h pr t b sq i).lift

lemma cellLift_fac_left (i : ι) : (Q i).ι ≫ cellLift h pr hl t b sq i = πX h i ≫ t := by
  have := hl i
  exact (attach_sq h pr t b sq i).fac_left

lemma cellLift_fac_right (i : ι) : cellLift h pr hl t b sq i ≫ pr = πZ h i ≫ b := by
  have := hl i
  exact (attach_sq h pr t b sq i).fac_right

lemma cellLift_q (i : ι) U (p : (P i).obj U) (hp : p ∈ (Q i).obj U) :
    (cellLift h pr hl t b sq i).app U p = t.app U ⟨(π i).app U p, h.sub i U p hp⟩ :=
  congrArg (fun g => g.app U ⟨p, hp⟩) (cellLift_fac_left h pr hl t b sq i)

/-- The global lift, levelwise. -/
noncomputable def gLiftApp (U : SimplexCategoryᵒᵖ) (z : (Z' : SSet.{u}).obj U) : E.obj U :=
  if hx : z.1 ∈ X.obj U then t.app U ⟨z.1, hx⟩
  else (cellLift h pr hl t b sq (h.ex U z hx).choose.1).app U (h.ex U z hx).choose.2

lemma gLiftApp_of_mem (U : SimplexCategoryᵒᵖ) (z : (Z' : SSet.{u}).obj U) (hx : z.1 ∈ X.obj U) :
    gLiftApp h pr hl t b sq U z = t.app U ⟨z.1, hx⟩ := by
  unfold gLiftApp; rw [dite_eq_left_of_eq_true (eq_true hx)]

/-- On a cell: the value is the cell lift. -/
lemma gLiftApp_cell (U : SimplexCategoryᵒᵖ) (z : (Z' : SSet.{u}).obj U) (i : ι) (p : (P i).obj U)
    (hp : (π i).app U p = z.1) :
    gLiftApp h pr hl t b sq U z = (cellLift h pr hl t b sq i).app U p := by
  by_cases hx : z.1 ∈ X.obj U
  · rw [gLiftApp_of_mem h pr hl t b sq U z hx, cellLift_q h pr hl t b sq i U p
      (h.pre i U p (hp ▸ hx))]
    congr 1
    exact Subtype.ext hp.symm
  · unfold gLiftApp
    rw [dite_eq_right_of_eq_false (eq_false hx)]
    have hs := (h.ex U z hx).choose_spec
    have hpq : p ∉ (Q i).obj U := fun hq => hx (hp ▸ h.sub i U p hq)
    have hpq' : (h.ex U z hx).choose.2 ∉ (Q (h.ex U z hx).choose.1).obj U :=
      fun hq => hx (hs ▸ h.sub _ U _ hq)
    obtain ⟨e1, e2⟩ := h.inj _ i U _ p hpq' hpq (hs.trans hp.symm)
    revert e2
    generalize (h.ex U z hx).choose = ip at e1 ⊢
    obtain ⟨i', p'⟩ := ip
    simp only at e1
    subst e1
    intro e2
    rw [eq_of_heq e2]

/-- **The global lift** `Z' ⟶ E`. -/
noncomputable def gLift : (Z' : SSet.{u}) ⟶ E where
  app U := ↾(gLiftApp h pr hl t b sq U)
  naturality U V φ := by
    ext z
    change gLiftApp h pr hl t b sq V ((Z' : SSet.{u}).map φ z) =
      E.map φ (gLiftApp h pr hl t b sq U z)
    by_cases hx : z.1 ∈ X.obj U
    · rw [gLiftApp_of_mem h pr hl t b sq U z hx,
        gLiftApp_of_mem h pr hl t b sq V ((Z' : SSet.{u}).map φ z) (show _ from X.map φ hx)]
      exact (NatTrans.naturality_apply t φ ⟨z.1, hx⟩)
    · obtain ⟨⟨i, p⟩, hp⟩ := h.ex U z hx
      rw [gLiftApp_cell h pr hl t b sq U z i p hp,
        gLiftApp_cell h pr hl t b sq V _ i ((P i).map φ p)
          (by rw [NatTrans.naturality_apply (π i) φ p, hp]; rfl)]
      exact NatTrans.naturality_apply (cellLift h pr hl t b sq i) φ p

lemma gLift_fac_left : Subcomplex.homOfLE hXZ ≫ gLift h pr hl t b sq = t := by
  ext U x
  exact gLiftApp_of_mem h pr hl t b sq U _ x.2

lemma gLift_fac_right : gLift h pr hl t b sq ≫ pr = b := by
  ext U z
  change pr.app U (gLiftApp h pr hl t b sq U z) = b.app U z
  by_cases hx : z.1 ∈ X.obj U
  · rw [gLiftApp_of_mem h pr hl t b sq U z hx]
    exact congrArg (fun g => g.app U ⟨z.1, hx⟩) sq
  · obtain ⟨⟨i, p⟩, hp⟩ := h.ex U z hx
    rw [gLiftApp_cell h pr hl t b sq U z i p hp]
    have := congrArg (fun g => g.app U p) (cellLift_fac_right h pr hl t b sq i)
    refine this.trans ?_
    change b.app U ((πZ h i).app U p) = b.app U z
    congr 1
    exact Subtype.ext hp

end Lift

/-- **Attaching anodyne extensions along a jointly injective family** gives an anodyne
extension. -/
theorem anod_attach (hXZ : X ≤ Z') (h : AttachData X Z' P Q π) (hQ : ∀ i, anodyneExtensions (Q i).ι) :
    anodyneExtensions (Subcomplex.homOfLE hXZ) := by
  intro E B pr hpr
  have hl : ∀ i, HasLiftingProperty (Q i).ι pr := fun i => hQ i pr hpr
  refine ⟨fun {t b} sq => CommSq.HasLift.mk' ⟨gLift h pr hl t b sq.w, gLift_fac_left h pr hl t b sq.w,
    gLift_fac_right h pr hl t b sq.w⟩⟩

end Attach

/-! ### Monomorphisms and their ranges -/

noncomputable def arrowIso_range {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk (Subcomplex.range f).ι :=
  Arrow.isoMk (asIso (Subcomplex.toRange f)) (Iso.refl _) (by simp)

lemma anod_iff_range {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    anodyneExtensions f ↔ anodyneExtensions (Subcomplex.range f).ι :=
  anodyneExtensions.arrow_mk_iso_iff (arrowIso_range f)

/-- For monos `f ≫ g`, `g`, the comparison of ranges is `f` up to isomorphism. -/
noncomputable def arrowIso_range_le {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) [Mono f] [Mono g] :
    CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk (Subcomplex.homOfLE (show Subcomplex.range (f ≫ g) ≤ Subcomplex.range g by
      rintro U _ ⟨a, rfl⟩; exact ⟨f.app U a, rfl⟩)) :=
  Arrow.isoMk (asIso (Subcomplex.toRange (f ≫ g))) (asIso (Subcomplex.toRange g)) (by
    ext U a
    rfl)

/-! ### Weak contractibility -/

theorem wcontr_of_weak' {X Y : SSet.{u}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f)
    (hX : SignedWordHammockDiagram.ThmA.WContr X) : SignedWordHammockDiagram.ThmA.WContr Y := by
  have e : SignedWordHammockDiagram.ThmA.toPt X = f ≫ SignedWordHammockDiagram.ThmA.toPt Y :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold SignedWordHammockDiagram.ThmA.WContr at *
  rw [e] at hX
  exact SSetW.IsWeakEquivalence.of_comp_right hf hX

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
