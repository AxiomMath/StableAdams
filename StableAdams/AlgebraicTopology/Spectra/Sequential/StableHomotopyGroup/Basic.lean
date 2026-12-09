module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Map
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sequential stable homotopy groups

For a simplicial spectrum `E` and `q ∈ ℤ`,
`π_q^{seq} E = colim_n π_{q+n}(|Eₙ|, *)`, where the transition
`π_r(|Eₙ|) → π_{r+1}(|Eₙ₊₁|)` sends a cube `γ : Iʳ → |Eₙ|` to
`(x, u) ↦ αₙ(γ x)(u)`, i.e. the adjoint of the realized structure map followed by the cubical
loop shift with the loop coordinate appended last. The colimit is taken in commutative groups over
the tail `n ≥ max(0, 2 - q)` (where `q + n ≥ 2`). Maps of spectra induce maps, and `f` is a
*stable weak equivalence* when every `π_q^{seq} f` is an isomorphism.
-/

open CategoryTheory Limits Opposite Simplicial Topology
open scoped Topology.Homotopy unitInterval

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

/-! ### Based maps on homotopy groups -/

section Based

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N : Type*}

/-- Postcomposition of generalized loops by a based map. -/
def basedLoopMap (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y) (p : Ω^ N X x) : Ω^ N Y y :=
  ⟨g.comp p.1, fun z hz => by
    change g (p.1 z) = y
    rw [p.2 z hz, hg]⟩

/-- The induced map on homotopy groups of a based map. -/
def basedHomotopyGroupMap (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (basedLoopMap g hg) fun _ _ h => h.comp_continuousMap g

lemma basedLoopMap_transAt [DecidableEq N] (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y) (i : N)
    (p q : Ω^ N X x) :
    basedLoopMap g hg (GenLoop.transAt i p q) =
      GenLoop.transAt i (basedLoopMap g hg p) (basedLoopMap g hg q) := by
  apply Subtype.ext
  ext t
  change g (GenLoop.transAt i p q t) = GenLoop.transAt i _ _ t
  rw [GenLoop.transAt, GenLoop.coe_copy, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The induced group homomorphism. -/
def basedHomotopyGroupHom [DecidableEq N] [Nonempty N] (g : C(X, Y)) {x : X} {y : Y}
    (hg : g x = y) : HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := basedHomotopyGroupMap g hg
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply Quotient.sound
    change ContinuousMap.HomotopicRel _ _ _
    have : g.comp (GenLoop.const (N := N) (x := x)).1 = (GenLoop.const (N := N) (x := y)).1 := by
      ext t; exact hg
    rw [show (basedLoopMap g hg GenLoop.const).1 = g.comp GenLoop.const.1 from rfl, this]
    exact ContinuousMap.HomotopicRel.refl _
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    let i : N := Classical.arbitrary N
    have h1 := @HomotopyGroup.mul_spec N X _ x _ _ i p q
    have h2 := @HomotopyGroup.mul_spec N Y _ y _ _ i (basedLoopMap g hg p) (basedLoopMap g hg q)
    exact (congrArg (basedHomotopyGroupMap g hg) h1).trans
      ((congrArg (Quotient.mk _) (basedLoopMap_transAt g hg i q p)).trans h2.symm)

end Based

namespace Spectrum

open RealizationPiZero ProdSimplex PtSSet PtTop

variable (E : Spectrum.{u})

/-- The basepoint of `|Eₙ|`. -/
noncomputable abbrev rb (n : ℕ) : |toSSet.obj (E.E n)| := realBase (E.E n)

lemma realStruct_zero (n : ℕ) (e : |toSSet.obj (E.E n)|) : E.realStruct n (e, 0) = E.rb (n + 1) :=
  (E.realLoop n e).source

lemma realStruct_one (n : ℕ) (e : |toSSet.obj (E.E n)|) : E.realStruct n (e, 1) = E.rb (n + 1) :=
  (E.realLoop n e).target

/-- The loop shift `Iʳ → |Eₙ|` to `Iʳ⁺¹ → |Eₙ₊₁|`, `(x, u) ↦ αₙ(γ x)(u)`. -/
noncomputable def suspLoop (n r : ℕ) (p : Ω^ (Fin r) (|toSSet.obj (E.E n)|) (E.rb n)) :
    Ω^ (Fin (r + 1)) (|toSSet.obj (E.E (n + 1))|) (E.rb (n + 1)) :=
  ⟨⟨fun y => E.realStruct n (p (Fin.init y), y (Fin.last r)),
    (E.realStruct n).continuous.comp ((p.1.continuous.comp
      (continuous_pi fun j => continuous_apply (Fin.castSucc j))).prodMk
        (continuous_apply (Fin.last r)))⟩,
    fun y hy => by
      obtain ⟨j, hj⟩ := hy
      change E.realStruct n (p (Fin.init y), y (Fin.last r)) = _
      by_cases hl : j = Fin.last r
      · subst hl
        rcases hj with h | h
        · rw [h]; exact E.realStruct_zero n _
        · rw [h]; exact E.realStruct_one n _
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hl
        have hp := p.2 (Fin.init y) ⟨j', hj⟩
        change E.realStruct n (p.1 (Fin.init y), y (Fin.last r)) = _
        rw [hp]
        exact E.realStruct_base n _⟩

lemma suspLoop_apply (n r : ℕ) (p : Ω^ (Fin r) (|toSSet.obj (E.E n)|) (E.rb n))
    (y : I^(Fin (r + 1))) :
    E.suspLoop n r p y = E.realStruct n (p (Fin.init y), y (Fin.last r)) := rfl

lemma suspLoop_homotopic (n r : ℕ) {p q : Ω^ (Fin r) (|toSSet.obj (E.E n)|) (E.rb n)}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (E.suspLoop n r p) (E.suspLoop n r q) := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun ty => E.realStruct n (H (ty.1, Fin.init ty.2), ty.2 (Fin.last r))
            continuous_toFun := (E.realStruct n).continuous.comp ((H.continuous.comp
              (continuous_fst.prodMk ((continuous_pi fun j =>
                continuous_apply (Fin.castSucc j)).comp continuous_snd))).prodMk
                  ((continuous_apply (Fin.last r)).comp continuous_snd))
            map_zero_left := fun y => by simp [suspLoop_apply]
            map_one_left := fun y => by simp [suspLoop_apply]
            prop' := fun t y hy => ?_ }⟩
  obtain ⟨j, hj⟩ := hy
  change E.realStruct n (H (t, Fin.init y), y (Fin.last r)) = E.suspLoop n r p y
  rw [suspLoop_apply]
  by_cases hl : j = Fin.last r
  · subst hl
    rcases hj with h | h
    · rw [h, E.realStruct_zero, E.realStruct_zero]
    · rw [h, E.realStruct_one, E.realStruct_one]
  · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hl
    rw [H.eq_fst t ⟨j', hj⟩]
    rfl

/-- The suspension map `π_r(|Eₙ|) → π_{r+1}(|Eₙ₊₁|)`. -/
noncomputable def suspMap (n r : ℕ) :
    HomotopyGroup (Fin r) (|toSSet.obj (E.E n)|) (E.rb n) →
      HomotopyGroup (Fin (r + 1)) (|toSSet.obj (E.E (n + 1))|) (E.rb (n + 1)) :=
  Quotient.map (E.suspLoop n r) fun _ _ h => E.suspLoop_homotopic n r h

lemma init_update_zero {α : Type*} {r : ℕ} (y : Fin (r + 2) → α) (v : α) :
    Fin.init (Function.update y 0 v) = Function.update (Fin.init y) 0 v := by
  funext j
  by_cases hj : j = 0
  · subst hj; rfl
  · have : (Fin.castSucc j : Fin (r + 2)) ≠ 0 := fun e => hj (Fin.castSucc_eq_zero_iff.1 e)
    simp only [Fin.init, Function.update_apply, hj, this, ite_false]

lemma update_zero_last {α : Type*} {r : ℕ} (y : Fin (r + 2) → α) (v : α) :
    Function.update y 0 v (Fin.last (r + 1)) = y (Fin.last (r + 1)) :=
  Function.update_of_ne (Fin.last_pos).ne' _ _

lemma suspLoop_transAt (n r : ℕ) (p q : Ω^ (Fin (r + 1)) (|toSSet.obj (E.E n)|) (E.rb n)) :
    E.suspLoop n (r + 1) (GenLoop.transAt 0 p q) =
      GenLoop.transAt 0 (E.suspLoop n (r + 1) p) (E.suspLoop n (r + 1) q) := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y => ?_
  change E.realStruct n (GenLoop.transAt 0 p q (Fin.init y), y (Fin.last (r + 1))) =
    GenLoop.transAt 0 _ _ y
  rw [GenLoop.transAt, GenLoop.coe_copy, GenLoop.transAt, GenLoop.coe_copy]
  have hi : Fin.init y 0 = y 0 := rfl
  rw [hi]
  split_ifs
  · rw [suspLoop_apply, init_update_zero, update_zero_last]
  · rw [suspLoop_apply, init_update_zero, update_zero_last]

/-- The suspension homomorphism `π_{s+2}(|Eₙ|) → π_{s+3}(|Eₙ₊₁|)`. -/
noncomputable def suspHom (n s : ℕ) :
    HomotopyGroup (Fin (s + 2)) (|toSSet.obj (E.E n)|) (E.rb n) →*
      HomotopyGroup (Fin (s + 3)) (|toSSet.obj (E.E (n + 1))|) (E.rb (n + 1)) where
  toFun := E.suspMap n (s + 2)
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    apply Quotient.sound
    have : E.suspLoop n (s + 2) GenLoop.const = GenLoop.const := by
      apply Subtype.ext
      refine ContinuousMap.ext fun y => ?_
      exact E.realStruct_base n _
    rw [this]
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    have h1 := @HomotopyGroup.mul_spec (Fin (s + 2)) _ _ (E.rb n) _ _ 0 p q
    have h2 := @HomotopyGroup.mul_spec (Fin (s + 3)) _ _ (E.rb (n + 1)) _ _ 0
      (E.suspLoop n (s + 2) p) (E.suspLoop n (s + 2) q)
    exact (congrArg (E.suspMap n (s + 2)) h1).trans
      ((congrArg (Quotient.mk _) (E.suspLoop_transAt n (s + 1) q p)).trans h2.symm)

/-- The starting level `max(0, 2 - q)`. -/
def stableN0 (q : ℤ) : ℕ := (2 - q).toNat

/-- The starting degree offset: `q + n₀ = s₀ + 2`. -/
def stableS0 (q : ℤ) : ℕ := (q + stableN0 q - 2).toNat

/-- The diagram `k ↦ π_{s₀+k+2}(|E_{n₀+k}|)` (written additively). -/
noncomputable def stableDiagram (q : ℤ) : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (X := fun k => AddCommGrpCat.of (Additive
    (HomotopyGroup (Fin (stableS0 q + k + 2)) (|toSSet.obj (E.E (stableN0 q + k))|)
      (E.rb (stableN0 q + k)))))
    (fun k => AddCommGrpCat.ofHom (E.suspHom (stableN0 q + k) (stableS0 q + k)).toAdditive)

/-- The sequential stable homotopy group `π_q^{seq} E`. -/
noncomputable def stableHomotopyGroup (q : ℤ) : AddCommGrpCat.{u} := colimit (E.stableDiagram q)

variable {E} {E' : Spectrum.{u}} (f : E ⟶ E')

/-- The map `π_{s+2}(|Eₙ|) → π_{s+2}(|E'ₙ|)` induced by `f`. -/
noncomputable def levelHom (n s : ℕ) :
    HomotopyGroup (Fin (s + 2)) (|toSSet.obj (E.E n)|) (E.rb n) →*
      HomotopyGroup (Fin (s + 2)) (|toSSet.obj (E'.E n)|) (E'.rb n) :=
  basedHomotopyGroupHom (realMap f n).f (realMap f n).map_pt

lemma suspLoop_naturality (n r : ℕ) (p : Ω^ (Fin r) (|toSSet.obj (E.E n)|) (E.rb n)) :
    E'.suspLoop n r (basedLoopMap (realMap f n).f (realMap f n).map_pt p) =
      basedLoopMap (realMap f (n + 1)).f (realMap f (n + 1)).map_pt (E.suspLoop n r p) := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y => ?_
  exact realStruct_naturality f n _ _

lemma suspHom_naturality (n s : ℕ) :
    (E'.suspHom n s).comp (levelHom f n s) = (levelHom f (n + 1) (s + 1)).comp (E.suspHom n s) := by
  ext a
  induction a using Quotient.inductionOn with | h p => ?_
  exact congrArg (Quotient.mk _) (suspLoop_naturality f n (s + 2) p)

omit f in
lemma stableDiagram_map_succ (E : Spectrum.{u}) (q : ℤ) (k : ℕ) :
    (E.stableDiagram q).map (homOfLE (Nat.le_add_right k 1)) =
      AddCommGrpCat.ofHom (E.suspHom (stableN0 q + k) (stableS0 q + k)).toAdditive :=
  Functor.ofSequence_map_homOfLE_succ _ k

/-- The map of diagrams of homotopy groups induced by `f`. -/
noncomputable def stableDiagramMap (q : ℤ) : E.stableDiagram q ⟶ E'.stableDiagram q :=
  NatTrans.ofSequence
    (fun k => AddCommGrpCat.ofHom (levelHom f (stableN0 q + k) (stableS0 q + k)).toAdditive)
    (fun k => by
      refine (congrArg (· ≫ _) (E.stableDiagram_map_succ q k)).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (E'.stableDiagram_map_succ q k)).symm)
      ext a
      exact DFunLike.congr_fun (suspHom_naturality f (stableN0 q + k) (stableS0 q + k)).symm
        (Additive.toMul a))

/-- `π_q^{seq} f`. -/
noncomputable def stableHomotopyGroupMap (q : ℤ) : E.stableHomotopyGroup q ⟶ E'.stableHomotopyGroup q :=
  colimMap (stableDiagramMap f q)

/-- The Bousfield–Friedlander stable weak equivalences: maps inducing isomorphisms on every
sequential stable homotopy group. -/
def IsStableWeakEquivalence : Prop := ∀ q : ℤ, IsIso (stableHomotopyGroupMap f q)

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
