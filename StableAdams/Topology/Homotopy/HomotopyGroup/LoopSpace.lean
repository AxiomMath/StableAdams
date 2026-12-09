module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Aesop.BuiltinRules
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Homotopy groups of generalized loop spaces as path components

* `GenLoop.homotopic_iff_joined`: two generalized loops are homotopic relative to the boundary
  iff they are joined by a path in the compact-open space `Ω^N X`;
* `homotopyGroupEquivOfHomeomorph`: a homeomorphism of generalized loop spaces induces a bijection
  of homotopy groups, and a multiplicative one (`homotopyGroupMulEquivOfHomeomorph`) when it
  carries concatenation in one coordinate to concatenation in another.
-/

open scoped Topology Topology.Homotopy unitInterval
open ContinuousMap

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

variable {N M : Type*} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

namespace LoopSpaceHomotopyGroupShift

/-- **Homotopy rel boundary is path-connectedness in the generalized loop space.** -/
theorem homotopic_iff_joined (f g : Ω^ N X x) : GenLoop.Homotopic f g ↔ Joined f g := by
  constructor
  · rintro ⟨H⟩
    refine ⟨{ toFun := fun t => ⟨⟨fun z => H (t, z), H.continuous.comp (by fun_prop)⟩,
        fun z hz => ?_⟩
              continuous_toFun := ?_
              source' := ?_
              target' := ?_ }⟩
    · change H (t, z) = x
      rw [H.eq_fst t hz]
      exact f.2 z hz
    · exact Continuous.subtype_mk (H.toContinuousMap.curry.continuous) _
    · ext z; exact H.apply_zero z
    · ext z; exact H.apply_one z
  · rintro ⟨γ⟩
    have hc : Continuous fun p : I × (N → I) => (γ p.1 : C(N → I, X)) p.2 :=
      continuous_eval.comp ((continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).prodMk
        continuous_snd)
    exact ⟨{ toFun := fun p => (γ p.1 : C(N → I, X)) p.2
             continuous_toFun := hc
             map_zero_left := fun z => by simp
             map_one_left := fun z => by simp
             prop' := fun t z hz => by
               change (γ t : C(N → I, X)) z = f z
               rw [(γ t).2 z hz]
               exact (f.2 z hz).symm }⟩

/-- The class of a generalized loop. -/
def hgMk (p : Ω^ N X x) : HomotopyGroup N X x := Quotient.mk _ p

lemma hgMk_mul [DecidableEq N] [Nonempty N] (i : N) (p q : Ω^ N X x) :
    hgMk p * hgMk q = hgMk (GenLoop.transAt i q p) :=
  HomotopyGroup.mul_spec

/-- A homeomorphism of generalized loop spaces induces a bijection of homotopy groups. -/
def homotopyGroupEquivOfHomeomorph (Ψ : Ω^ M X x ≃ₜ Ω^ N Y y) :
    HomotopyGroup M X x ≃ HomotopyGroup N Y y :=
  Quotient.congr Ψ.toEquiv fun p q => by
    change GenLoop.Homotopic p q ↔ GenLoop.Homotopic (Ψ p) (Ψ q)
    rw [homotopic_iff_joined, homotopic_iff_joined]
    exact ⟨fun h => h.map Ψ.continuous, fun h => by
      simpa using h.map Ψ.symm.continuous⟩

lemma homotopyGroupEquivOfHomeomorph_mk (Ψ : Ω^ M X x ≃ₜ Ω^ N Y y) (p : Ω^ M X x) :
    homotopyGroupEquivOfHomeomorph Ψ ⟦p⟧ = ⟦Ψ p⟧ := rfl

/-- A homeomorphism of generalized loop spaces carrying concatenation in the coordinate `i` to
concatenation in the coordinate `j` induces a group isomorphism of homotopy groups. -/
def homotopyGroupMulEquivOfHomeomorph [DecidableEq M] [DecidableEq N] [Nonempty M] [Nonempty N]
    (Ψ : Ω^ M X x ≃ₜ Ω^ N Y y) (i : M) (j : N)
    (hΨ : ∀ p q, Ψ (GenLoop.transAt i p q) = GenLoop.transAt j (Ψ p) (Ψ q)) :
    HomotopyGroup M X x ≃* HomotopyGroup N Y y where
  toEquiv := homotopyGroupEquivOfHomeomorph Ψ
  map_mul' a b := by
    induction a using Quotient.inductionOn with | _ p => ?_
    induction b using Quotient.inductionOn with | _ q => ?_
    change homotopyGroupEquivOfHomeomorph Ψ (hgMk p * hgMk q) = hgMk (Ψ p) * hgMk (Ψ q)
    rw [hgMk_mul i, hgMk_mul j]
    exact congrArg hgMk (hΨ q p)

/-! ### Continuity into generalized loop spaces -/

lemma continuous_genLoop_iff {Z : Type*} [TopologicalSpace Z] {g : Z → Ω^ N X x} :
    Continuous g ↔ Continuous (fun p : Z × (N → I) => g p.1 p.2) := by
  constructor
  · intro h
    exact continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd)
  · intro h
    refine Continuous.subtype_mk ?_ _
    exact ContinuousMap.continuous_of_continuous_uncurry (fun z => (g z : C(N → I, X))) h

lemma transAt_apply [DecidableEq N] (i : N) (f g : Ω^ N X x) (t : N → I) :
    GenLoop.transAt i f g t = if (t i : ℝ) ≤ 1 / 2
      then f (Function.update t i <| Set.projIcc 0 1 zero_le_one (2 * t i))
      else g (Function.update t i <| Set.projIcc 0 1 zero_le_one (2 * t i - 1)) := by
  rw [GenLoop.transAt, GenLoop.coe_copy]

/-! ### Based homeomorphisms of the target -/

/-- Postcomposition with a based homeomorphism. -/
def genLoopMapHomeo (e : X ≃ₜ Y) (he : e x = y) : Ω^ N X x ≃ₜ Ω^ N Y y where
  toFun p := ⟨(⟨e, e.continuous⟩ : C(X, Y)).comp p.1, fun t ht => by
    change e (p t) = y; rw [GenLoop.boundary p t ht, he]⟩
  invFun q := ⟨(⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp q.1, fun t ht => by
    change e.symm (q t) = x; rw [GenLoop.boundary q t ht, ← he, Homeomorph.symm_apply_apply]⟩
  left_inv p := by ext t; exact e.symm_apply_apply (p t)
  right_inv q := by ext t; exact e.apply_symm_apply (q t)
  continuous_toFun := by
    rw [continuous_genLoop_iff]
    exact e.continuous.comp continuous_eval
  continuous_invFun := by
    rw [continuous_genLoop_iff]
    exact e.symm.continuous.comp continuous_eval

lemma genLoopMapHomeo_apply (e : X ≃ₜ Y) (he : e x = y) (p : Ω^ N X x) (t : N → I) :
    genLoopMapHomeo e he p t = e (p t) := rfl

lemma genLoopMapHomeo_transAt [DecidableEq N] (e : X ≃ₜ Y) (he : e x = y) (i : N)
    (p q : Ω^ N X x) :
    genLoopMapHomeo e he (GenLoop.transAt i p q) =
      GenLoop.transAt i (genLoopMapHomeo e he p) (genLoopMapHomeo e he q) := by
  ext t
  rw [genLoopMapHomeo_apply, transAt_apply, transAt_apply]
  split_ifs <;> rfl

/-! ### Reindexing -/

lemma congr_apply (e : M ≃ N) (p : Ω^ M X x) (t : N → I) :
    GenLoop.congr x e p t = p (fun m => t (e m)) := rfl

lemma congr_transAt [DecidableEq M] [DecidableEq N] (e : M ≃ N) (i : M) (p q : Ω^ M X x) :
    GenLoop.congr x e (GenLoop.transAt i p q) =
      GenLoop.transAt (e i) (GenLoop.congr x e p) (GenLoop.congr x e q) := by
  ext t
  rw [congr_apply, transAt_apply, transAt_apply, congr_apply, congr_apply]
  have hu : ∀ v : I, (fun m => Function.update t (e i) v (e m)) = Function.update (fun m => t (e m)) i v := by
    intro v
    funext m
    by_cases hm : m = i
    · subst hm; simp
    · rw [Function.update_of_ne (fun h => hm (e.injective h)), Function.update_of_ne hm]
  simp only [hu]

/-! ### Currying a sum of index types -/

lemma genLoopGenLoopEquiv_apply (p : Ω^ M (Ω^ N X x) GenLoop.const) (t : M ⊕ N → I) :
    GenLoop.genLoopGenLoopEquiv x p t = p (t ∘ Sum.inl) (t ∘ Sum.inr) := rfl

lemma genLoopGenLoopEquiv_transAt [DecidableEq M] [DecidableEq N] (i : M)
    (p q : Ω^ M (Ω^ N X x) GenLoop.const) :
    GenLoop.genLoopGenLoopEquiv x (GenLoop.transAt i p q) =
      GenLoop.transAt (Sum.inl i) (GenLoop.genLoopGenLoopEquiv x p)
        (GenLoop.genLoopGenLoopEquiv x q) := by
  ext t
  rw [genLoopGenLoopEquiv_apply, transAt_apply, transAt_apply, genLoopGenLoopEquiv_apply,
    genLoopGenLoopEquiv_apply]
  have h1 : ∀ v : I, Function.update t (Sum.inl i) v ∘ Sum.inl = Function.update (t ∘ Sum.inl) i v := by
    intro v; funext m
    by_cases hm : m = i
    · subst hm; simp
    · simp [Function.update_of_ne hm, Function.update_of_ne (fun h => hm (Sum.inl_injective h))]
  have h2 : ∀ v : I, Function.update t (Sum.inl i) v ∘ Sum.inr = t ∘ Sum.inr := by
    intro v; funext m
    simp
  simp only [Function.comp_apply]
  split_ifs
  · rw [h1, h2]
  · rw [h1, h2]

/-! ### Paths as one-dimensional generalized loops -/

/-- `Path y y ≃ₜ Ω^Unit Y y`, `γ ↦ (t ↦ γ (t ()))`. -/
def pathGenLoopHomeo (y : Y) : Path y y ≃ₜ Ω^ Unit Y y where
  toFun γ := ⟨⟨fun t => γ (t ()), γ.continuous.comp (continuous_apply ())⟩, fun t ht => by
    obtain ⟨u, hu⟩ := ht
    change γ (t ()) = y
    rcases hu with h | h
    · rw [show t () = 0 from h, γ.source]
    · rw [show t () = 1 from h, γ.target]⟩
  invFun p :=
    { toFun := fun s => p (fun _ => s)
      continuous_toFun := (p : C(Unit → I, Y)).continuous.comp
        (continuous_pi fun _ => continuous_id)
      source' := GenLoop.boundary p _ ⟨(), Or.inl rfl⟩
      target' := GenLoop.boundary p _ ⟨(), Or.inr rfl⟩ }
  left_inv γ := by ext s; rfl
  right_inv p := by
    ext t
    change p (fun _ => t ()) = p t
    congr 1
  continuous_toFun := by
    rw [continuous_genLoop_iff]
    exact continuous_eval.comp (continuous_fst.prodMk ((continuous_apply ()).comp continuous_snd))
  continuous_invFun := by
    rw [← Path.continuous_uncurry_iff]
    exact continuous_eval.comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))

lemma pathGenLoopHomeo_refl (y : Y) : pathGenLoopHomeo y (Path.refl y) = GenLoop.const := by
  ext t; rfl

/-! ### The one-step cubical loop shift -/

/-- The index equivalence `Fin (n+1) ⊕ Unit ≃ Fin (n+2)` (loop coordinate last). -/
def appendLast (n : ℕ) : Fin (n + 1) ⊕ Unit ≃ Fin (n + 2) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last (n + 1)
  invFun := Fin.lastCases (Sum.inr ()) fun i => Sum.inl i
  left_inv a := by
    rcases a with i | u
    · simp
    · simp
  right_inv j := by
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp

lemma appendLast_inl (n : ℕ) (i : Fin (n + 1)) : appendLast n (Sum.inl i) = Fin.castSucc i := rfl

lemma appendLast_inr (n : ℕ) : appendLast n (Sum.inr ()) = Fin.last (n + 1) := rfl

/-- The homeomorphism `Ω^{n+1}(Path y y) ≃ₜ Ω^{n+2} Y`, `γ ↦ ((x, u) ↦ γ x u)`. -/
def loopShiftHomeo (n : ℕ) (y : Y) :
    Ω^ (Fin (n + 1)) (Path y y) (Path.refl y) ≃ₜ Ω^ (Fin (n + 2)) Y y :=
  ((genLoopMapHomeo (pathGenLoopHomeo y) (pathGenLoopHomeo_refl y)).trans
    (GenLoop.genLoopGenLoopEquiv y)).trans (GenLoop.congr y (appendLast n))

/-- **Evaluation in coordinate order**: the shifted cube is `t ↦ γ (t ∘ castSucc) (t last)`. -/
lemma loopShiftHomeo_apply (n : ℕ) (y : Y) (γ : Ω^ (Fin (n + 1)) (Path y y) (Path.refl y))
    (t : Fin (n + 2) → I) :
    loopShiftHomeo n y γ t = (γ (fun i => t (Fin.castSucc i)) : Path y y) (t (Fin.last (n + 1))) :=
  rfl

lemma loopShiftHomeo_transAt (n : ℕ) (y : Y) (p q : Ω^ (Fin (n + 1)) (Path y y) (Path.refl y)) :
    loopShiftHomeo n y (GenLoop.transAt 0 p q) =
      GenLoop.transAt 0 (loopShiftHomeo n y p) (loopShiftHomeo n y q) := by
  simp only [loopShiftHomeo, Homeomorph.trans_apply]
  rw [genLoopMapHomeo_transAt, genLoopGenLoopEquiv_transAt, congr_transAt]
  rw [show appendLast n (Sum.inl 0) = 0 from Fin.ext rfl]

/-- **The one-step loop shift** `π_{n+1}(Path y y, refl) ≃* π_{n+2}(Y, y)` (compact-open path
space). -/
def loopShiftMulEquiv (n : ℕ) (y : Y) :
    HomotopyGroup (Fin (n + 1)) (Path y y) (Path.refl y) ≃* HomotopyGroup (Fin (n + 2)) Y y :=
  homotopyGroupMulEquivOfHomeomorph (loopShiftHomeo n y) 0 0 (loopShiftHomeo_transAt n y)

/-! ### Naturality in based maps -/

section Natural

variable {Z : Type*} [TopologicalSpace Z] {z : Z}

/-- Postcomposition of generalized loops with a based map. -/
def genLoopPost (g : C(X, Y)) (hg : g x = y) (p : Ω^ N X x) : Ω^ N Y y :=
  ⟨g.comp p.1, fun t ht => by change g (p t) = y; rw [GenLoop.boundary p t ht, hg]⟩

lemma genLoopPost_apply (g : C(X, Y)) (hg : g x = y) (p : Ω^ N X x) (t : N → I) :
    genLoopPost g hg p t = g (p t) := rfl

lemma continuous_genLoopPost (g : C(X, Y)) (hg : g x = y) :
    Continuous (genLoopPost (N := N) g hg) := by
  rw [continuous_genLoop_iff]
  exact g.continuous.comp continuous_eval

/-- The induced map of homotopy groups. -/
def hgMap (g : C(X, Y)) (hg : g x = y) : HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (genLoopPost g hg) fun p q h => by
    change GenLoop.Homotopic p q at h
    change GenLoop.Homotopic _ _
    rw [homotopic_iff_joined] at h ⊢
    exact h.map (continuous_genLoopPost g hg)

lemma hgMap_mk (g : C(X, Y)) (hg : g x = y) (p : Ω^ N X x) :
    hgMap g hg (hgMk p) = hgMk (genLoopPost g hg p) := rfl

/-- Postcomposition of based loops with a based map. -/
def pathPost (g : C(X, Y)) (hg : g x = y) : C(Path x x, Path y y) where
  toFun γ := (γ.map g.continuous).cast hg.symm hg.symm
  continuous_toFun := by
    rw [← Path.continuous_uncurry_iff]
    exact g.continuous.comp continuous_eval

lemma pathPost_apply (g : C(X, Y)) (hg : g x = y) (γ : Path x x) (s : I) :
    pathPost g hg γ s = g (γ s) := rfl

lemma pathPost_refl (g : C(X, Y)) (hg : g x = y) : pathPost g hg (Path.refl x) = Path.refl y := by
  ext s; change g x = y; exact hg

/-- **Naturality of the one-step shift** on representatives. -/
lemma loopShiftHomeo_natural (n : ℕ) (g : C(X, Y)) (hg : g x = y)
    (γ : Ω^ (Fin (n + 1)) (Path x x) (Path.refl x)) :
    loopShiftHomeo n y (genLoopPost (pathPost g hg) (pathPost_refl g hg) γ) =
      genLoopPost g hg (loopShiftHomeo n x γ) := by
  ext t; rfl

/-- **Naturality of the one-step shift** in based maps. -/
lemma loopShiftMulEquiv_natural (n : ℕ) (g : C(X, Y)) (hg : g x = y)
    (a : HomotopyGroup (Fin (n + 1)) (Path x x) (Path.refl x)) :
    loopShiftMulEquiv n y (hgMap (pathPost g hg) (pathPost_refl g hg) a) =
      hgMap g hg (loopShiftMulEquiv n x a) := by
  induction a using Quotient.inductionOn with | _ γ => ?_
  exact congrArg hgMk (loopShiftHomeo_natural n g hg γ)

lemma congr_natural (e : M ≃ N) (g : C(X, Y)) (hg : g x = y) (p : Ω^ M X x) :
    GenLoop.congr y e (genLoopPost g hg p) = genLoopPost g hg (GenLoop.congr x e p) := by
  ext t; rfl

end Natural

end LoopSpaceHomotopyGroupShift

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
