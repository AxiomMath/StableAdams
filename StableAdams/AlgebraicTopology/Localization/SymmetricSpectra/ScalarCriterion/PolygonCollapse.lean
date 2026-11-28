module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.PolygonalCircle
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Collapsing one edge of a polygonal circle

For the polygonal circles `polySSet s` (`s` edges glued cyclically,
`StableAdams.SectionedFibrationClassification.SymSp.polySSet`):

* `pEdge s i`, `pEdge_glue`: the edges and their gluing; `poly_hom_ext`, `polyDesc`: maps out of
  `polySSet s` are compatible edge families;
* `collapse s hs : polySSet (s + 1) ⟶ polySSet s`: collapse the last edge to the basepoint vertex;
* **`collapse_isPushout`**: collapsing the last edge is the pushout of `Δ[1] ⟶ Δ[0]` along that edge.
-/

open CategoryTheory Limits Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- Edge `i` of `polySSet s`. -/
abbrev pEdge (s : ℕ) (i : Fin s) : (Δ[1] : SSet.{0}) ⟶ polySSet s :=
  Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) i ≫ coequalizer.π (polyU s) (polyV s)

lemma pEdge_glue (s : ℕ) (i : Fin s) :
    SSet.stdSimplex.δ 0 ≫ pEdge s i = SSet.stdSimplex.δ 1 ≫ pEdge s (finRotate s i) := by
  have h := Sigma.ι (fun _ : Fin s => (Δ[0] : SSet.{0})) i ≫=
    coequalizer.condition (polyU s) (polyV s)
  rw [← Category.assoc, ← Category.assoc] at h
  rw [show Sigma.ι (fun _ : Fin s => (Δ[0] : SSet.{0})) i ≫ polyU s =
      SSet.stdSimplex.δ 0 ≫ Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) i from Sigma.ι_desc _ _,
    show Sigma.ι (fun _ : Fin s => (Δ[0] : SSet.{0})) i ≫ polyV s =
      SSet.stdSimplex.δ 1 ≫ Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) (finRotate s i) from
      Sigma.ι_desc _ _, Category.assoc, Category.assoc] at h
  exact h

lemma poly_hom_ext {s : ℕ} {X : SSet.{0}} {f g : polySSet s ⟶ X}
    (h : ∀ i, pEdge s i ≫ f = pEdge s i ≫ g) : f = g :=
  coequalizer.hom_ext (Sigma.hom_ext _ _ fun i => by simpa only [Category.assoc] using h i)

/-- A compatible edge family defines a map out of `polySSet s`. -/
def polyDesc {s : ℕ} {X : SSet.{0}} (e : Fin s → ((Δ[1] : SSet.{0}) ⟶ X))
    (h : ∀ i, SSet.stdSimplex.δ 0 ≫ e i = SSet.stdSimplex.δ 1 ≫ e (finRotate s i)) :
    polySSet s ⟶ X :=
  coequalizer.desc (Sigma.desc e) (Sigma.hom_ext _ _ fun i => by
    simp only [polyU, polyV, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
    exact h i)

@[simp] lemma pEdge_polyDesc {s : ℕ} {X : SSet.{0}} (e : Fin s → ((Δ[1] : SSet.{0}) ⟶ X)) (h) (i : Fin s) :
    pEdge s i ≫ polyDesc e h = e i := by
  simp [pEdge, polyDesc]

/-- The basepoint vertex (start of edge `0`). -/
abbrev pV0 (s : ℕ) (hs : 0 < s) : (Δ[0] : SSet.{0}) ⟶ polySSet s :=
  SSet.stdSimplex.δ 1 ≫ pEdge s ⟨0, hs⟩

/-- `Δ[1] ⟶ Δ[0]`. -/
abbrev toPt : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _

lemma δ_toPt (k : Fin 2) : SSet.stdSimplex.δ k ≫ toPt = 𝟙 _ :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

lemma rot_val (n : ℕ) (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · subst h; simp
    · have : i.val + 1 ≠ n + 1 := fun e => h (Fin.ext (by simp; omega))
      rw [ite_eq_right h, ite_eq_right this]

/-- Collapse the last edge of `polySSet (s + 1)`. -/
def collapse (s : ℕ) (hs : 0 < s) : polySSet (s + 1) ⟶ polySSet s :=
  polyDesc (Fin.lastCases (toPt ≫ pV0 s hs) fun j => pEdge s j) (fun i => by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, finRotate_last,
        show (0 : Fin (s + 1)) = Fin.castSucc ⟨0, hs⟩ from Fin.ext rfl, Fin.lastCases_castSucc,
        ← Category.assoc, δ_toPt, Category.id_comp]
    | cast j =>
      rw [Fin.lastCases_castSucc]
      by_cases hj : j.val + 1 < s
      · have e1 : finRotate (s + 1) (Fin.castSucc j) = Fin.castSucc ⟨j.val + 1, hj⟩ := by
          ext; rw [rot_val, ite_eq_right (by simp; omega)]; simp
        have e2 : finRotate s j = ⟨j.val + 1, hj⟩ := by ext; rw [rot_val, ite_eq_right (by omega)]
        rw [e1, Fin.lastCases_castSucc, pEdge_glue, e2]
      · have e1 : finRotate (s + 1) (Fin.castSucc j) = Fin.last s := by
          ext; rw [rot_val, ite_eq_right (by simp; omega)]; simp; omega
        have e2 : finRotate s j = ⟨0, hs⟩ := by ext; rw [rot_val, ite_eq_left (by omega)]
        rw [e1, Fin.lastCases_last, pEdge_glue, e2,
          ← Category.assoc (SSet.stdSimplex.δ 1) toPt, δ_toPt, Category.id_comp])

@[simp] lemma pEdge_castSucc_collapse (s : ℕ) (hs : 0 < s) (j : Fin s) :
    pEdge (s + 1) (Fin.castSucc j) ≫ collapse s hs = pEdge s j := by
  rw [collapse, pEdge_polyDesc, Fin.lastCases_castSucc]

@[simp] lemma pEdge_last_collapse (s : ℕ) (hs : 0 < s) :
    pEdge (s + 1) (Fin.last s) ≫ collapse s hs = toPt ≫ pV0 s hs := by
  rw [collapse, pEdge_polyDesc, Fin.lastCases_last]

/-- The start of edge `0` of `polySSet (s + 1)` is the end of the last edge. -/
lemma start0_eq (s : ℕ) (hs : 0 < s) {X : SSet.{0}} (inl : polySSet (s + 1) ⟶ X)
    (inr : (Δ[0] : SSet.{0}) ⟶ X) (w : pEdge (s + 1) (Fin.last s) ≫ inl = toPt ≫ inr) :
    SSet.stdSimplex.δ 1 ≫ pEdge (s + 1) (Fin.castSucc ⟨0, hs⟩) ≫ inl = inr := by
  rw [show Fin.castSucc (⟨0, hs⟩ : Fin s) = finRotate (s + 1) (Fin.last s) by
      rw [finRotate_last]; rfl, ← Category.assoc, ← pEdge_glue, Category.assoc, w,
    ← Category.assoc, δ_toPt, Category.id_comp]

lemma collapse_comm (s : ℕ) (hs : 0 < s) :
    pEdge (s + 1) (Fin.last s) ≫ collapse s hs = toPt ≫ pV0 s hs := pEdge_last_collapse s hs

/-- **Collapsing the last edge is a pushout.** -/
theorem collapse_isPushout (s : ℕ) (hs : 0 < s) :
    IsPushout (pEdge (s + 1) (Fin.last s)) toPt (collapse s hs) (pV0 s hs) := by
  refine IsPushout.of_isColimit' ⟨collapse_comm s hs⟩ (PushoutCocone.IsColimit.mk _
    (fun t => polyDesc (fun j => pEdge (s + 1) (Fin.castSucc j) ≫ t.inl) (fun j => ?_))
    (fun t => ?_) (fun t => ?_) (fun t m h1 h2 => ?_))
  · rw [← Category.assoc, pEdge_glue, Category.assoc]
    by_cases hj : j.val + 1 < s
    · have e1 : finRotate (s + 1) (Fin.castSucc j) = Fin.castSucc (finRotate s j) := by
        ext; rw [rot_val, ite_eq_right (by simp; omega)]; simp only [Fin.val_castSucc]
        rw [rot_val, ite_eq_right (by omega)]
      rw [e1]
    · have e1 : finRotate (s + 1) (Fin.castSucc j) = Fin.last s := by
        ext; rw [rot_val, ite_eq_right (by simp; omega)]; simp; omega
      have e2 : finRotate s j = ⟨0, hs⟩ := by ext; rw [rot_val, ite_eq_left (by omega)]
      rw [e1, e2, start0_eq s hs t.inl t.inr t.condition, t.condition, ← Category.assoc, δ_toPt,
        Category.id_comp]
  · refine poly_hom_ext fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      rw [← Category.assoc, pEdge_last_collapse, Category.assoc, pV0, Category.assoc,
        pEdge_polyDesc, start0_eq s hs t.inl t.inr t.condition, t.condition]
    | cast j => rw [← Category.assoc, pEdge_castSucc_collapse, pEdge_polyDesc]
  · show SSet.stdSimplex.δ 1 ≫ pEdge s ⟨0, hs⟩ ≫ polyDesc _ _ = t.inr
    rw [pEdge_polyDesc, start0_eq s hs t.inl t.inr t.condition]
  · refine poly_hom_ext fun j => ?_
    rw [pEdge_polyDesc, ← h1, ← Category.assoc, pEdge_castSucc_collapse]

/-! ### The last edge is a monomorphism -/

/-- The simplicial set of `Bool`-valued vertex labellings (every tuple is a simplex). -/
def boolSS : SSet.{0} where
  obj m := Fin (m.unop.len + 1) → Bool
  map θ := ↾fun f => f ∘ θ.unop.toOrderHom

lemma boolSS_map_apply {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (f : boolSS.obj m) :
    boolSS.map θ f = f ∘ θ.unop.toOrderHom := rfl

/-- The edge of `boolSS` with labels `a, b`. -/
def bEdge (a b : Bool) : (Δ[1] : SSet.{0}) ⟶ boolSS :=
  SSet.yonedaEquiv.symm (show boolSS _⦋1⦌ from ![a, b])

lemma δ0_bEdge (a b : Bool) :
    SSet.stdSimplex.δ 0 ≫ bEdge a b = SSet.yonedaEquiv.symm (show boolSS _⦋0⦌ from fun _ => b) := by
  rw [bEdge, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  congr 1
  funext k
  fin_cases k
  rfl

lemma δ1_bEdge (a b : Bool) :
    SSet.stdSimplex.δ 1 ≫ bEdge a b = SSet.yonedaEquiv.symm (show boolSS _⦋0⦌ from fun _ => a) := by
  rw [bEdge, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  congr 1
  funext k
  fin_cases k
  rfl

lemma mono_bEdge {a b : Bool} (h : a ≠ b) : Mono (bEdge a b) := by
  have : ∀ m, Mono ((bEdge a b).app m) := fun m => (mono_iff_injective _).2 fun α β e => by
    change boolSS.map (SSet.stdSimplex.objEquiv α).op ![a, b] =
      boolSS.map (SSet.stdSimplex.objEquiv β).op ![a, b] at e
    apply SSet.stdSimplex.objEquiv.injective
    ext k : 3
    have hk : (![a, b] : Fin 2 → Bool) ((SSet.stdSimplex.objEquiv α).toOrderHom k) =
        (![a, b] : Fin 2 → Bool) ((SSet.stdSimplex.objEquiv β).toOrderHom k) := congrFun e k
    generalize (SSet.stdSimplex.objEquiv α).toOrderHom k = u at hk
    generalize (SSet.stdSimplex.objEquiv β).toOrderHom k = v at hk
    fin_cases u <;> fin_cases v <;> simp_all [eq_comm]
  exact NatTrans.mono_of_mono_app _

/-- The labelling test map: the start of the last edge is labelled `true`, all other vertices `false`. -/
def polyTest (s : ℕ) : polySSet (s + 1) ⟶ boolSS :=
  polyDesc (fun i => bEdge (decide (i = Fin.last s)) (decide (finRotate (s + 1) i = Fin.last s)))
    (fun i => by rw [δ0_bEdge, δ1_bEdge])

/-- **The last edge of `polySSet (s + 1)` is a monomorphism** (`s > 0`). -/
theorem mono_pEdge_last (s : ℕ) (hs : 0 < s) : Mono (pEdge (s + 1) (Fin.last s)) := by
  have h : pEdge (s + 1) (Fin.last s) ≫ polyTest s = bEdge true false := by
    rw [polyTest, pEdge_polyDesc, finRotate_last]
    have : (0 : Fin (s + 1)) ≠ Fin.last s := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simp [this]
  have : Mono (pEdge (s + 1) (Fin.last s) ≫ polyTest s) := by
    rw [h]; exact mono_bEdge (by decide)
  exact mono_of_mono _ (polyTest s)

/-! ### `a_s` is a weak equivalence -/

lemma pEdge_aPolyR (s : ℕ) (i : Fin s) : pEdge s i ≫ aPolyR s = aEdge i := by
  rw [Category.assoc, ι_π_aPolyR]

/-- `a_{s+1}` collapses the last edge and then applies `a_s`. -/
lemma aPolyR_succ (s : ℕ) (hs : 0 < s) : aPolyR (s + 1) = collapse s hs ≫ aPolyR s := by
  refine poly_hom_ext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    rw [pEdge_aPolyR, ← Category.assoc, pEdge_last_collapse, Category.assoc, pV0, Category.assoc,
      pEdge_aPolyR, δ_aEdge, aEdge, ite_eq_right (by simp; omega)]
  | cast j =>
    rw [pEdge_aPolyR, ← Category.assoc, pEdge_castSucc_collapse, pEdge_aPolyR]
    simp only [aEdge, Fin.val_castSucc]

lemma aPolyR_one : aPolyR 1 = dPolyR 1 := by
  refine poly_hom_ext fun i => ?_
  rw [pEdge_aPolyR, Category.assoc, ι_π_dPolyR, aEdge, ite_eq_left (Fin.val_eq_zero i)]

/-- **The polygon collapse `a_s : C_s ⟶ C` is a weak equivalence** (underlying map). -/
theorem aPolyR_weak (s : ℕ) (hs : 0 < s) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (aPolyR s) := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [aPolyR_one]
    have := isIso_dPolyR_one
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _
  | succ n hn ih =>
    rw [aPolyR_succ n hn]
    have := mono_pEdge_last n hn
    exact (StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout_of_mono
      (collapse_isPushout n hn) terminal_stdSimplex_one_weak).comp ih

theorem aPoly_weak (s : ℕ) (hs : 0 < s) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (aPoly s hs).right := aPolyR_weak s hs

end

end StableAdams.ConnectiveComplexKTheory.SymStab
