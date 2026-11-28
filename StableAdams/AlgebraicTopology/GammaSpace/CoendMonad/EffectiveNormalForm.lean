module

public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.LatchingUnion
public import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Effective normal forms in the operadic coend `D X`

For a `Π`-diagram
`X : Π ⥤ sSet_*` and a representative `(𝐦, d, x)` of `(D X)(𝐧)_k` (`UniverseGeneralGammaRectification.Coend.DSet`):

* the effective inputs `effS d` are those with nonzero image; `X(e_E)` discards the others;
* `Reduces d x p e x₀`: `x₀ ∈ X(𝐩)` is nondegenerate (`x₀ ∉ L_p X`), and an injection
  `w : 𝐩 → 𝐦` in `Π` carries `x₀` to `X(e_E) x` and restricts `d` to `e = w^* d`;
* `support`: a nondegenerate `x₀` pushed along an injection `w` has least support exactly the image
  of `w` (`img_subset_of_mem_Fix`); least supports exist (`exists_minSupport`);
* `exists_reduces`, `reduces_unique` (unique up to a single permutation of `𝐩`),
  `reduces_of_rel` (invariance under the generating coend relation);
* `inv : (D X)(𝐧)_k → NF`, the complete effective invariant, with `inv_mk_of_full` and
  `inv_fst_le` (the effective number is at most the number of inputs of any representative).
-/

open CategoryTheory Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.EffNF

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiLatch FinPt PtSSet
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

/-! ### Maps of `Π` -/

section PiMaps

variable {p m : ℕ}

lemma piLift_comp' {q : ℕ} {a b c : PiCat} (u : a ⟶ b) (v : b ⟶ c) :
    (piLift q u.hom).comp (piLift q v.hom) = piLift q (u ≫ v).hom :=
  piLift_comp u.property v.property

/-- The nonbase image of a map of `Π`. -/
def img (w : P p ⟶ P m) : Finset (Fin m) :=
  Finset.univ.filter fun s => ∃ i : Fin p, w.hom.toFun i.succ = s.succ

lemma mem_img {w : P p ⟶ P m} {s : Fin m} : s ∈ img w ↔ ∃ i : Fin p, w.hom.toFun i.succ = s.succ := by
  simp [img]

lemma w_ePi_img (w : P p ⟶ P m) : w ≫ ePi (img w) = w := by
  refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
  induction x using Fin.cases with
  | zero =>
    change eFun (img w) (w.hom.toFun 0) = w.hom.toFun 0
    rw [w.hom.map_zero]; rfl
  | succ i =>
    change eFun (img w) (w.hom.toFun i.succ) = w.hom.toFun i.succ
    rcases Fin.eq_zero_or_eq_succ (w.hom.toFun i.succ) with h | ⟨s, h⟩
    · rw [h]; rfl
    · rw [h, eFun_succ, ite_eq_left (mem_img.2 ⟨i, h⟩)]

lemma ne_zero_of_injective {w : P p ⟶ P m} (hw : Function.Injective w.hom.toFun) (i : Fin p) :
    w.hom.toFun i.succ ≠ 0 := fun h =>
  Fin.succ_ne_zero i (hw (h.trans w.hom.map_zero.symm))

/-- The nonbase part of an injection. -/
def nb (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) (i : Fin p) : Fin m :=
  (w.hom.toFun i.succ).pred (ne_zero_of_injective hw i)

lemma nb_succ (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) (i : Fin p) :
    (nb w hw i).succ = w.hom.toFun i.succ := Fin.succ_pred _ _

lemma nb_injective (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) :
    Function.Injective (nb w hw) := fun i j h =>
  Fin.succ_injective _ (hw (by rw [← nb_succ w hw, ← nb_succ w hw, h]))

lemma img_eq_map (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) :
    img w = Finset.univ.map ⟨nb w hw, nb_injective w hw⟩ := by
  ext s
  simp only [mem_img, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.succ_injective _ (by rw [nb_succ, hi])⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (nb_succ w hw i).symm⟩

lemma card_img (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) : (img w).card = p := by
  rw [img_eq_map w hw, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma le_of_injective (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) : p ≤ m := by
  have := Fintype.card_le_of_injective _ hw
  simpa using this

/-- A retraction of an injection of `Π`. -/
def retr (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) : P m ⟶ P p := by
  classical
  let lFun : Fin (m + 1) → Fin (p + 1) := fun y =>
    if h : ∃ x, w.hom.toFun x = y then h.choose else 0
  have hl : ∀ x, lFun (w.hom.toFun x) = x := fun x => by
    have h : ∃ x', w.hom.toFun x' = w.hom.toFun x := ⟨x, rfl⟩
    simp only [lFun, dite_eq_left h]
    exact hw h.choose_spec
  have hl0 : lFun 0 = 0 := by
    have := hl 0
    rwa [w.hom.map_zero] at this
  refine ⟨⟨lFun, hl0⟩, ?_⟩
  show IsPi (⟨lFun, hl0⟩ : FinPt.of m ⟶ FinPt.of p)
  rw [isPi_iff_injOn]
  intro y y' hyy' hy
  change lFun y = lFun y' at hyy'
  change lFun y ≠ 0 at hy
  by_cases h : ∃ x, w.hom.toFun x = y
  · by_cases h' : ∃ x, w.hom.toFun x = y'
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨x', rfl⟩ := h'
      rw [hl, hl] at hyy'
      rw [hyy']
    · exact absurd (by simp only [lFun, dite_eq_right h'] at hyy'; exact hyy') hy
  · exact absurd (by simp only [lFun, dite_eq_right h]) hy

lemma retr_apply (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) (x : Fin (p + 1)) :
    (retr w hw).hom.toFun (w.hom.toFun x) = x := by
  classical
  have h : ∃ x', w.hom.toFun x' = w.hom.toFun x := ⟨x, rfl⟩
  change (if h : ∃ x', w.hom.toFun x' = w.hom.toFun x then h.choose else 0) = x
  rw [dite_eq_left h]
  exact hw h.choose_spec

lemma w_retr (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) : w ≫ retr w hw = 𝟙 _ :=
  WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => retr_apply w hw x)

/-- The permutation of nonzero coordinates is in `Π`; composition. -/
lemma permPi_comp (τ τ' : Equiv.Perm (Fin p)) : permPi τ ≫ permPi τ' = permPi (τ' * τ) := by
  refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
  induction x using Fin.cases with
  | zero => rfl
  | succ i => rfl

lemma permPi_one : permPi (1 : Equiv.Perm (Fin p)) = 𝟙 (P p) := by
  refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
  induction x using Fin.cases with
  | zero => rfl
  | succ i => rfl

lemma iPi_injective (S : Finset (Fin p)) : Function.Injective (iPi S).hom.toFun := by
  intro a b h
  change iFun S a = iFun S b at h
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ j => exact absurd h.symm (Fin.succ_ne_zero _)
  | succ i =>
    induction b using Fin.cases with
    | zero => exact absurd h (Fin.succ_ne_zero _)
    | succ j =>
      simp only [iFun, Fin.cases_succ] at h
      rw [(S.orderEmbOfFin rfl).injective (Fin.succ_injective _ h)]

lemma comp_injective {a b c : PiCat} {u : a ⟶ b} {v : b ⟶ c} (hu : Function.Injective u.hom.toFun)
    (hv : Function.Injective v.hom.toFun) : Function.Injective (u ≫ v).hom.toFun :=
  hv.comp hu

end PiMaps

/-! ### Action of `Π` on simplices -/

section Act

variable (X : PiCat ⥤ PtSSet.{u}) {k : SimplexCategoryᵒᵖ}

/-- `X(w)` on `k`-simplices. -/
abbrev xm {a b : PiCat} (w : a ⟶ b) (x : (X.obj a).obj k) : (X.obj b).obj k :=
  ((X.map w).app k).toFun x

lemma xm_comp {a b c : PiCat} (v : a ⟶ b) (w : b ⟶ c) (x : (X.obj a).obj k) :
    xm X (v ≫ w) x = xm X w (xm X v x) := by
  simp only [xm, CategoryTheory.Functor.map_comp]; rfl

lemma xm_id {a : PiCat} (x : (X.obj a).obj k) : xm X (𝟙 a) x = x := by
  simp only [xm, CategoryTheory.Functor.map_id]; rfl

lemma xm_injective {p m : ℕ} (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun) :
    Function.Injective (xm X (k := k) w) := by
  intro x y h
  have := congrArg (xm X (retr w hw)) h
  rwa [← xm_comp, ← xm_comp, w_retr, xm_id, xm_id] at this

lemma mem_Fix_iff' {p : ℕ} (S : Finset (Fin p)) (x : (X.obj (P p)).obj k) :
    x ∈ (Fix X S).obj k ↔ xm X (ePi S) x = x :=
  mem_Fix_iff X S x

lemma mem_Fix_xm {p m : ℕ} (w : P p ⟶ P m) (x : (X.obj (P p)).obj k) :
    xm X w x ∈ (Fix X (img w)).obj k := by
  rw [mem_Fix_iff', ← xm_comp, w_ePi_img]

lemma Fix_mono {p : ℕ} {S T : Finset (Fin p)} (h : S ⊆ T) : Fix X S ≤ Fix X T := by
  have : Fix X S ⊓ Fix X T = Fix X S := by rw [Fix_inf, Finset.inter_eq_left.2 h]
  rw [← this]
  exact inf_le_right

lemma mem_L_of_mem_Fix {p : ℕ} {S : Finset (Fin p)} (hS : S ≠ Finset.univ)
    {x : (X.obj (P p)).obj k} (hx : x ∈ (Fix X S).obj k) : x ∈ (L X p).obj k := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    push_neg at h
    exact hS (Finset.eq_univ_of_forall h)
  have h1 : Fix X S ≤ Fix X (Finset.univ.erase j) :=
    Fix_mono X fun i hi => Finset.mem_erase.2 ⟨fun h => hj (h ▸ hi), Finset.mem_univ _⟩
  have h2 : Fix X (Finset.univ.erase j) ≤ L X p := by
    rw [← Im_eq_Fix]; exact le_iSup (fun j => Im X (Finset.univ.erase j)) j
  exact h2 k (h1 k hx)

lemma mem_L_iff {p : ℕ} (x : (X.obj (P p)).obj k) :
    x ∈ (L X p).obj k ↔ ∃ j : Fin p, x ∈ (Im X (Finset.univ.erase j)).obj k := by
  simp only [UniverseGeneralGammaRectification.PiLatch.L, Subfunctor.iSup_obj]
  exact Set.mem_iUnion

/-- **Support of a pushed-forward nondegenerate simplex.** If `x₀ ∉ L_p X` and `w : 𝐩 → 𝐦` is an
injection, every `S` with `X(w) x₀ ∈ Fix S` contains the image of `w`. -/
theorem img_subset_of_mem_Fix {p m : ℕ} (w : P p ⟶ P m) (hw : Function.Injective w.hom.toFun)
    {x₀ : (X.obj (P p)).obj k} (hx₀ : x₀ ∉ (L X p).obj k) (S : Finset (Fin m))
    (h : xm X w x₀ ∈ (Fix X S).obj k) : img w ⊆ S := by
  classical
  let T : Finset (Fin p) := Finset.univ.filter fun i => nb w hw i ∈ S
  have key : w ≫ ePi S ≫ retr w hw = ePi T := by
    refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
    induction x using Fin.cases with
    | zero =>
      change (retr w hw).hom.toFun (eFun S (w.hom.toFun 0)) = 0
      rw [w.hom.map_zero]; exact (retr w hw).hom.map_zero
    | succ i =>
      change (retr w hw).hom.toFun (eFun S (w.hom.toFun i.succ)) = eFun T i.succ
      rw [← nb_succ w hw i, eFun_succ, eFun_succ]
      by_cases hi : nb w hw i ∈ S
      · rw [ite_eq_left hi, ite_eq_left (by simp [T, hi]), nb_succ, retr_apply]
      · rw [ite_eq_right hi, ite_eq_right (by simp [T, hi])]
        exact (retr w hw).hom.map_zero
  have hx : x₀ ∈ (Fix X T).obj k := by
    rw [mem_Fix_iff', ← key, xm_comp, xm_comp, (mem_Fix_iff' X S _).1 h, ← xm_comp, w_retr,
      xm_id]
  have hT : T = Finset.univ := by
    by_contra hT
    exact hx₀ (mem_L_of_mem_Fix X hT hx)
  intro s hs
  obtain ⟨i, hi⟩ := mem_img.1 hs
  have : i ∈ T := hT ▸ Finset.mem_univ i
  have hi' : nb w hw i = s := Fin.succ_injective _ (by rw [nb_succ, hi])
  simpa [T, hi'] using this

/-- **Least supports exist.** -/
theorem exists_minSupport {m : ℕ} (y : (X.obj (P m)).obj k) :
    ∃ T : Finset (Fin m), y ∈ (Fix X T).obj k ∧ ∀ S, y ∈ (Fix X S).obj k → T ⊆ S := by
  classical
  let 𝒮 : Finset (Finset (Fin m)) := Finset.univ.filter fun S => y ∈ (Fix X S).obj k
  refine ⟨𝒮.inf id, ?_, fun S hS => Finset.inf_le (f := id)
    (by simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and]; exact hS)⟩
  refine Finset.inf_induction (p := fun S => y ∈ (Fix X S).obj k) ?_ ?_ ?_
  · change y ∈ (Fix X Finset.univ).obj k
    rw [← Im_eq_Fix, Im_univ]; trivial
  · intro a ha b hb
    change y ∈ (Fix X (a ∩ b)).obj k
    rw [← Fix_inf]; exact ⟨ha, hb⟩
  · intro S hS
    simpa [𝒮] using hS

end Act

/-! ### Reductions of representatives -/

section Reduction

variable (X : PiCat ⥤ PtSSet.{u}) {n : PiCat} {k : SimplexCategoryᵒᵖ}

/-- The effective inputs of an operator: those not sent to the basepoint. -/
def effS {q : ℕ} {A B : FinPt} (d : DHom q A B) : Finset (Fin A.n) :=
  Finset.univ.filter fun i => d.α.toFun i.succ ≠ 0

lemma mem_effS {q : ℕ} {A B : FinPt} (d : DHom q A B) (i : Fin A.n) :
    i ∈ effS d ↔ d.α.toFun i.succ ≠ 0 := by simp [effS]

/-- **A reduction** of the representative `(𝐦, d, x)`: a nondegenerate `x₀ ∈ X(𝐩)` and an injection
`w : 𝐩 → 𝐦` of `Π` with `X(w) x₀ = X(e_E) x` (`E` the effective inputs of `d`) and `e = w^* d`. -/
def Reduces {m : PiCat} (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k) (p : ℕ)
    (e : DHom k.unop.len (FinPt.of p) n.obj) (x₀ : (X.obj (P p)).obj k) : Prop :=
  x₀ ∉ (L X p).obj k ∧ ∃ w : P p ⟶ m, Function.Injective w.hom.toFun ∧
    (piLift _ w.hom).comp d = e ∧ xm X w x₀ = xm X (ePi (effS d)) x

/-- The relation between reductions: a single permutation of `𝐩`. -/
def NFrel (n : PiCat) (k : SimplexCategoryᵒᵖ) (p : ℕ)
    (a b : DHom k.unop.len (FinPt.of p) n.obj × (X.obj (P p)).obj k) : Prop :=
  ∃ τ : Equiv.Perm (Fin p), a.1 = (piLift _ (permPi τ).hom).comp b.1 ∧ xm X (permPi τ) a.2 = b.2

lemma NFrel_equiv (p : ℕ) : Equivalence (NFrel X n k p) where
  refl a := ⟨1, by rw [permPi_one]; exact (DHom.id_comp _).symm, by rw [permPi_one, xm_id]⟩
  symm := by
    rintro ⟨e, x⟩ ⟨e', x'⟩ ⟨τ, h1, h2⟩
    change e = _ at h1
    change xm X (permPi τ) x = x' at h2
    refine ⟨τ⁻¹, ?_, ?_⟩
    · change e' = _
      rw [h1, ← DHom.assoc, piLift_comp', permPi_comp, mul_inv_cancel, permPi_one]
      exact (DHom.id_comp _).symm
    · change xm X (permPi τ⁻¹) x' = x
      rw [← h2, ← xm_comp, permPi_comp, inv_mul_cancel, permPi_one, xm_id]
  trans := by
    rintro ⟨e, x⟩ ⟨e', x'⟩ ⟨e'', x''⟩ ⟨τ, h1, h2⟩ ⟨τ', h3, h4⟩
    change e = _ at h1; change e' = _ at h3
    change xm X (permPi τ) x = x' at h2; change xm X (permPi τ') x' = x'' at h4
    refine ⟨τ' * τ, ?_, ?_⟩
    · change e = _
      rw [h1, h3, ← DHom.assoc, piLift_comp', permPi_comp]
    · change xm X (permPi (τ' * τ)) x = x''
      rw [← permPi_comp, xm_comp, h2, h4]

/-- The effective normal forms: an effective number `p` and a permutation orbit. -/
def NF (n : PiCat) (k : SimplexCategoryᵒᵖ) : Type u :=
  Σ p : ℕ, Quot (NFrel X n k p)

/-- The normal form of a reduction. -/
def NF.mk {p : ℕ} (e : DHom k.unop.len (FinPt.of p) n.obj) (x₀ : (X.obj (P p)).obj k) :
    NF X n k := ⟨p, Quot.mk _ (e, x₀)⟩

lemma NF.mk_eq_iff {p : ℕ} (e e' : DHom k.unop.len (FinPt.of p) n.obj)
    (x₀ x₀' : (X.obj (P p)).obj k) :
    NF.mk X e x₀ = NF.mk X e' x₀' ↔ NFrel X n k p (e, x₀) (e', x₀') := by
  constructor
  · intro h
    have h2 := (Sigma.mk.inj_iff.1 h).2
    have h3 : Quot.mk (NFrel X n k p) (e, x₀) = Quot.mk _ (e', x₀') := eq_of_heq h2
    exact (NFrel_equiv X p).eqvGen_iff.1 (Quot.eqvGen_exact h3)
  · intro h
    exact Sigma.ext rfl (heq_of_eq (Quot.sound h))

/-- **Existence of reductions.** -/
theorem exists_reduces {m : PiCat} (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k) :
    ∃ (p : ℕ) (e : DHom k.unop.len (FinPt.of p) n.obj) (x₀ : (X.obj (P p)).obj k),
      Reduces X d x p e x₀ := by
  classical
  set y := xm X (ePi (effS d)) x
  obtain ⟨T, hyT, hmin⟩ := exists_minSupport X (m := m.obj.n) y
  rw [← Im_eq_Fix] at hyT
  obtain ⟨y₀, hy₀⟩ := hyT
  change xm X (iPi T) y₀ = y at hy₀
  refine ⟨T.card, (piLift _ (iPi T).hom).comp d, y₀, ?_, iPi T, iPi_injective T, rfl, hy₀⟩
  intro hL
  obtain ⟨j, z, hz⟩ := (mem_L_iff X y₀).1 hL
  change xm X (iPi _) z = y₀ at hz
  let v : P _ ⟶ P m.obj.n := iPi (Finset.univ.erase j) ≫ iPi T
  have hv : Function.Injective v.hom.toFun := comp_injective (iPi_injective _) (iPi_injective _)
  have hyv : y ∈ (Fix X (img v)).obj k := by
    have hyz : y = xm X v z := by rw [← hy₀, ← hz]; exact (xm_comp X _ _ z).symm
    rw [hyz]; exact mem_Fix_xm X v z
  have h1 := Finset.card_le_card (hmin _ hyv)
  rw [card_img v hv, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin] at h1
  have : 0 < T.card := Fin.pos j
  omega

/-- **Uniqueness of reductions**, up to a single permutation. -/
theorem reduces_unique {m : PiCat} {d : DHom k.unop.len m.obj n.obj} {x : (X.obj m).obj k}
    {p p' : ℕ} {e : DHom k.unop.len (FinPt.of p) n.obj} {x₀ : (X.obj (P p)).obj k}
    {e' : DHom k.unop.len (FinPt.of p') n.obj} {x₀' : (X.obj (P p')).obj k}
    (h : Reduces X d x p e x₀) (h' : Reduces X d x p' e' x₀') : NF.mk X e x₀ = NF.mk X e' x₀' := by
  classical
  obtain ⟨hx₀, w, hw, rfl, hwx⟩ := h
  obtain ⟨hx₀', w', hw', rfl, hwx'⟩ := h'
  have hxx : xm X w x₀ = xm X w' x₀' := hwx.trans hwx'.symm
  have s1 : img w' ⊆ img w :=
    img_subset_of_mem_Fix X w' hw' hx₀' _ (hxx ▸ mem_Fix_xm X w x₀)
  have s2 : img w ⊆ img w' :=
    img_subset_of_mem_Fix X w hw hx₀ _ (hxx.symm ▸ mem_Fix_xm X w' x₀')
  have himg : img w = img w' := Finset.Subset.antisymm s2 s1
  have hp : p = p' := by rw [← card_img w hw, ← card_img w' hw', himg]
  subst hp
  -- the permutation `τ` with `w' = τ ≫ w`
  have hex : ∀ i : Fin p, ∃ i' : Fin p, nb w hw i' = nb w' hw' i := by
    intro i
    have : nb w' hw' i ∈ img w := himg ▸ (img_eq_map w' hw' ▸ Finset.mem_map_of_mem _
      (Finset.mem_univ i))
    rw [img_eq_map w hw] at this
    simpa using this
  let τf : Fin p → Fin p := fun i => (hex i).choose
  have hτf : ∀ i, nb w hw (τf i) = nb w' hw' i := fun i => (hex i).choose_spec
  have hτinj : Function.Injective τf := fun i j hij =>
    nb_injective w' hw' (by rw [← hτf, ← hτf, hij])
  let τ : Equiv.Perm (Fin p) := Equiv.ofBijective τf (Finite.injective_iff_bijective.1 hτinj)
  have hτw : permPi τ ≫ w = w' := by
    refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
    induction x using Fin.cases with
    | zero => exact (w.hom.map_zero).trans w'.hom.map_zero.symm
    | succ i =>
      change w.hom.toFun (τf i).succ = w'.hom.toFun i.succ
      rw [← nb_succ w hw, ← nb_succ w' hw', hτf]
  refine (NF.mk_eq_iff X _ _ _ _).2 ⟨τ⁻¹, ?_, ?_⟩
  · change (piLift _ w.hom).comp d = (piLift _ (permPi τ⁻¹).hom).comp ((piLift _ w'.hom).comp d)
    rw [← DHom.assoc, piLift_comp', ← hτw, ← Category.assoc, permPi_comp, mul_inv_cancel,
      permPi_one, Category.id_comp]
  · change xm X (permPi τ⁻¹) x₀ = x₀'
    apply xm_injective X w' hw'
    rw [← hxx, ← xm_comp, ← hτw, ← Category.assoc, permPi_comp, mul_inv_cancel, permPi_one,
      Category.id_comp]

/-- **Invariance under the coend relation.** A reduction of `(𝐦', u^* d, x)` is a reduction of
`(𝐦, d, X(u) x)`. -/
theorem reduces_of_rel {m' m : PiCat} (u : m' ⟶ m) (d : DHom k.unop.len m.obj n.obj)
    (x : (X.obj m').obj k) {p : ℕ} {e : DHom k.unop.len (FinPt.of p) n.obj}
    {x₀ : (X.obj (P p)).obj k} (h : Reduces X ((piLift _ u.hom).comp d) x p e x₀) :
    Reduces X d (xm X u x) p e x₀ := by
  classical
  obtain ⟨hx₀, w', hw', he, hwx⟩ := h
  set E' := effS ((piLift k.unop.len u.hom).comp d)
  have hsub : img w' ⊆ E' := img_subset_of_mem_Fix X w' hw' hx₀ E'
    (by rw [hwx]; exact ⟨x, rfl⟩)
  -- on the image of `w'`, `u` is nonzero
  have hu0 : ∀ i : Fin p, d.α.toFun (u.hom.toFun (w'.hom.toFun i.succ)) ≠ 0 := by
    intro i
    have : nb w' hw' i ∈ E' := hsub (by rw [img_eq_map w' hw']; simp)
    rw [mem_effS, nb_succ] at this
    exact this
  have hinj : Function.Injective (w' ≫ u).hom.toFun := by
    intro a b hab
    change u.hom.toFun (w'.hom.toFun a) = u.hom.toFun (w'.hom.toFun b) at hab
    have hπ := (isPi_iff_injOn u.hom).1 u.property
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ j =>
        exfalso
        have := hu0 j
        rw [← hab, w'.hom.map_zero, u.hom.map_zero, d.α.map_zero] at this
        exact this rfl
    | succ i =>
      have hne : u.hom.toFun (w'.hom.toFun i.succ) ≠ 0 := fun h0 => hu0 i (by rw [h0, d.α.map_zero])
      exact hw' (hπ _ _ hab hne)
  refine ⟨hx₀, w' ≫ u, hinj, ?_, ?_⟩
  · rw [← he, ← DHom.assoc, piLift_comp']
  · -- `e_{E'} ≫ u = u ≫ e_E`
    have hsq : ePi E' ≫ u = u ≫ ePi (effS d) := by
      refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
      induction x using Fin.cases with
      | zero =>
        change u.hom.toFun (eFun E' 0) = eFun (effS d) (u.hom.toFun 0)
        rw [eFun_zero, u.hom.map_zero, eFun_zero]
      | succ i =>
        change u.hom.toFun (eFun E' i.succ) = eFun (effS d) (u.hom.toFun i.succ)
        rw [eFun_succ]
        by_cases hi : i ∈ E'
        · rw [ite_eq_left hi]
          rw [mem_effS] at hi
          change d.α.toFun (u.hom.toFun i.succ) ≠ 0 at hi
          rcases Fin.eq_zero_or_eq_succ (u.hom.toFun i.succ) with h0 | ⟨j, hj⟩
          · rw [h0] at hi; exact absurd d.α.map_zero hi
          · rw [hj, eFun_succ, ite_eq_left]
            rw [mem_effS, ← hj]; exact hi
        · rw [ite_eq_right hi, u.hom.map_zero]
          rw [mem_effS, not_not] at hi
          change d.α.toFun (u.hom.toFun i.succ) = 0 at hi
          rcases Fin.eq_zero_or_eq_succ (u.hom.toFun i.succ) with h0 | ⟨j, hj⟩
          · rw [h0]; rfl
          · rw [hj, eFun_succ, ite_eq_right]
            rw [mem_effS, ← hj, not_not]; exact hi
    rw [xm_comp, hwx, ← xm_comp, hsq, xm_comp]

/-! ### The invariant -/

/-- The chosen normal form of a representative. -/
def nfRep {m : PiCat} (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k) : NF X n k :=
  NF.mk X (exists_reduces X d x).choose_spec.choose (exists_reduces X d x).choose_spec.choose_spec.choose

lemma nfRep_spec {m : PiCat} (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k) :
    Reduces X d x _ (exists_reduces X d x).choose_spec.choose
      (exists_reduces X d x).choose_spec.choose_spec.choose :=
  (exists_reduces X d x).choose_spec.choose_spec.choose_spec

lemma nfRep_eq {m : PiCat} {d : DHom k.unop.len m.obj n.obj} {x : (X.obj m).obj k} {p : ℕ}
    {e : DHom k.unop.len (FinPt.of p) n.obj} {x₀ : (X.obj (P p)).obj k}
    (h : Reduces X d x p e x₀) : nfRep X d x = NF.mk X e x₀ :=
  reduces_unique X (nfRep_spec X d x) h

/-- **The effective invariant** of a coend element. -/
def inv : DSet X n k → NF X n k :=
  DSet.lift (fun _ d x => nfRep X d x) fun u d x =>
    (nfRep_eq X (reduces_of_rel X u d x (nfRep_spec X _ x))).symm

lemma inv_mk {m : PiCat} (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k) :
    inv X (DSet.mk d x) = nfRep X d x := rfl

lemma inv_eq_of_reduces {m : PiCat} {d : DHom k.unop.len m.obj n.obj} {x : (X.obj m).obj k}
    {p : ℕ} {e : DHom k.unop.len (FinPt.of p) n.obj} {x₀ : (X.obj (P p)).obj k}
    (h : Reduces X d x p e x₀) : inv X (DSet.mk d x) = NF.mk X e x₀ :=
  nfRep_eq X h

/-- A fully effective representative with nondegenerate simplex is its own reduction. -/
theorem reduces_self {p : ℕ} (e : DHom k.unop.len (FinPt.of p) n.obj) (he : effS e = Finset.univ)
    {x₀ : (X.obj (P p)).obj k} (hx₀ : x₀ ∉ (L X p).obj k) : Reduces X e x₀ p e x₀ := by
  refine ⟨hx₀, 𝟙 _, fun a b h => h, ?_, ?_⟩
  · change (piLift _ (𝟙 (FinPt.of p))).comp e = e
    rw [piLift_id, DHom.id_comp]
  · rw [he, ePi_univ]

theorem inv_mk_of_full {p : ℕ} (e : DHom k.unop.len (FinPt.of p) n.obj)
    (he : effS e = Finset.univ) {x₀ : (X.obj (P p)).obj k} (hx₀ : x₀ ∉ (L X p).obj k) :
    inv X (DSet.mk (m := P p) e x₀) = NF.mk X e x₀ :=
  inv_eq_of_reduces X (reduces_self X e he hx₀)

/-- The effective number is at most the number of inputs of any representative. -/
theorem inv_fst_le {m : PiCat} (d : DHom k.unop.len m.obj n.obj) (x : (X.obj m).obj k) :
    (inv X (DSet.mk d x)).1 ≤ m.obj.n := by
  obtain ⟨-, w, hw, -, -⟩ := nfRep_spec X d x
  exact le_of_injective w hw

end Reduction

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.EffNF
