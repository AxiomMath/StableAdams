module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CubeFiltration
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.CubeProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The attaching maps of the cube filtration of `𝔖K(x, y)`

For a monomorphism `i : L ⟶ K`, vertices `x, y` and a list `α = [c_r, …, c₁]` of cells
(listed from the **last** cell):

* `PrB x y α = HV(x, s₁) × Cub c₁ × HV(t₁, s₂) × ⋯ × Cub c_r × HV(t_r, y)`, nested from the left:
  `PrB x y (c :: α) = PrB x s_c α × (Cub c × HV(t_c, y))`;
* `φB x y α : PrB x y α ⟶ 𝔖K(x, y)`, composition;
* `QB x y α ⊆ PrB x y α`: some cube coordinate on the cube boundary;
* **`muL_φB_le`**: `muL (φB p) ≤ Σ mᵢ`, and `p ∈ QB ↔ muL (φB p) < Σ mᵢ`;
* **`cover_B'`**: every simplex of `𝔖K(x, y)` is `φB α p` for some `α` with `Σ mᵢ = muL`;
* **`inj_B`**: `φB` is jointly injective off the boundary parts.

No homotopy theory of the cube boundary is needed: the cube factors are compared by identities.
-/

open CategoryTheory Limits Opposite MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open _root_.SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
 StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
open StableAdams.SectionedFibrationClassification.Binerve (T)

variable {K L : SSet.{u}} (i : L ⟶ K) [Mono i]

/-- The total cube dimension of a list of cells. -/
def sumM (α : List (Cell i)) : ℕ := (α.map Cell.m).sum

omit [Mono i] in
lemma sumM_cons (c : Cell i) (α : List (Cell i)) : sumM i (c :: α) = sumM i α + c.m := by
  unfold sumM; rw [List.map_cons, List.sum_cons, Nat.add_comm]

/-- **The product of `L`-word factors and cubes along a list of cells.** -/
def PrB : K.obj (op (SimplexCategory.mk 0)) → K.obj (op (SimplexCategory.mk 0)) → List (Cell i) →
    SSet.{u}
  | x, y, [] => (HV i x y : SSet.{u})
  | x, y, c :: α => PrB x c.s0 α ⊗ (c.Cub ⊗ (HV i c.s1 y : SSet.{u}))

/-- **The composition map** `PrB x y α ⟶ 𝔖K(x, y)`. -/
def φB : (x y : K.obj (op (SimplexCategory.mk 0))) → (α : List (Cell i)) → (PrB i x y α ⟶ HB x y)
  | x, y, [] => (HV i x y).ι
  | x, y, c :: α => cmp3 (φB x c.s0 α) c.κ (HV i c.s1 y).ι

/-- **The boundary part**: some cube coordinate on the cube boundary. -/
def QB : (x y : K.obj (op (SimplexCategory.mk 0))) → (α : List (Cell i)) → (PrB i x y α).Subcomplex
  | _, _, [] => ⊥
  | x, y, c :: α => (QB x c.s0 α).unionProd
      (c.bd.unionProd (⊥ : (HV i c.s1 y : SSet.{u}).Subcomplex))

lemma φB_nil_app (x y : K.obj (op (SimplexCategory.mk 0))) {q : ℕ}
    (p : (PrB i x y []).obj (op (SimplexCategory.mk q))) :
    (φB i x y []).app _ p = (p : (HV i x y : SSet.{u}).obj (op (SimplexCategory.mk q))).1 := rfl

lemma mem_QB_cons (x y : K.obj (op (SimplexCategory.mk 0))) (c : Cell i) (α : List (Cell i))
    {U : SimplexCategoryᵒᵖ} (p : (PrB i x y (c :: α)).obj U) :
    p ∈ (QB i x y (c :: α)).obj U ↔ p.1 ∈ (QB i x c.s0 α).obj U ∨ p.2.1 ∈ c.bd.obj U := by
  change p ∈ ((QB i x c.s0 α).unionProd
    (c.bd.unionProd (⊥ : (HV i c.s1 y : SSet.{u}).Subcomplex))).obj U ↔ _
  constructor
  · rintro (⟨-, (⟨-, h⟩ | ⟨h, -⟩)⟩ | ⟨h, -⟩)
    · exact h.elim
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr ⟨h, trivial⟩
    · exact Or.inl ⟨trivial, Or.inr ⟨h, trivial⟩⟩

omit [Mono i] in
lemma nfh_comp {q : ℕ} {x y z : K.obj (op (SimplexCategory.mk 0))}
    (f : (HB x y).obj (op (SimplexCategory.mk q))) (g : (HB y z).obj (op (SimplexCategory.mk q))) :
    nfh ((f : mkO K q x ⟶ mkO K q y) ≫ (g : mkO K q y ⟶ mkO K q z)) = nfh f ++ nfh g :=
  (nfF q).map_comp _ _

omit [Mono i] in
lemma nfh_inj {q : ℕ} {x y : K.obj (op (SimplexCategory.mk 0))}
    {f g : (HB x y).obj (op (SimplexCategory.mk q))} (h : nfh f = nfh g) : f = g := by
  apply (nfEquiv q x y).symm.injective
  apply Subtype.ext
  rw [nfEquiv_symm, nfEquiv_symm]
  exact h

lemma nfh_φB_cons (x y : K.obj (op (SimplexCategory.mk 0))) (c : Cell i) (α : List (Cell i))
    {q : ℕ} (p : (PrB i x c.s0 α).obj (op (SimplexCategory.mk q)))
    (k : c.Cub.obj (op (SimplexCategory.mk q)))
    (v : (HV i c.s1 y : SSet.{u}).obj (op (SimplexCategory.mk q))) :
    nfh ((φB i x y (c :: α)).app _ ((p, k, v) : (PrB i x y (c :: α)).obj (op (SimplexCategory.mk q)))) =
      nfh ((φB i x c.s0 α).app _ p) ++ (nfh (c.κ.app _ k) ++ nfh v.1) := by
  have e1 := nfh_comp (q := q) ((φB i x c.s0 α).app _ p)
    (show (HB c.s0 y).obj (op (SimplexCategory.mk q)) from c.κ.app _ k ≫ v.1)
  have e2 := nfh_comp (q := q) (c.κ.app _ k) v.1
  exact e1.trans (congrArg _ e2)

/-- A hom simplex, as a morphism of the level category. -/
abbrev toM {q : ℕ} {x y : K.obj (op (SimplexCategory.mk 0))}
    (f : (HB x y).obj (op (SimplexCategory.mk q))) : mkO K q x ⟶ mkO K q y := f

/-- A morphism of the level category, as a hom simplex. -/
abbrev asH {q : ℕ} {x y : K.obj (op (SimplexCategory.mk 0))} (f : mkO K q x ⟶ mkO K q y) :
    (HB x y).obj (op (SimplexCategory.mk q)) := f

lemma id_mem_HV (x : K.obj (op (SimplexCategory.mk 0))) {q : ℕ} :
    asH (𝟙 (mkO K q x)) ∈ (HV i x x).obj (op (SimplexCategory.mk q)) := by
  intro b hb
  have e : nfh (q := q) (asH (𝟙 (mkO K q x))) = [] := (nfF q).map_id _
  have hb' : b ∈ ([] : List (NB K q)) := by rw [← e]; exact hb
  exact absurd hb' List.not_mem_nil

lemma comp_mem_HV {x y z : K.obj (op (SimplexCategory.mk 0))} {q : ℕ}
    {f : (HB x y).obj (op (SimplexCategory.mk q))} {g : (HB y z).obj (op (SimplexCategory.mk q))}
    (hf : f ∈ (HV i x y).obj _) (hg : g ∈ (HV i y z).obj _) :
    asH ((f : mkO K q x ⟶ mkO K q y) ≫ (g : mkO K q y ⟶ mkO K q z)) ∈ (HV i x z).obj _ := by
  intro b hb
  have hb' : b ∈ nfh f ++ nfh g := by rw [← nfh_comp]; exact hb
  rcases List.mem_append.1 hb' with h | h
  · exact hf b h
  · exact hg b h

/-- **The measure of a product point.** -/
theorem muL_φB_le : ∀ (x y : K.obj (op (SimplexCategory.mk 0))) (α : List (Cell i)) {q : ℕ}
    (p : (PrB i x y α).obj (op (SimplexCategory.mk q))),
    muL i (nfh ((φB i x y α).app _ p)) ≤ sumM i α ∧
      (p ∈ (QB i x y α).obj _ ↔ muL i (nfh ((φB i x y α).app _ p)) < sumM i α)
  | x, y, [], q, p => by
    rw [φB_nil_app, muL_HV i _ p.2]
    exact ⟨le_rfl, ⟨fun h => h.elim, fun h => absurd h (Nat.lt_irrefl _)⟩⟩
  | x, y, c :: α, q, ⟨p, k, v⟩ => by
    have ih := muL_φB_le x c.s0 α p
    rw [nfh_φB_cons, muL_append, muL_append, muL_HV i _ v.2, sumM_cons]
    have h1 := c.muL_κ_le k
    refine ⟨by omega, (mem_QB_cons i x y c α _).trans ⟨?_, ?_⟩⟩
    · rintro (h | h)
      · have := ih.2.1 h; omega
      · have := c.muL_κ_bd k ((c.mem_bd _).1 h); omega
    · intro h
      by_cases hb : k ∈ c.bd.obj _
      · exact Or.inr hb
      · refine Or.inl (ih.2.2 ?_)
        have := c.muL_κ_int k (not_not.1 ((c.mem_bd _).not.1 hb))
        omega

/-- Append an `L`-word to the last factor. -/
def appV {x y' y : K.obj (op (SimplexCategory.mk 0))} {q : ℕ} :
    (α : List (Cell i)) → (PrB i x y' α).obj (op (SimplexCategory.mk q)) →
      (HV i y' y : SSet.{u}).obj (op (SimplexCategory.mk q)) → (PrB i x y α).obj (op (SimplexCategory.mk q))
  | [], p, v => ⟨_, comp_mem_HV i p.2 v.2⟩
  | _ :: _, p, v => (p.1, p.2.1, ⟨_, comp_mem_HV i p.2.2.2 v.2⟩)

lemma φB_appV {x y' y : K.obj (op (SimplexCategory.mk 0))} {q : ℕ} :
    ∀ (α : List (Cell i)) (p : (PrB i x y' α).obj (op (SimplexCategory.mk q)))
      (v : (HV i y' y : SSet.{u}).obj (op (SimplexCategory.mk q))),
      (φB i x y α).app _ (appV i α p v) = toM ((φB i x y' α).app _ p) ≫ toM v.1
  | [], p, v => rfl
  | c :: α, p, v => by
    show toM ((φB i x c.s0 α).app _ p.1) ≫ toM (c.κ.app _ p.2.1) ≫ (toM p.2.2.1 ≫ toM v.1) =
      (toM ((φB i x c.s0 α).app _ p.1) ≫ toM (c.κ.app _ p.2.1) ≫ toM p.2.2.1) ≫ toM v.1
    simp only [Category.assoc]

/-- The cell of a normal bead not in `L`. -/
def cellOf {q : ℕ} (b : NB K q) (hb : b.Normal) (hl : ¬ InL i b) : Cell i := ⟨b.m, b.τ, hb.1, hl⟩

omit [Mono i] in
lemma κ_cellOf {q : ℕ} (b : NB K q) (hb : b.Normal) (hl : ¬ InL i b) :
    (cellOf i b hb hl).κ.app _ (ofFl b.F) = rz [b] b.src b.tgt ⟨rfl, rfl⟩ := by
  rw [Cell.κ_app]
  exact (Category.comp_id _).symm

omit [Mono i] in
lemma chn_split {q : ℕ} : ∀ (l₁ l₂ : List (NB K q)) {x z : K.obj (op (SimplexCategory.mk 0))},
    Chn x z (l₁ ++ l₂) → ∃ y, Chn x y l₁ ∧ Chn y z l₂
  | [], _, x, _, h => ⟨x, rfl, h⟩
  | b :: l₁, l₂, _, _, h => by
    obtain ⟨y, h1, h2⟩ := chn_split l₁ l₂ h.2
    exact ⟨y, ⟨h.1, h1⟩, h2⟩

omit [Mono i] in
lemma muL_singleton {q : ℕ} (b : NB K q) :
    muL i [b] = (open Classical in if InL i b then 0 else b.m) := by
  rw [muL_cons, muL_nil, Nat.add_zero]

/-- **Every normal word is a product point**, with total cube dimension its measure. -/
theorem cover_B {q : ℕ} (l : List (NB K q)) : ∀ (x y : K.obj (op (SimplexCategory.mk 0)))
    (hc : Chn x y l), (∀ b ∈ l, b.Normal) → ∃ (α : List (Cell i))
      (p : (PrB i x y α).obj (op (SimplexCategory.mk q))),
      (φB i x y α).app _ p = rz l x y hc ∧ sumM i α = muL i l := by
  induction l using List.reverseRecOn with
  | nil =>
    intro x y hc _
    subst hc
    exact ⟨[], ⟨asH (𝟙 (mkO K q x)), id_mem_HV i x⟩, rfl, rfl⟩
  | append_singleton l b ih =>
    intro x y hc hn
    obtain ⟨y', hc1, hc2⟩ := chn_split l [b] hc
    obtain ⟨hb1, hb2⟩ := hc2
    subst hb1 hb2
    obtain ⟨α, p, hp, hs⟩ := ih x b.src hc1 (fun b' hb' => hn b' (List.mem_append_left _ hb'))
    have hbn := hn b (List.mem_append_right _ List.mem_cons_self)
    have hrz : rz (l ++ [b]) x b.tgt hc = rz l x b.src hc1 ≫ rz [b] b.src b.tgt ⟨rfl, rfl⟩ :=
      rz_append l [b] hc1 ⟨rfl, rfl⟩
    rw [muL_append, muL_singleton]
    by_cases hl : InL i b
    · have hv : asH (rz [b] b.src b.tgt ⟨rfl, rfl⟩) ∈ (HV i b.src b.tgt).obj _ := by
        intro b' hb'
        have e : nfh (asH (rz [b] b.src b.tgt ⟨rfl, rfl⟩)) = [b] := nfF_rz [b] _ _ _
          (fun b'' hb'' => by rw [List.mem_singleton.1 hb'']; exact hbn)
        have hb'' : b' ∈ [b] := by rw [← e]; exact hb'
        rw [List.mem_singleton.1 hb'']; exact hl
      refine ⟨α, appV i α p ⟨_, hv⟩, ?_, ?_⟩
      · refine (φB_appV i α p ⟨_, hv⟩).trans ?_
        rw [hp, hrz]
      · rw [hs]; simp [hl]
    · refine ⟨cellOf i b hbn hl :: α, (p, ofFl b.F, ⟨asH (𝟙 (mkO K q b.tgt)), id_mem_HV i b.tgt⟩),
        ?_, ?_⟩
      · change toM ((φB i x b.src α).app _ p) ≫
          toM ((cellOf i b hbn hl).κ.app _ (ofFl b.F)) ≫ 𝟙 _ = _
        simp only [Category.comp_id]
        rw [κ_cellOf, hp, hrz]
        rfl
      · rw [sumM_cons, hs]; simp [hl, cellOf]

/-- **Every simplex of `𝔖K(x, y)` is a product point.** -/
theorem cover_B' {q : ℕ} {x y : K.obj (op (SimplexCategory.mk 0))}
    (f : (HB x y).obj (op (SimplexCategory.mk q))) :
    ∃ (α : List (Cell i)) (p : (PrB i x y α).obj (op (SimplexCategory.mk q))),
      (φB i x y α).app _ p = f ∧ sumM i α = muL i (nfh f) := by
  obtain ⟨⟨l, hn, hc⟩, rfl⟩ := (nfEquiv q x y).surjective f
  obtain ⟨α, p, hp, hs⟩ := cover_B i l x y hc hn
  refine ⟨α, p, hp, ?_⟩
  rw [hs]
  exact congrArg (muL i) (nfF_rz l x y hc hn).symm

/-! ### Joint injectivity -/

omit [Mono i] in
lemma split_unique {q : ℕ} (P : NB K q → Prop) :
    ∀ (l₁ l₁' : List (NB K q)) (b b' : NB K q) (r r' : List (NB K q)),
      (∀ x ∈ l₁, P x) → (∀ x ∈ l₁', P x) → ¬ P b → ¬ P b' →
      l₁ ++ b :: r = l₁' ++ b' :: r' → l₁ = l₁' ∧ b = b' ∧ r = r'
  | [], [], b, b', r, r', _, _, _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | [], x :: l₁', b, b', r, r', _, h₁', hb, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ h₁' x List.mem_cons_self) hb
  | x :: l₁, [], b, b', r, r', h₁, _, _, hb', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ h₁ x List.mem_cons_self) hb'
  | x :: l₁, x' :: l₁', b, b', r, r', h₁, h₁', hb, hb', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e, e'⟩ := split_unique P l₁ l₁' b b' r r' (fun y hy => h₁ y (List.mem_cons_of_mem _ hy))
      (fun y hy => h₁' y (List.mem_cons_of_mem _ hy)) hb hb' h.2
    exact ⟨by rw [h.1, e], e'⟩

omit [Mono i] in
/-- Splitting at the last bead outside `P`. -/
lemma split_unique_r {q : ℕ} (P : NB K q → Prop) (l₁ l₁' : List (NB K q)) (b b' : NB K q)
    (r r' : List (NB K q)) (hr : ∀ x ∈ r, P x) (hr' : ∀ x ∈ r', P x) (hb : ¬ P b) (hb' : ¬ P b')
    (h : l₁ ++ b :: r = l₁' ++ b' :: r') : l₁ = l₁' ∧ b = b' ∧ r = r' := by
  have h' := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at h'
  obtain ⟨e1, e2, e3⟩ := split_unique P r.reverse r'.reverse b b' l₁.reverse l₁'.reverse
    (fun x hx => hr x (List.mem_reverse.1 hx)) (fun x hx => hr' x (List.mem_reverse.1 hx)) hb hb' h'
  exact ⟨List.reverse_injective e3, e2, List.reverse_injective e1⟩

omit [Mono i] in
lemma cell_ext {c c' : Cell i} (hm : c.m = c'.m) (hτ : HEq c.τ c'.τ) : c = c' := by
  obtain ⟨m, τ, nd, nl⟩ := c
  obtain ⟨m', τ', nd', nl'⟩ := c'
  change m = m' at hm
  subst hm
  obtain rfl := eq_of_heq hτ
  rfl

lemma nfh_φB_int_cons (x y : K.obj (op (SimplexCategory.mk 0))) (c : Cell i) (α : List (Cell i))
    {q : ℕ} (p : (PrB i x c.s0 α).obj (op (SimplexCategory.mk q)))
    (k : c.Cub.obj (op (SimplexCategory.mk q)))
    (v : (HV i c.s1 y : SSet.{u}).obj (op (SimplexCategory.mk q))) (hk : c.Int k) :
    nfh ((φB i x y (c :: α)).app _ ((p, k, v) : (PrB i x y (c :: α)).obj (op (SimplexCategory.mk q)))) =
      nfh ((φB i x c.s0 α).app _ p) ++ c.bead k :: nfh v.1 := by
  rw [nfh_φB_cons, c.nfh_κ_int _ hk]
  rfl

/-- **Joint injectivity off the boundary parts.** -/
theorem inj_B : ∀ (x y : K.obj (op (SimplexCategory.mk 0))) (α α' : List (Cell i)) {q : ℕ}
    (p : (PrB i x y α).obj (op (SimplexCategory.mk q)))
    (p' : (PrB i x y α').obj (op (SimplexCategory.mk q))), p ∉ (QB i x y α).obj _ →
    p' ∉ (QB i x y α').obj _ → (φB i x y α).app _ p = (φB i x y α').app _ p' → α = α' ∧ HEq p p'
  | x, y, [], [], q, p, p', _, _, h => ⟨rfl, heq_of_eq (Subtype.ext h)⟩
  | x, y, [], c' :: α', q, p, ⟨p', k', v'⟩, _, hq', h => by
    exfalso
    have hi : c'.Int k' := by
      by_contra hc; exact hq' ((mem_QB_cons i _ _ _ _ _).2 (Or.inr hc))
    have e := congrArg nfh h
    rw [φB_nil_app, nfh_φB_int_cons i x y c' α' p' k' v' hi] at e
    exact c'.bead_notInL k' (p.2 _ (e ▸ List.mem_append_right _ List.mem_cons_self))
  | x, y, c :: α, [], q, ⟨p, k, v⟩, p', hq, _, h => by
    exfalso
    have hi : c.Int k := by
      by_contra hc; exact hq ((mem_QB_cons i _ _ _ _ _).2 (Or.inr hc))
    have e := congrArg nfh h
    rw [φB_nil_app, nfh_φB_int_cons i x y c α p k v hi] at e
    exact c.bead_notInL k (p'.2 _ (e ▸ List.mem_append_right _ List.mem_cons_self))
  | x, y, c :: α, c' :: α', q, ⟨p, k, v⟩, ⟨p', k', v'⟩, hq, hq', h => by
    have hi : c.Int k := by
      by_contra hc; exact hq ((mem_QB_cons i _ _ _ _ _).2 (Or.inr hc))
    have hi' : c'.Int k' := by
      by_contra hc; exact hq' ((mem_QB_cons i _ _ _ _ _).2 (Or.inr hc))
    have hr : p ∉ (QB i x c.s0 α).obj _ := fun h' => hq ((mem_QB_cons i _ _ _ _ _).2 (Or.inl h'))
    have hr' : p' ∉ (QB i x c'.s0 α').obj _ :=
      fun h' => hq' ((mem_QB_cons i _ _ _ _ _).2 (Or.inl h'))
    have e := congrArg nfh h
    rw [nfh_φB_int_cons i x y c α p k v hi, nfh_φB_int_cons i x y c' α' p' k' v' hi'] at e
    obtain ⟨e1, e2, e3⟩ := split_unique_r (InL i) _ _ _ _ _ _ v.2 v'.2 (c.bead_notInL _)
      (c'.bead_notInL _) e
    have hm : c.m = c'.m := congrArg NB.m e2
    have hcc : c = c' := cell_ext i hm (NB.mk.inj e2).2.1
    subst hcc
    have hF : toFl k = toFl k' := eq_of_heq (NB.mk.inj e2).2.2
    have hpc : k = k' := by
      rw [← ofFl_toFl k, ← ofFl_toFl k', hF]
    have hv : v = v' := Subtype.ext (nfh_inj e3)
    obtain ⟨rfl, hrest⟩ := inj_B x c.s0 α α' p p' hr hr' (nfh_inj e1)
    subst hv hpc
    exact ⟨rfl, heq_of_eq (congrArg (fun z => (z, k, v)) (eq_of_heq hrest))⟩

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
