module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.SingleObj
public import Aesop.BuiltinRules
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The nerve of a group is a Kan complex

`infinite-delta-cone-prism-strict-lifting-obstruction`, B01, for an arbitrary group `G` (in
particular `C₂`): `X = N(B G)` (`B G = SingleObj G`).

* `lab F a b`: the edge label `F(a → b) ∈ G` of a simplex; simplices are determined by their labels
  (`ca_ext`), labels satisfy the cocycle law `lab_comp` (composition in `B G` is `g ≫ h = h * g`);
* `mkPot V`: the simplex with labels `V_b V_a⁻¹` of a potential `V`;
* `horn_fill`: every horn `Λ[n + 1, i] → X`, inner or outer, extends to `Δ[n + 1]`: put
  `V_t = a_{it}` for `i ≤ t` and `V_t = a_{ti}⁻¹` for `t < i`; every edge of a horn simplex lies in a
  horn triangle with `i`, whose cocycle law gives `a_{αβ} = V_β V_α⁻¹`;
* `kanComplex_nerve_singleObj : KanComplex (nerve (SingleObj G))`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GroupNerveKanComplex.GroupNerve

open SSet

variable {G : Type u} [Group G]

/-- **The edge label** `F(a → b)` of a simplex of `N(B G)`. -/
def lab {m : ℕ} (F : ComposableArrows (SingleObj G) m) (a b : Fin (m + 1)) (h : a ≤ b) : G :=
  F.map (homOfLE h)

lemma lab_comp {m : ℕ} (F : ComposableArrows (SingleObj G) m) {a b c : Fin (m + 1)} (h₁ : a ≤ b)
    (h₂ : b ≤ c) : lab F a c (h₁.trans h₂) = lab F b c h₂ * lab F a b h₁ := by
  unfold lab
  rw [← SingleObj.comp_as_mul, ← F.map_comp]
  rfl

lemma lab_self {m : ℕ} (F : ComposableArrows (SingleObj G) m) (a : Fin (m + 1)) : lab F a a le_rfl = 1 := by
  unfold lab
  rw [show homOfLE (le_refl a) = 𝟙 a from rfl, F.map_id]
  rfl

/-- **Simplices are determined by their edge labels.** -/
lemma ca_ext {m : ℕ} {F F' : ComposableArrows (SingleObj G) m}
    (h : ∀ (a b : Fin (m + 1)) (hab : a ≤ b), lab F a b hab = lab F' a b hab) : F = F' := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h a b (leOfHom f)

/-- **The simplex of a potential** `V`, with labels `V_b V_a⁻¹`. -/
def mkPot {m : ℕ} (V : Fin (m + 1) → G) : ComposableArrows (SingleObj G) m where
  obj _ := SingleObj.star G
  map {a b} _ := (V b * (V a)⁻¹ : G)
  map_id a := by
    change V a * (V a)⁻¹ = (1 : G)
    exact mul_inv_cancel _
  map_comp {a b c} _ _ := by
    change V c * (V a)⁻¹ = (V c * (V b)⁻¹) * (V b * (V a)⁻¹)
    group

lemma lab_mkPot {m : ℕ} (V : Fin (m + 1) → G) (a b : Fin (m + 1)) (h : a ≤ b) :
    lab (mkPot V) a b h = V b * (V a)⁻¹ := rfl

lemma lab_map {m d : ℕ} (F : ComposableArrows (SingleObj G) m) (θ : ⦋d⦌ ⟶ ⦋m⦌) (a b : Fin (d + 1)) (h : a ≤ b) :
    lab ((nerve (SingleObj G)).map θ.op F) a b h =
      lab F (θ.toOrderHom a) (θ.toOrderHom b) (θ.toOrderHom.monotone h) := rfl

/-! ### Horn filling -/

section Fill

variable {n : ℕ} {i : Fin (n + 2)} (t : (Λ[n + 1, i] : SSet.{u}) ⟶ nerve (SingleObj G))

/-- The value of the horn on a simplex of the horn. -/
abbrev hv {d : ℕ} (x : Δ[n + 1] _⦋d⦌) (hx : x ∈ (horn.{u} (n + 1) i).obj _) : ComposableArrows (SingleObj G) d :=
  t.app (op ⦋d⦌) ⟨x, hx⟩

lemma mem_horn_of {d d' : ℕ} {x : Δ[n + 1] _⦋d⦌} (hx : x ∈ (horn.{u} (n + 1) i).obj _) (s : Δ[n + 1] _⦋d'⦌)
    (hs : ∀ k, s k ∈ Set.range x ∨ s k = i) : s ∈ (horn.{u} (n + 1) i).obj _ := by
  rw [mem_horn_iff_notMem_range] at hx ⊢
  obtain ⟨j, hji, hj⟩ := hx
  refine ⟨j, hji, fun ⟨k, hk⟩ => ?_⟩
  rcases hs k with h | h
  · exact hj (hk ▸ h)
  · exact hji (hk ▸ h)

/-- The label of the horn on an edge of the horn. -/
def ev (α β : Fin (n + 2)) (h : α ≤ β) (hm : stdSimplex.edge (n + 1) α β h ∈ (horn.{u} (n + 1) i).obj _) : G :=
  lab (hv t _ hm) 0 1 (Fin.zero_le _)

/-- **Labels depend only on the endpoints.** -/
lemma lab_tv {d : ℕ} (x : Δ[n + 1] _⦋d⦌) (hx : x ∈ (horn.{u} (n + 1) i).obj _) (a b : Fin (d + 1)) (h : a ≤ b)
    (hm : stdSimplex.edge (n + 1) (x a) (x b) (stdSimplex.monotone_apply x h) ∈ (horn.{u} (n + 1) i).obj _) :
    lab (hv t x hx) a b h = ev t (x a) (x b) _ hm := by
  have e1 : (⟨stdSimplex.edge (n + 1) (x a) (x b) (stdSimplex.monotone_apply x h), hm⟩ :
      (Λ[n + 1, i] : SSet.{u}).obj (op ⦋1⦌)) =
      (Λ[n + 1, i] : SSet.{u}).map (SimplexCategory.mkOfLe a b h).op ⟨x, hx⟩ := by
    apply Subtype.ext
    apply stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  unfold ev hv
  rw [e1]
  erw [NatTrans.naturality_apply t]
  rfl

open Classical in
/-- The potential of a horn. -/
def pot (β : Fin (n + 2)) : G :=
  if hβ : i ≤ β then
    (if hm : stdSimplex.edge (n + 1) i β hβ ∈ (horn.{u} (n + 1) i).obj _ then ev t i β hβ hm else 1)
  else
    (if hm : stdSimplex.edge (n + 1) β i (le_of_not_ge hβ) ∈ (horn.{u} (n + 1) i).obj _ then
      (ev t β i _ hm)⁻¹ else 1)

lemma ev_tri (α β γ : Fin (n + 2)) (h₁ : α ≤ β) (h₂ : β ≤ γ)
    (hτ : stdSimplex.triangle α β γ h₁ h₂ ∈ (horn.{u} (n + 1) i).obj _)
    (m₁ : stdSimplex.edge (n + 1) α β h₁ ∈ (horn.{u} (n + 1) i).obj _)
    (m₂ : stdSimplex.edge (n + 1) β γ h₂ ∈ (horn.{u} (n + 1) i).obj _)
    (m₃ : stdSimplex.edge (n + 1) α γ (h₁.trans h₂) ∈ (horn.{u} (n + 1) i).obj _) :
    ev t α γ _ m₃ = ev t β γ h₂ m₂ * ev t α β h₁ m₁ := by
  have c := lab_comp (hv t _ hτ) (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  rw [lab_tv t _ hτ 0 2 _ m₃, lab_tv t _ hτ 1 2 _ m₂, lab_tv t _ hτ 0 1 _ m₁] at c
  exact c

/-- **Every edge label of a horn simplex is `V_β V_α⁻¹`.** -/
lemma ev_pot {d : ℕ} (x : Δ[n + 1] _⦋d⦌) (hx : x ∈ (horn.{u} (n + 1) i).obj _) (α β : Fin (n + 2)) (h : α ≤ β)
    (hα : α ∈ Set.range x) (hβ : β ∈ Set.range x)
    (hm : stdSimplex.edge (n + 1) α β h ∈ (horn.{u} (n + 1) i).obj _) :
    ev t α β h hm = pot t β * (pot t α)⁻¹ := by
  have mem : ∀ {d' : ℕ} (s : Δ[n + 1] _⦋d'⦌), (∀ k, s k = α ∨ s k = β ∨ s k = i) →
      s ∈ (horn.{u} (n + 1) i).obj _ := fun s hs => mem_horn_of hx s fun k => by
    rcases hs k with h | h | h
    · exact Or.inl (h ▸ hα)
    · exact Or.inl (h ▸ hβ)
    · exact Or.inr h
  by_cases h1 : i ≤ α
  · have h2 : i ≤ β := h1.trans h
    have mτ := mem (stdSimplex.triangle i α β h1 h) (fun k => by fin_cases k <;> simp [stdSimplex.triangle])
    have mia := mem (stdSimplex.edge (n + 1) i α h1) (fun k => by fin_cases k <;> simp [stdSimplex.edge])
    have mib := mem (stdSimplex.edge (n + 1) i β h2) (fun k => by fin_cases k <;> simp [stdSimplex.edge])
    have c := ev_tri t i α β h1 h mτ mia hm mib
    simp only [pot, dite_eq_left h1, dite_eq_left h2, dite_eq_left mia, dite_eq_left mib]
    rw [c]
    group
  · have h1' : α ≤ i := le_of_not_ge h1
    by_cases h2 : i ≤ β
    · have mτ := mem (stdSimplex.triangle α i β h1' h2) (fun k => by fin_cases k <;> simp [stdSimplex.triangle])
      have mai := mem (stdSimplex.edge (n + 1) α i h1') (fun k => by fin_cases k <;> simp [stdSimplex.edge])
      have mib := mem (stdSimplex.edge (n + 1) i β h2) (fun k => by fin_cases k <;> simp [stdSimplex.edge])
      have c := ev_tri t α i β h1' h2 mτ mai mib hm
      simp only [pot, dite_eq_right h1, dite_eq_left h2, dite_eq_left mai, dite_eq_left mib]
      rw [c]
      group
    · have h2' : β ≤ i := le_of_not_ge h2
      have mτ := mem (stdSimplex.triangle α β i h h2') (fun k => by fin_cases k <;> simp [stdSimplex.triangle])
      have mai := mem (stdSimplex.edge (n + 1) α i h1') (fun k => by fin_cases k <;> simp [stdSimplex.edge])
      have mbi := mem (stdSimplex.edge (n + 1) β i h2') (fun k => by fin_cases k <;> simp [stdSimplex.edge])
      have c := ev_tri t α β i h h2' mτ hm mbi mai
      simp only [pot, dite_eq_right h1, dite_eq_right h2, dite_eq_left mai, dite_eq_left mbi]
      rw [c]
      group

/-- **Every horn in `N(B G)` has a filler.** -/
theorem horn_fill : ∃ φ : Δ[n + 1] ⟶ nerve (SingleObj G), Λ[n + 1, i].ι ≫ φ = t := by
  refine ⟨SSet.yonedaEquiv.symm (mkPot (pot t) : (nerve (SingleObj G)) _⦋n + 1⦌), ?_⟩
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_)
  induction m using Opposite.rec with
  | op m =>
  obtain ⟨d⟩ := m
  obtain ⟨x, hx⟩ := y
  change (nerve (SingleObj G)).map (stdSimplex.objEquiv x).op (mkPot (pot t)) = hv t x hx
  refine ca_ext fun a b hab => ?_
  have hm : stdSimplex.edge (n + 1) (x a) (x b) (stdSimplex.monotone_apply x hab) ∈ (horn.{u} (n + 1) i).obj _ :=
    mem_horn_of hx _ fun k => by fin_cases k <;> simp [stdSimplex.edge]
  rw [lab_map, lab_mkPot, lab_tv t x hx a b hab hm, ev_pot t x hx _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hm]
  rfl

end Fill

/-- **`N(B G)` is a Kan complex**, for every group `G`. -/
instance kanComplex_nerve_singleObj : KanComplex (nerve (SingleObj G)) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨g, hg⟩ := hf.exists_desc
  obtain ⟨φ, hφ⟩ := horn_fill g
  refine ⟨φ, fun j hj => ?_⟩
  rw [← horn.ι_ι i j hj, Category.assoc, hφ, hg]

end StableAdams.GammaSpaceHomotopyTheory.GroupNerveKanComplex.GroupNerve
