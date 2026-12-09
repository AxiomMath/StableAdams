module

public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.LatchingUnion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Attachment
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Comparison of cellular filtrations

Generic, for simplicial sets in `SSet.{u}`.

* `SigS P`: the levelwise sigma type of a family of simplicial sets, `sigI`, `sigDesc`, `sigMap`,
  with `sigIsColimit` (it is a coproduct) and **`sigMap_weak`** (coproducts of weak maps are weak);
* `sigSub Q ⊆ SigS P` for a family of subcomplexes, and `sigMap_res_weak`;
* **`cellular_weak`**: let `g : S ⟶ S'` be compatible with exhaustive increasing filtrations
  `F`, `F'` starting at `⊥`; suppose stage `d + 1` is obtained from stage `d`, on both sides, by
  attaching families `φ d α : P d α ⟶ S`, `φ' d α : P' d α ⟶ S'` (same index set) along exactly
  the subcomplexes `Q d α`, `Q' d α` (the points sent into stage `d`), jointly injectively off
  them; if comparison maps `β d α : P d α ⟶ P' d α` over `g` are weak and restrict to weak maps
  `Q d α ⟶ Q' d α`, then `g` is weak.

This is the homotopy-theoretic engine of the cube filtration of `𝔖K(x, y)` and of
`S(𝔖K, 𝔖L)(x, y)`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization

section Sigma

variable {I : Type u} (P : I → SSet.{u})

/-- **The levelwise sigma type.** -/
def SigS : SSet.{u} where
  obj U := Σ α, (P α).obj U
  map f := ↾fun x => ⟨x.1, (P x.1).map f x.2⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_id_apply _ _ _))
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_comp_apply _ _ _ _))

/-- The inclusion of a summand. -/
def sigI (α : I) : P α ⟶ SigS P where
  app _ := ↾fun x => ⟨α, x⟩
  naturality _ _ _ := rfl

variable {P}

/-- Maps out of the sigma type. -/
def sigDesc {S : SSet.{u}} (φ : ∀ α, P α ⟶ S) : SigS P ⟶ S where
  app U := ↾fun x => (φ x.1).app U x.2
  naturality U V f := by
    ext ⟨α, x⟩
    exact NatTrans.naturality_apply (φ α) f x

@[reassoc (attr := simp)]
lemma sigI_desc {S : SSet.{u}} (φ : ∀ α, P α ⟶ S) (α : I) : sigI P α ≫ sigDesc φ = φ α := rfl

lemma sigDesc_app {S : SSet.{u}} (φ : ∀ α, P α ⟶ S) (U : SimplexCategoryᵒᵖ)
    (x : (SigS P).obj U) : (sigDesc φ).app U x = (φ x.1).app U x.2 := rfl

lemma sig_hom_ext {S : SSet.{u}} {a b : SigS P ⟶ S} (h : ∀ α, sigI P α ≫ a = sigI P α ≫ b) :
    a = b := by
  ext U ⟨α, x⟩
  exact congrArg (fun f => f.app U x) (h α)

variable (P) in
/-- The cofan of the sigma type. -/
abbrev sigCofan : Cofan P := Cofan.mk (SigS P) (sigI P)

variable (P) in
/-- **The sigma type is a coproduct.** -/
def sigIsColimit : IsColimit (sigCofan P) :=
  Cofan.IsColimit.mk _ (fun s => sigDesc fun α => s.inj α) (fun _ _ => rfl)
    (fun s m hm => sig_hom_ext fun α => by rw [sigI_desc]; exact hm α)

/-- The sigma of a family of maps. -/
def sigMap {P' : I → SSet.{u}} (f : ∀ α, P α ⟶ P' α) : SigS P ⟶ SigS P' :=
  sigDesc fun α => f α ≫ sigI P' α

lemma sigMap_app {P' : I → SSet.{u}} (f : ∀ α, P α ⟶ P' α) (U : SimplexCategoryᵒᵖ)
    (x : (SigS P).obj U) : (sigMap f).app U x = ⟨x.1, (f x.1).app U x.2⟩ := rfl

/-- **Coproducts of weak maps are weak.** -/
theorem sigMap_weak {P' : I → SSet.{u}} (f : ∀ α, P α ⟶ P' α)
    (hf : ∀ α, SSetW.IsWeakEquivalence (f α)) : SSetW.IsWeakEquivalence (sigMap f) := by
  let e := (sigIsColimit P).coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor P))
  let e' := (sigIsColimit P').coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor P'))
  have hsq : sigMap f ≫ e'.hom = e.hom ≫ Limits.Sigma.map f := by
    apply sig_hom_ext
    intro α
    have h1 : sigI P α ≫ e.hom = Sigma.ι P α :=
      (sigIsColimit P).comp_coconePointUniqueUpToIso_hom _ ⟨α⟩
    have h2 : sigI P' α ≫ e'.hom = Sigma.ι P' α :=
      (sigIsColimit P').comp_coconePointUniqueUpToIso_hom _ ⟨α⟩
    have h3 : sigI P α ≫ sigMap f = f α ≫ sigI P' α := rfl
    rw [reassoc_of% h3, h2, reassoc_of% h1, Sigma.ι_map]
  have hs := SimplicialModelFunctionComplex.isWeakEquivalence_sigmaMap.{u, u} f hf
  have h3 : SSetW.IsWeakEquivalence (e.hom ≫ Limits.Sigma.map f) :=
    SSetW.IsWeakEquivalence.comp (SSetW.isWeakEquivalence_of_isIso e.hom) hs
  rw [← hsq] at h3
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso e'.hom) h3

/-- The sigma of a family of subcomplexes. -/
def sigSub (Q : ∀ α, (P α).Subcomplex) : (SigS P).Subcomplex where
  obj U := {x | x.2 ∈ (Q x.1).obj U}
  map f := fun x hx => (Q x.1).map f hx

/-- `Σ Q ≅ sigSub Q`. -/
def sigSubIso (Q : ∀ α, (P α).Subcomplex) :
    SigS (fun α => (Q α : SSet.{u})) ≅ (sigSub Q : SSet.{u}) where
  hom := SSet.Subcomplex.lift (sigMap fun α => (Q α).ι) (by
    rintro U _ ⟨⟨α, x⟩, rfl⟩
    exact x.2)
  inv :=
    { app := fun U => ↾fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma sigSub_le {P' : I → SSet.{u}} (f : ∀ α, P α ⟶ P' α) (Q : ∀ α, (P α).Subcomplex)
    (Q' : ∀ α, (P' α).Subcomplex) (hQ : ∀ α, Q α ≤ (Q' α).preimage (f α)) :
    sigSub Q ≤ (sigSub Q').preimage (sigMap f) :=
  fun U x hx => hQ x.1 U hx

/-- **Restrictions of coproducts of weak maps are weak.** -/
theorem sigMap_res_weak {P' : I → SSet.{u}} (f : ∀ α, P α ⟶ P' α) (Q : ∀ α, (P α).Subcomplex)
    (Q' : ∀ α, (P' α).Subcomplex) (hQ : ∀ α, Q α ≤ (Q' α).preimage (f α))
    (hf : ∀ α, SSetW.IsWeakEquivalence (res (f α) (Q α) (Q' α) (hQ α))) :
    SSetW.IsWeakEquivalence (res (sigMap f) (sigSub Q) (sigSub Q') (sigSub_le f Q Q' hQ)) := by
  have hsq : (sigSubIso Q).hom ≫ res (sigMap f) (sigSub Q) (sigSub Q') (sigSub_le f Q Q' hQ) =
      sigMap (fun α => res (f α) (Q α) (Q' α) (hQ α)) ≫ (sigSubIso Q').hom := rfl
  have h1 := sigMap_weak _ hf
  have h2 : SSetW.IsWeakEquivalence ((sigSubIso Q).hom ≫
      res (sigMap f) (sigSub Q) (sigSub Q') (sigSub_le f Q Q' hQ)) := by
    rw [hsq]; exact SSetW.IsWeakEquivalence.comp h1 (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) h2

end Sigma

/-! ### Comparison of cellular filtrations -/

section Cellular

variable {S S' : SSet.{u}} (g : S ⟶ S')

lemma weak_res_bot (h : (⊥ : S.Subcomplex) ≤ (⊥ : S'.Subcomplex).preimage g) :
    SSetW.IsWeakEquivalence (res g ⊥ ⊥ h) := by
  have : IsIso (res g ⊥ ⊥ h) :=
    ⟨⟨SSet.Subcomplex.isInitialBot.to _, SSet.Subcomplex.isInitialBot.hom_ext _ _,
      SSet.Subcomplex.isInitialBot.hom_ext _ _⟩⟩
  exact SSetW.isWeakEquivalence_of_isIso _

/-- **One attaching step**, with the attaching family given as a coproduct. -/
theorem cell_step_weak (F G : S.Subcomplex) (F' G' : S'.Subcomplex) (hFG : F ≤ G) (hFG' : F' ≤ G')
    (hF : F ≤ F'.preimage g) (hG : G ≤ G'.preimage g)
    (wF : SSetW.IsWeakEquivalence (res g F F' hF))
    {I : Type u} (P P' : I → SSet.{u}) (Q : ∀ α, (P α).Subcomplex) (Q' : ∀ α, (P' α).Subcomplex)
    (φ : ∀ α, P α ⟶ S) (φ' : ∀ α, P' α ⟶ S') (β : ∀ α, P α ⟶ P' α)
    (hβ : ∀ α, β α ≫ φ' α = φ α ≫ g) (hQβ : ∀ α, Q α ≤ (Q' α).preimage (β α))
    (wβ : ∀ α, SSetW.IsWeakEquivalence (β α))
    (wQ : ∀ α, SSetW.IsWeakEquivalence (res (β α) (Q α) (Q' α) (hQβ α)))
    (hrange : ∀ α, SSet.Subcomplex.range (φ α) ≤ G)
    (hrange' : ∀ α, SSet.Subcomplex.range (φ' α) ≤ G')
    (hcov : ∀ (n : SimplexCategoryᵒᵖ) (s : S.obj n), s ∈ G.obj n →
      s ∈ F.obj n ∨ ∃ α p, (φ α).app n p = s)
    (hcov' : ∀ (n : SimplexCategoryᵒᵖ) (s : S'.obj n), s ∈ G'.obj n →
      s ∈ F'.obj n ∨ ∃ α p, (φ' α).app n p = s)
    (hloc : ∀ α (n : SimplexCategoryᵒᵖ) (p : (P α).obj n), (φ α).app n p ∈ F.obj n ↔
      p ∈ (Q α).obj n)
    (hloc' : ∀ α (n : SimplexCategoryᵒᵖ) (p : (P' α).obj n), (φ' α).app n p ∈ F'.obj n ↔
      p ∈ (Q' α).obj n)
    (hinj : ∀ α α' (n : SimplexCategoryᵒᵖ) (p : (P α).obj n) (p' : (P α').obj n),
      p ∉ (Q α).obj n → p' ∉ (Q α').obj n → (φ α).app n p = (φ α').app n p' → α = α' ∧ HEq p p')
    (hinj' : ∀ α α' (n : SimplexCategoryᵒᵖ) (p : (P' α).obj n) (p' : (P' α').obj n),
      p ∉ (Q' α).obj n → p' ∉ (Q' α').obj n → (φ' α).app n p = (φ' α').app n p' →
        α = α' ∧ HEq p p') :
    SSetW.IsWeakEquivalence (res g G G' hG) := by
  have hA : att F (sigDesc φ) = sigSub Q := by
    ext n x
    exact hloc x.1 n x.2
  have hA' : att F' (sigDesc φ') = sigSub Q' := by
    ext n x
    exact hloc' x.1 n x.2
  have hsβ : sigMap β ≫ sigDesc φ' = sigDesc φ ≫ g := by
    apply sig_hom_ext
    intro α
    change (β α ≫ sigI P' α) ≫ sigDesc φ' = _
    rw [Category.assoc, sigI_desc, sigI_desc_assoc, hβ]
  have hr : ∀ {T : SSet.{u}} {G₀ : T.Subcomplex} {P₀ : I → SSet.{u}} (ψ : ∀ α, P₀ α ⟶ T),
      (∀ α, SSet.Subcomplex.range (ψ α) ≤ G₀) → SSet.Subcomplex.range (sigDesc ψ) ≤ G₀ := by
    rintro T G₀ P₀ ψ h n _ ⟨⟨α, p⟩, rfl⟩
    exact h α n ⟨p, rfl⟩
  have hc : ∀ {T : SSet.{u}} {F₀ G₀ : T.Subcomplex} {P₀ : I → SSet.{u}} (ψ : ∀ α, P₀ α ⟶ T),
      (∀ (n : SimplexCategoryᵒᵖ) (s : T.obj n), s ∈ G₀.obj n →
        s ∈ F₀.obj n ∨ ∃ α p, (ψ α).app n p = s) →
      G₀ ≤ F₀ ⊔ SSet.Subcomplex.range (sigDesc ψ) := by
    intro T F₀ G₀ P₀ ψ h n s hs
    rcases h n s hs with h1 | ⟨α, p, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨⟨α, p⟩, rfl⟩
  have hi : ∀ {T : SSet.{u}} {F₀ : T.Subcomplex} {P₀ : I → SSet.{u}}
      {Q₀ : ∀ α, (P₀ α).Subcomplex} (ψ : ∀ α, P₀ α ⟶ T), att F₀ (sigDesc ψ) = sigSub Q₀ →
      (∀ α α' (n : SimplexCategoryᵒᵖ) (p : (P₀ α).obj n) (p' : (P₀ α').obj n),
        p ∉ (Q₀ α).obj n → p' ∉ (Q₀ α').obj n → (ψ α).app n p = (ψ α').app n p' →
          α = α' ∧ HEq p p') →
      ∀ (n : SimplexCategoryᵒᵖ) (b b' : (SigS P₀).obj n), b ∉ (att F₀ (sigDesc ψ)).obj n →
        b' ∉ (att F₀ (sigDesc ψ)).obj n → (sigDesc ψ).app n b = (sigDesc ψ).app n b' → b = b' := by
    intro T F₀ P₀ Q₀ ψ hA₀ h n b b' hb hb' hbb'
    rw [hA₀] at hb hb'
    obtain ⟨e, he⟩ := h b.1 b'.1 n b.2 b'.2 hb hb' hbb'
    exact Sigma.ext e he
  have hAle : att F (sigDesc φ) ≤ (att F' (sigDesc φ')).preimage (sigMap β) :=
    att_le g (sigMap β) hsβ hF
  refine attach_weak g (sigMap β) hFG (hr φ hrange) (hc φ hcov) (hi φ hA hinj) hFG'
    (hr φ' hrange') (hc φ' hcov') (hi φ' hA' hinj') hsβ hF hG wF ?_ (sigMap_weak β wβ)
  exact res_congr (sigMap β) hA.symm hA'.symm (sigSub_le β Q Q' hQβ) _
    (sigMap_res_weak β Q Q' hQβ wQ)

/-- **Comparison of cellular filtrations.** -/
theorem cellular_weak (F : ℕ → S.Subcomplex) (F' : ℕ → S'.Subcomplex) (hF : Monotone F)
    (hF' : Monotone F') (htop : ⨆ k, F k = ⊤) (htop' : ⨆ k, F' k = ⊤) (h0 : F 0 = ⊥)
    (h0' : F' 0 = ⊥) (hle : ∀ k, F k ≤ (F' k).preimage g)
    (I : ℕ → Type u) (P P' : ∀ d, I d → SSet.{u}) (Q : ∀ d α, (P d α).Subcomplex)
    (Q' : ∀ d α, (P' d α).Subcomplex) (φ : ∀ d α, P d α ⟶ S) (φ' : ∀ d α, P' d α ⟶ S')
    (β : ∀ d α, P d α ⟶ P' d α) (hβ : ∀ d α, β d α ≫ φ' d α = φ d α ≫ g)
    (hQβ : ∀ d α, Q d α ≤ (Q' d α).preimage (β d α))
    (wβ : ∀ d α, SSetW.IsWeakEquivalence (β d α))
    (wQ : ∀ d α, SSetW.IsWeakEquivalence (res (β d α) (Q d α) (Q' d α) (hQβ d α)))
    (hrange : ∀ d α, SSet.Subcomplex.range (φ d α) ≤ F (d + 1))
    (hrange' : ∀ d α, SSet.Subcomplex.range (φ' d α) ≤ F' (d + 1))
    (hcov : ∀ d (n : SimplexCategoryᵒᵖ) (s : S.obj n), s ∈ (F (d + 1)).obj n →
      s ∈ (F d).obj n ∨ ∃ α p, (φ d α).app n p = s)
    (hcov' : ∀ d (n : SimplexCategoryᵒᵖ) (s : S'.obj n), s ∈ (F' (d + 1)).obj n →
      s ∈ (F' d).obj n ∨ ∃ α p, (φ' d α).app n p = s)
    (hloc : ∀ d α (n : SimplexCategoryᵒᵖ) (p : (P d α).obj n), (φ d α).app n p ∈ (F d).obj n ↔
      p ∈ (Q d α).obj n)
    (hloc' : ∀ d α (n : SimplexCategoryᵒᵖ) (p : (P' d α).obj n),
      (φ' d α).app n p ∈ (F' d).obj n ↔ p ∈ (Q' d α).obj n)
    (hinj : ∀ d α α' (n : SimplexCategoryᵒᵖ) (p : (P d α).obj n) (p' : (P d α').obj n),
      p ∉ (Q d α).obj n → p' ∉ (Q d α').obj n → (φ d α).app n p = (φ d α').app n p' →
        α = α' ∧ HEq p p')
    (hinj' : ∀ d α α' (n : SimplexCategoryᵒᵖ) (p : (P' d α).obj n) (p' : (P' d α').obj n),
      p ∉ (Q' d α).obj n → p' ∉ (Q' d α').obj n → (φ' d α).app n p = (φ' d α').app n p' →
        α = α' ∧ HEq p p') :
    SSetW.IsWeakEquivalence g := by
  refine weak_of_filtration g F F' hF hF' htop htop' hle fun k => ?_
  induction k with
  | zero =>
    have e : ∀ (h : F 0 ≤ (F' 0).preimage g), SSetW.IsWeakEquivalence (res g (F 0) (F' 0) h) := by
      rw [h0, h0']
      exact weak_res_bot g
    exact e _
  | succ d ih =>
    exact cell_step_weak g (F d) (F (d + 1)) (F' d) (F' (d + 1)) (hF (Nat.le_succ d))
      (hF' (Nat.le_succ d)) (hle d) (hle (d + 1)) ih (P d) (P' d) (Q d) (Q' d) (φ d) (φ' d) (β d)
      (hβ d) (hQβ d) (wβ d) (wQ d) (hrange d) (hrange' d) (hcov d) (hcov' d) (hloc d) (hloc' d)
      (hinj d) (hinj' d)

end Cellular

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
