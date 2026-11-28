module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.WreathAction
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.ConcatenationNaturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.HomOnPoints
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Twisted-equivariant morphisms have twisted-equivariant smash powers (generic)

The theorem `SplitAct.IsEquivariant.powAct` treats morphisms of split simplicial objects equivariant for one and the
same group. The Adams operation acts on the group as well (`g ↦ g^k`). Here, for a group endomorphism `ψ : G ⟶ G` over
`B` (`ψ ≫ pG = pG`):

* `IsEquivTw A A' φ ψ`: `(x · g) φ = (x φ) · (g ψ)` on complement points (pointed sense);
* `IsEquivTw.powActPt_survive`, `IsEquivTw.powActPt_collapse`;
* **`IsEquivTw.powAct`**: `(c · (σ, γ)) φ^{∧(n+1)} = (c φ^{∧(n+1)}) · (σ, γ ≫ ψ)` for every point `c`, with the
  twisted tuple `tupTw Γ ψ` (coordinates `γ_j ≫ ψ`).

The proofs are those of the untwisted case with the group twist carried through.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SplitSimplicial

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}
  {K L : SplitSimplicial B} {G : C} {pG : G ⟶ B} {e : B ⟶ G} {μ : pullback pG pG ⟶ G}
  {he : e ≫ pG = 𝟙 B} {hμ : μ ≫ pG = pullback.fst _ _ ≫ pG}
  (A : SplitAct K e μ he hμ) (A' : SplitAct L e μ he hμ) (φ : SplitSimplicial.Hom K L)
  (ψ : G ⟶ G) (hψ : ψ ≫ pG = pG)
  {s : SimplexCategory} {T : C} {n : ℕ}

/-- `φ` is equivariant along the group map `ψ`. -/
def IsEquivTw : Prop :=
  ∀ (s : SimplexCategory) {T : C} (x : T ⟶ K.obj' s) (g : T ⟶ G) (h : x ≫ K.p s = g ≫ pG),
    A.actPt x g h ≫ coprod.inr ≫ (φ.app s).hom =
      pullback.lift (x ≫ coprod.inr ≫ (φ.app s).hom) (g ≫ ψ)
        (by rw [Category.assoc, Category.assoc, SplitHom.comm, inr_splitStr, h, Category.assoc, hψ]) ≫
        actFull pG s (A'.a s)

variable {ψ} in
/-- The twisted tuple: coordinates `γ_j ≫ ψ`. -/
abbrev tupTw (Γ : Tuple pG n) (hψ : ψ ≫ pG = pG) : Tuple pG n :=
  ⟨Γ.Γ, Γ.pΓ, fun j => Γ.γ j ≫ ψ, fun j => by rw [Category.assoc, hψ, Γ.hγ]⟩

variable {A A' φ ψ hψ} (hφ : IsEquivTw A A' φ ψ hψ)
include hφ

lemma IsEquivTw.powActPt_survive (σ : Equiv.Perm (Fin (n + 1)))
    (x : T ⟶ (K.smashPow n).obj' s) (g : Fin (n + 1) → (T ⟶ G))
    (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG) (z : Fin (n + 1) → (T ⟶ L.obj' s))
    (hz : ∀ j, x ≫ K.prj s n j ≫ coprod.inr ≫ (φ.app s).hom = z j ≫ coprod.inr) :
    A.powActPt σ x g hg ≫ coprod.inr ≫ ((smashPowHom φ n).app s).hom =
      A'.powActPt σ (liftN (x ≫ (K.smashPow n).p s) n z (fun j => by
          have := hz j =≫ splitStr (L.p s)
          simp only [Category.assoc, SplitHom.comm, inr_splitStr, prj_p] at this
          exact this.symm)) (fun j => g j ≫ ψ)
        (fun j => by rw [liftN_p, Category.assoc, hψ]; exact hg j) ≫ coprod.inr := by
  have hz' : ∀ j, A.powActPt σ x g hg ≫ K.prj s n j ≫ coprod.inr ≫ (φ.app s).hom =
      A'.actPt (z (σ j)) (g j ≫ ψ) (by
        have := hz (σ j) =≫ splitStr (L.p s)
        simp only [Category.assoc, SplitHom.comm, inr_splitStr, prj_p] at this
        rw [← this, Category.assoc, hψ]; exact hg j) ≫ coprod.inr := by
    intro j
    rw [reassoc_of% (A.powActPt_prj σ x g hg j)]
    refine (Category.assoc _ _ _).symm.trans ((hφ s _ _ _).trans ?_)
    rw [liftEqG (by simpa only [Category.assoc] using hz (σ j)) rfl, actFull_inr]
    exact (Category.assoc _ _ _).symm
  rw [powHom_survive φ _ _ _ hz']
  congr 1
  apply prjN_ext n
  intro j
  rw [liftN_prj, A'.powActPt_prj]
  exact A'.actPt_congr (liftN_prj _ _ _ _).symm _ _

lemma IsEquivTw.powActPt_collapse (σ : Equiv.Perm (Fin (n + 1)))
    (x : T ⟶ (K.smashPow n).obj' s) (g : Fin (n + 1) → (T ⟶ G))
    (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG) (j₀ : Fin (n + 1)) (b : T ⟶ B)
    (hb : x ≫ K.prj s n j₀ ≫ coprod.inr ≫ (φ.app s).hom = b ≫ coprod.inl) :
    A.powActPt σ x g hg ≫ coprod.inr ≫ ((smashPowHom φ n).app s).hom = b ≫ coprod.inl := by
  have hb' : b = (g (σ.symm j₀) ≫ ψ) ≫ pG := by
    have := hb =≫ splitStr (L.p s)
    simp only [Category.assoc, SplitHom.comm, inr_splitStr, prj_p, inl_splitStr,
      Category.comp_id] at this
    rw [← this, Category.assoc, hψ]; exact hg _
  refine powHom_collapse φ _ _ (σ.symm j₀) b ?_
  rw [reassoc_of% (A.powActPt_prj σ x g hg (σ.symm j₀))]
  refine (Category.assoc _ _ _).symm.trans ((hφ s _ _ _).trans ?_)
  have e : x ≫ K.prj s n (σ (σ.symm j₀)) ≫ coprod.inr ≫ (φ.app s).hom = b ≫ coprod.inl := by
    rw [Equiv.apply_symm_apply]; exact hb
  rw [liftEqG ((Category.assoc _ _ _).trans e) rfl, actFull_base _ _ _ _ _ hb']

/-- **Twisted-equivariant morphisms have twisted-equivariant smash powers.** -/
theorem IsEquivTw.powAct (σ : Equiv.Perm (Fin (n + 1))) {Γ : Tuple pG n}
    (c : T ⟶ B ⨿ (K.smashPow n).obj' s) (t : T ⟶ Γ.Γ)
    (h : c ≫ splitStr ((K.smashPow n).p s) = t ≫ Γ.pΓ) :
    pullback.lift c t h ≫ A.powAct s σ Γ ≫ ((smashPowHom φ n).app s).hom =
      pullback.lift (c ≫ ((smashPowHom φ n).app s).hom) t
        (by rw [Category.assoc, SplitHom.comm, h]) ≫ A'.powAct s σ (tupTw Γ hψ) := by
  classical
  apply split_cases c
  · intro P q b hb
    have hbt : b = (q ≫ t) ≫ Γ.pΓ := by
      have := q ≫= h
      rw [reassoc_of% hb, inl_splitStr, Category.comp_id] at this
      rw [this, Category.assoc]
    have hb2 : q ≫ c ≫ ((smashPowHom φ n).app s).hom = b ≫ coprod.inl := by
      rw [reassoc_of% hb, SplitHom.base]
    conv_lhs => rw [← Category.assoc, comp_pullbackLift]
    conv_rhs => rw [← Category.assoc, comp_pullbackLift]
    rw [liftEqG hb rfl, liftEqG hb2 rfl, A.powAct_base_assoc _ _ hbt, SplitHom.base,
      A'.powAct_base (Γ := tupTw Γ hψ) _ _ hbt]
  · intro P q x hx
    have hxt : x ≫ (K.smashPow n).p s = (q ≫ t) ≫ Γ.pΓ := by
      have := q ≫= h
      rw [reassoc_of% hx, inr_splitStr] at this
      rw [this, Category.assoc]
    conv_lhs => rw [← Category.assoc, comp_pullbackLift]
    conv_rhs => rw [← Category.assoc, comp_pullbackLift]
    rw [liftEqG hx rfl, A.powAct_inr_assoc _ _ hxt]
    apply split_extN (n + 1) (fun j => x ≫ K.prj s n j ≫ coprod.inr ≫ (φ.app s).hom)
    intro P' q' hq
    conv_rhs => rw [← Category.assoc, comp_pullbackLift]
    by_cases hall : ∀ j, ∃ z : P' ⟶ L.obj' s,
        q' ≫ x ≫ K.prj s n j ≫ coprod.inr ≫ (φ.app s).hom = z ≫ coprod.inr
    · choose z hz using hall
      have hz' : ∀ j, (q' ≫ x) ≫ K.prj s n j ≫ coprod.inr ≫ (φ.app s).hom = z j ≫ coprod.inr :=
        fun j => (Category.assoc _ _ _).trans (hz j)
      have e0 : q' ≫ q ≫ c ≫ ((smashPowHom φ n).app s).hom =
          (q' ≫ x) ≫ coprod.inr ≫ ((smashPowHom φ n).app s).hom := by
        rw [reassoc_of% hx]; simp only [Category.assoc]
      rw [liftEqG (e0.trans (powHom_survive φ n (q' ≫ x) z hz')) rfl,
        A'.powAct_inr (Γ := tupTw Γ hψ) _ _ (by rw [liftN_p, Category.assoc, hxt]; simp only [Category.assoc]),
        ← Category.assoc, A.powActPt_comp, hφ.powActPt_survive σ (q' ≫ x) _ _ z hz']
      congr 1
      exact A'.powActPt_congr (liftN_indep _ _ _ _)
        (funext fun j => by change _ = _ ≫ Γ.γ j ≫ ψ; simp only [Category.assoc]) _
    · simp only [not_forall, not_exists] at hall
      obtain ⟨j₀, hj₀⟩ := hall
      obtain ⟨b, hb⟩ := (hq j₀).resolve_right (fun ⟨z, hz⟩ => hj₀ z hz)
      have hb' : (q' ≫ x) ≫ K.prj s n j₀ ≫ coprod.inr ≫ (φ.app s).hom = b ≫ coprod.inl :=
        (Category.assoc _ _ _).trans hb
      have e1 : q' ≫ q ≫ c ≫ ((smashPowHom φ n).app s).hom = b ≫ coprod.inl := by
        rw [← powHom_collapse φ n (q' ≫ x) j₀ b hb', reassoc_of% hx]
        simp only [Category.assoc]
      have hbt : b = (q' ≫ q ≫ t) ≫ Γ.pΓ := by
        have := e1 =≫ splitStr ((L.smashPow n).p s)
        simp only [Category.assoc, SplitHom.comm, inl_splitStr,
          Category.comp_id] at this
        rw [← this, reassoc_of% hx, inr_splitStr, Category.assoc, hxt]
      rw [liftEqG e1 rfl, A'.powAct_base (Γ := tupTw Γ hψ) _ _ hbt, ← Category.assoc, A.powActPt_comp,
        hφ.powActPt_collapse σ (q' ≫ x) _ _ j₀ b hb']

end StableAdams.ArithmeticFractureSquare.PointNerve
