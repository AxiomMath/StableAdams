module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizedCubeFiltration
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Joint injectivity of the attaching maps of `S(𝔖K, 𝔖L)(x, y)`

* `sc_cons_inj`: in the string category, `f ≫ ⟨e⟩ ≫ g = f' ≫ ⟨e⟩ ≫ g'` with `g, g'`
  letter-free forces `f = f'` and `g = g'`;
* `κ_eq_rzD`: the cube map at a cube point is the realization of its bead;
* **`inj_S`**: `φS` is jointly injective off the boundary parts.
-/

open CategoryTheory Limits Opposite MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open _root_.SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
  StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch

section SC

variable {V : Type u} {M E : V → V → Type u}

/-- **Cancellation of a letter in the string category.** -/
theorem sc_cons_inj {X a b Y : V} (e : E a b) (f f' : @Quiver.Hom (SC M E) _ X a)
    (g g' : @Quiver.Hom (SC M E) _ b Y) (hg : g.1 = []) (hg' : g'.1 = [])
    (h : f ≫ str [⟨a, b, e⟩] (single e) ≫ g = f' ≫ str [⟨a, b, e⟩] (single e) ≫ g') :
    f = f' ∧ g = g' := by
  obtain ⟨σ, s⟩ := f
  obtain ⟨σ', s'⟩ := f'
  obtain ⟨τ, t⟩ := g
  obtain ⟨τ', t'⟩ := g'
  change τ = [] at hg
  change τ' = [] at hg'
  subst hg hg'
  have h' : (⟨⟨a, b, e⟩ :: σ, (post s (𝟙 _), 𝟙 _ ≫ t)⟩ : Σ σ, PL M E X σ Y) =
      ⟨⟨a, b, e⟩ :: σ', (post s' (𝟙 _), 𝟙 _ ≫ t')⟩ := h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h'
  obtain ⟨-, rfl⟩ := List.cons.inj h1
  have h3 := Prod.mk.inj (eq_of_heq h2)
  rw [post_id, post_id] at h3
  refine ⟨Sigma.ext rfl (heq_of_eq h3.1), Sigma.ext rfl (heq_of_eq ?_)⟩
  have h4 := h3.2
  have h5 : ∀ u : PL M E b [] Y, (𝟙 (lw M b) ≫ (u : lw M b ⟶ lw M Y)) = u :=
    fun u => Category.id_comp (X := lw M b) (Y := lw M Y) u
  exact (h5 t).symm.trans (h4.trans (h5 t'))

lemma ltr_bead {q : ℕ} {K L : SSet.{u}} {i : L ⟶ K} {a b a' b' : K.obj (op (SimplexCategory.mk 0))}
    {e : Ex i q a b} {e' : Ex i q a' b'}
    (h : (⟨a, b, e⟩ : Ltr (Ex i q)) = ⟨a', b', e'⟩) : e.1 = e'.1 := by
  cases h; rfl

end SC

variable {K L : SSet.{u}} (i : L ⟶ K) [Mono i]
  (hs : Function.Surjective (i.app (op (SimplexCategory.mk 0))))

omit [Mono i] in
/-- **The cube map at a cube point is the realization of its bead.** -/
lemma κ_eq_rzD (c : Cell i) {q : ℕ} (k : c.Cub.obj (op (SimplexCategory.mk q))) :
    (c.κ.app _ k : toDeg q (rob c.s0) ⟶ toDeg q (rob c.s1)) = rzD (c.bead k) := by
  have e : c.κ.app _ k = c.κ.app _ (ofFl (toFl k)) := by rw [ofFl_toFl]
  rw [e, Cell.κ_app]
  exact (Category.comp_id _).symm

/-- The letter of an interior cube point. -/
def letK (c : Cell i) {q : ℕ} (k : c.Cub.obj (op (SimplexCategory.mk q))) (hk : c.Int k) :
    Ltr (Ex i q) :=
  ⟨c.s0, c.s1, ⟨c.bead k, c.bead_normal k hk, c.bead_notInL k, rfl, rfl⟩⟩

lemma strF_κS (c : Cell i) {q : ℕ} (k : c.Cub.obj (op (SimplexCategory.mk q))) (hk : c.Int k) :
    (strF i q).map (toL i hs ((κS i hs c).app _ k)) =
      str [letK i c k hk] (single (⟨c.bead k, c.bead_normal k hk, c.bead_notInL k, rfl, rfl⟩ :
        Ex i q c.s0 c.s1)) := by
  change (strF i q).map ((markLq i q).Q.map (c.κ.app _ k : toDeg q (rob c.s0) ⟶ toDeg q (rob c.s1)))
    = _
  rw [κ_eq_rzD]
  exact strF_rz_single (c.bead k) (c.bead_normal k hk) (c.bead_notInL k)

lemma lets_φS_cons (x y : KV K) (c : Cell i) (α : List (Cell i)) {q : ℕ}
    (p : (PrS i hs x c.s0 α).obj (op (SimplexCategory.mk q)))
    (k : c.Cub.obj (op (SimplexCategory.mk q)))
    (v : (HVS i hs c.s1 y : SSet.{u}).obj (op (SimplexCategory.mk q))) (hk : c.Int k) :
    letsH i hs ((φS i hs x y (c :: α)).app _
      ((p, k, v) : (PrS i hs x y (c :: α)).obj (op (SimplexCategory.mk q)))) =
      letK i c k hk :: letsH i hs ((φS i hs x c.s0 α).app _ p) := by
  unfold letsH
  rw [φS_cons_app, lets_comp, lets_comp, show lets (toL i hs v.1) = [] from v.2]
  unfold lets
  rw [strF_κS i hs c k hk]
  rfl

lemma letsH_φS_nil (x y : KV K) {q : ℕ} (p : (PrS i hs x y []).obj (op (SimplexCategory.mk q))) :
    letsH i hs ((φS i hs x y []).app _ p) = [] := p.2

/-- **Joint injectivity off the boundary parts.** -/
theorem inj_S : ∀ (x y : KV K) (α α' : List (Cell i)) {q : ℕ}
    (p : (PrS i hs x y α).obj (op (SimplexCategory.mk q)))
    (p' : (PrS i hs x y α').obj (op (SimplexCategory.mk q))), p ∉ (QS i hs x y α).obj _ →
    p' ∉ (QS i hs x y α').obj _ → (φS i hs x y α).app _ p = (φS i hs x y α').app _ p' →
      α = α' ∧ HEq p p'
  | x, y, [], [], q, p, p', _, _, h => ⟨rfl, heq_of_eq (Subtype.ext h)⟩
  | x, y, [], c' :: α', q, p, ⟨p', k', v'⟩, _, hq', h => by
    exfalso
    have hi : c'.Int k' := by
      by_contra hc; exact hq' ((mem_QS_cons i hs _ _ _ _ _).2 (Or.inr hc))
    have e := congrArg (letsH i hs) h
    rw [letsH_φS_nil, lets_φS_cons i hs x y c' α' p' k' v' hi] at e
    exact List.cons_ne_nil _ _ e.symm
  | x, y, c :: α, [], q, ⟨p, k, v⟩, p', hq, _, h => by
    exfalso
    have hi : c.Int k := by
      by_contra hc; exact hq ((mem_QS_cons i hs _ _ _ _ _).2 (Or.inr hc))
    have e := congrArg (letsH i hs) h
    rw [letsH_φS_nil, lets_φS_cons i hs x y c α p k v hi] at e
    exact List.cons_ne_nil _ _ e
  | x, y, c :: α, c' :: α', q, ⟨p, k, v⟩, ⟨p', k', v'⟩, hq, hq', h => by
    have hi : c.Int k := by
      by_contra hc; exact hq ((mem_QS_cons i hs _ _ _ _ _).2 (Or.inr hc))
    have hi' : c'.Int k' := by
      by_contra hc; exact hq' ((mem_QS_cons i hs _ _ _ _ _).2 (Or.inr hc))
    have hr : p ∉ (QS i hs x c.s0 α).obj _ :=
      fun h' => hq ((mem_QS_cons i hs _ _ _ _ _).2 (Or.inl h'))
    have hr' : p' ∉ (QS i hs x c'.s0 α').obj _ :=
      fun h' => hq' ((mem_QS_cons i hs _ _ _ _ _).2 (Or.inl h'))
    have e := congrArg (letsH i hs) h
    rw [lets_φS_cons i hs x y c α p k v hi, lets_φS_cons i hs x y c' α' p' k' v' hi'] at e
    obtain ⟨el, -⟩ := List.cons.inj e
    have eb := ltr_bead el
    have hm : c.m = c'.m := congrArg NB.m eb
    have hcc : c = c' := cell_ext i hm (NB.mk.inj eb).2.1
    subst hcc
    have hF : toFl k = toFl k' := eq_of_heq (NB.mk.inj eb).2.2
    have hpc : k = k' := by
      rw [← ofFl_toFl k, ← ofFl_toFl k', hF]
    subst hpc
    have h2 := congrArg (strF i q).map (show toL i hs ((φS i hs x y (c :: α)).app _
      ((p, k, v) : (PrS i hs x y (c :: α)).obj (op (SimplexCategory.mk q)))) =
      toL i hs ((φS i hs x y (c :: α')).app _
      ((p', k, v') : (PrS i hs x y (c :: α')).obj (op (SimplexCategory.mk q)))) from h)
    rw [φS_cons_app, φS_cons_app, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      Functor.map_comp, strF_κS i hs c k hi] at h2
    obtain ⟨h3, h4⟩ := sc_cons_inj _ _ _ _ _ v.2 v'.2 h2
    have hv : v = v' := Subtype.ext (strF_inj h4)
    obtain ⟨rfl, hrest⟩ := inj_S x c.s0 α α' p p' hr hr' (strF_inj h3)
    subst hv
    exact ⟨rfl, heq_of_eq (congrArg (fun z => (z, k, v)) (eq_of_heq hrest))⟩

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
