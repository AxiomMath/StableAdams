module

public import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.FaceComplexIntervalMap
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Interval systems on a finite face complex

An interval system on `L ⊆ Δ[N]` with values in `C`: objects `X a` at the vertices and for every
admissible interval `{a, b} ∪ M` of `L` a cube map `Φ a b M : (Δ[1])^M → C(X a, X b)`, satisfying the
three laws of the cubical coherent-nerve description: deletion at `0` (negative faces), composition at
`1` (positive faces), and identities on collapsed intervals. The interval maps `Iv L v` of any map
`v : L → N_hc C` form one (`ofMap`).

Derived laws: congruence, collapsed composites, transport of endpoints, and deletion of any set of
coordinates equal to `0`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O] {N : ℕ}

section Univ

universe w

lemma IAdm.empty_of_eq {L : (Δ[N] : SSet.{w}).Subcomplex} {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))}
    (h : IAdm L a b M) (hab : a = b) : M = ∅ := by
  subst hab
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  have := h.btw i hi
  exact absurd (lt_trans this.1 this.2) (lt_irrefl _)

end Univ

variable (O) in
/-- **An interval system** on `L` with values in `C`. -/
structure ISys (L : (Δ[N] : SSet.{max u v}).Subcomplex) where
  /-- the vertex objects -/
  X : ∀ a : Fin (N + 1), stdSimplex.face {a} ≤ L → O
  /-- the interval maps -/
  Φ : ∀ (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) (h : IAdm L a b M),
    Cb.{v} M ⟶ EnrichedCategory.Hom (V := SSet.{v}) (X a h.va) (X b h.vb)
  neg : ∀ (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) (h : IAdm L a b M) (k : Fin (N + 1)) (hk : k ∈ M)
    (U : SimplexCategoryᵒᵖ) (c : (Cb.{v} M).obj U), cv c (crd k hk) = cst 0 U →
    (Φ a b M h).app U c = (Φ a b (M.erase k) (h.erase k)).app U ((resC (Finset.erase_subset k M)).app U c)
  pos : ∀ (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) (h : IAdm L a b M) (k : Fin (N + 1)) (hk : k ∈ M)
    (U : SimplexCategoryᵒᵖ) (c : (Cb.{v} M).obj U), cv c (crd k hk) = cst 1 U →
    (Φ a b M h).app U c = (eComp SSet.{v} (X a h.va) (X k (h.pre hk).vb) (X b h.vb)).app U
      ((Φ a k _ (h.pre hk)).app U ((resC (Finset.filter_subset _ M)).app U c),
        (Φ k b _ (h.suf hk)).app U ((resC (Finset.filter_subset _ M)).app U c))
  self : ∀ (a : Fin (N + 1)) (h : IAdm L a a ∅), Φ a a ∅ h = toUnit _ ≫ eId SSet.{v} (X a h.va)

variable {L : (Δ[N] : SSet.{max u v}).Subcomplex}

/-- **The interval system of a map** `v : L → N_hc C`. -/
noncomputable def ISys.ofMap (v : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O) : ISys O L where
  X := ob L v
  Φ := Iv L v
  neg := fun a b M h k hk U c hc => Iv_neg a b M h k hk c hc
  pos := fun a b M h k hk U c hc => Iv_pos a b M h k hk c hc
  self := fun a h => Iv_self a h

namespace ISys

variable (S : ISys O L)

lemma X_congr {a a' : Fin (N + 1)} (h : a = a') (ha : stdSimplex.face {a} ≤ L) (ha' : stdSimplex.face {a'} ≤ L) :
    S.X a ha = S.X a' ha' := by subst h; rfl

/-- Congruence in the coordinate set. -/
lemma Φ_congr {a b : Fin (N + 1)} {M M' : Finset (Fin (N + 1))} (hM : M = M') (h : IAdm L a b M) (h' : IAdm L a b M')
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (c' : (Cb.{v} M').obj U)
    (hc : ∀ k (hk : k ∈ M) (hk' : k ∈ M'), cv c (crd k hk) = cv c' (crd k hk')) :
    (S.Φ a b M h).app U c = (S.Φ a b M' h').app U c' := by
  subst hM
  congr 1
  funext k
  exact hc k.1.down k.2 k.2

/-- **Transport of the endpoints.** -/
lemma Φ_transport {a b a' b' : Fin (N + 1)} {M M' : Finset (Fin (N + 1))} (ha : a = a') (hb : b = b') (hM : M = M')
    (h : IAdm L a b M) (h' : IAdm L a' b' M') {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (c' : (Cb.{v} M').obj U)
    (hc : ∀ k (hk : k ∈ M) (hk' : k ∈ M'), cv c (crd k hk) = cv c' (crd k hk')) :
    (eqToHom (homEq (S.X_congr ha h.va h'.va) (S.X_congr hb h.vb h'.vb))).app U ((S.Φ a b M h).app U c) =
      (S.Φ a' b' M' h').app U c' := by
  subst ha hb
  rw [eqToHom_refl]
  exact S.Φ_congr hM h h' c c' hc

/-- Collapsed intervals with any (necessarily empty) coordinate set. -/
lemma Φ_self' (a : Fin (N + 1)) (M : Finset (Fin (N + 1))) (h : IAdm L a a M) {U : SimplexCategoryᵒᵖ}
    (c : (Cb.{v} M).obj U) : (S.Φ a a M h).app U c = (eId SSet.{v} (S.X a h.va)).app U PUnit.unit := by
  obtain rfl := IAdm.empty_of_eq h rfl
  rw [S.self a h]
  rfl

/-- **A collapsed first interval**: `[a, c]` with `a = c`. -/
lemma Φ_collapse_left {a c b : Fin (N + 1)} (hac : a = c) {M M' M'' : Finset (Fin (N + 1))} (hM : M = M'')
    (h : IAdm L a b M) (h' : IAdm L a c M') (h'' : IAdm L c b M'') {U : SimplexCategoryᵒᵖ}
    (p : (Cb.{v} M).obj U) (q : (Cb.{v} M').obj U) (p'' : (Cb.{v} M'').obj U)
    (hp : ∀ k (hk : k ∈ M) (hk' : k ∈ M''), cv p (crd k hk) = cv p'' (crd k hk')) :
    (S.Φ a b M h).app U p = (eComp SSet.{v} (S.X a h.va) (S.X c h'.vb) (S.X b h.vb)).app U
      ((S.Φ a c M' h').app U q, (S.Φ c b M'' h'').app U p'') := by
  subst hac
  rw [S.Φ_self' a M' h' q]
  refine (S.Φ_congr hM h h'' p p'' hp).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{v} (S.X a h.va) (S.X b h.vb)) U)
    ((S.Φ a b M'' h'').app U p'')).symm

/-- **A collapsed second interval**: `[c, b]` with `c = b`. -/
lemma Φ_collapse_right {a c b : Fin (N + 1)} (hcb : c = b) {M M' M'' : Finset (Fin (N + 1))} (hM : M = M')
    (h : IAdm L a b M) (h' : IAdm L a c M') (h'' : IAdm L c b M'') {U : SimplexCategoryᵒᵖ}
    (p : (Cb.{v} M).obj U) (p' : (Cb.{v} M').obj U) (q : (Cb.{v} M'').obj U)
    (hp : ∀ k (hk : k ∈ M) (hk' : k ∈ M'), cv p (crd k hk) = cv p' (crd k hk')) :
    (S.Φ a b M h).app U p = (eComp SSet.{v} (S.X a h.va) (S.X c h'.vb) (S.X b h.vb)).app U
      ((S.Φ a c M' h').app U p', (S.Φ c b M'' h'').app U q) := by
  subst hcb
  rw [S.Φ_self' c M'' h'' q]
  refine (S.Φ_congr hM h h' p p' hp).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{v} (S.X a h.va) (S.X c h.vb)) U)
    ((S.Φ a c M' h').app U p')).symm

/-- **A strict composite**: the positive face at an interior vertex. -/
lemma Φ_comp_strict {a c b : Fin (N + 1)} {M M' M'' : Finset (Fin (N + 1))} (h : IAdm L a b M) (hc : c ∈ M)
    (h' : IAdm L a c M') (h'' : IAdm L c b M'') (hM' : M.filter (· < c) = M') (hM'' : M.filter (c < ·) = M'')
    {U : SimplexCategoryᵒᵖ} (p : (Cb.{v} M).obj U) (p' : (Cb.{v} M').obj U) (p'' : (Cb.{v} M'').obj U)
    (hpc : cv p (crd c hc) = cst 1 U)
    (hp' : ∀ k (hk : k ∈ M) (hk' : k ∈ M'), cv p (crd k hk) = cv p' (crd k hk'))
    (hp'' : ∀ k (hk : k ∈ M) (hk' : k ∈ M''), cv p (crd k hk) = cv p'' (crd k hk')) :
    (S.Φ a b M h).app U p = (eComp SSet.{v} (S.X a h.va) (S.X c h'.vb) (S.X b h.vb)).app U
      ((S.Φ a c M' h').app U p', (S.Φ c b M'' h'').app U p'') := by
  rw [S.pos a b M h c hc U p hpc]
  congr 1
  refine Prod.ext ?_ ?_
  · exact S.Φ_congr hM' _ _ _ _ fun k hk hk' => hp' k _ hk'
  · exact S.Φ_congr hM'' _ _ _ _ fun k hk hk' => hp'' k _ hk'

/-- **Deleting any set of coordinates equal to `0`.** -/
lemma Φ_zeros (a b : Fin (N + 1)) (M M' : Finset (Fin (N + 1))) (hsub : M' ⊆ M) (h : IAdm L a b M) (h' : IAdm L a b M')
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (c' : (Cb.{v} M').obj U)
    (hc : ∀ k (hk : k ∈ M) (hk' : k ∈ M'), cv c (crd k hk) = cv c' (crd k hk'))
    (h0 : ∀ k (hk : k ∈ M), k ∉ M' → cv c (crd k hk) = cst 0 U) :
    (S.Φ a b M h).app U c = (S.Φ a b M' h').app U c' := by
  classical
  induction hn : (M \ M').card generalizing M with
  | zero =>
    have : M = M' := by
      refine Finset.Subset.antisymm (fun x hx => ?_) hsub
      by_contra hx'
      have : x ∈ M \ M' := Finset.mem_sdiff.2 ⟨hx, hx'⟩
      rw [Finset.card_eq_zero.1 hn] at this
      exact absurd this (Finset.notMem_empty _)
    exact S.Φ_congr this h h' c c' hc
  | succ n ih =>
    obtain ⟨k, hk⟩ : (M \ M').Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hkM, hkM'⟩ := Finset.mem_sdiff.1 hk
    rw [S.neg a b M h k hkM U c (h0 k hkM hkM')]
    refine ih (M.erase k) (fun x hx => Finset.mem_erase.2 ⟨fun e => hkM' (e ▸ hx), hsub hx⟩) (h.erase k) _
      (fun x hx hx' => hc x _ hx') (fun x hx hx' => h0 x _ hx') ?_
    rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hk, hn]
    rfl

end ISys

end SufCone

end StableAdams.SectionedFibrationClassification
