module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.OuterHornFirstEdge
public import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.OuterHornLastEdge
public import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.LastHorn
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The vertex arrow of an edge of the coherent nerve, and the outer edges of a horn

The **vertex arrow** of an edge `F : T[1] → C` is the image of the vertex `{0, 1}` of `T[1](0, 1)`
(`vArrow`), in arbitrary universes. For the horn missing `0`, the
vertex `f_{01}` of the canonical cube map of `[0, 1]` (computed in the face `δ_m`) is the vertex arrow of
the horn's edge `0 → 1` up to the canonical identification of objects; similarly for the last edge of the
horn missing `m`. Invertibility in `π₀ C` is insensitive to these identifications.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CohEq

universe v u

open SSet CubeNerve Binerve CoherentHorn SimpComp CompCat

/-! ### Vertex arrows -/

/-- The objects `0, 1` of `T[1]`. -/
abbrev e0 : T.{v} 1 := SimplicialThickening.mk (ULift.up 0)
abbrev e1 : T.{v} 1 := SimplicialThickening.mk (ULift.up 1)

/-- The full path `{0, 1}` from `0` to `1`. -/
def fullP : SimplicialThickening.Path (e0.{v}).as (e1.{v}).as where
  I := Set.univ
  left := trivial
  right := trivial
  left_le k _ := by change (0 : Fin 2) ≤ k.down; exact Fin.zero_le _
  le_right k _ := by change k.down ≤ (1 : Fin 2); exact Fin.le_last _

/-- The vertex `{0, 1}` of `T[1](0, 1)`. -/
def pathV : (EnrichedCategory.Hom (e0.{v}) e1 : SSet.{v}) _⦋0⦌ := nerveEquiv.symm fullP

/-- The vertices of `T[1](0, 1)` form a singleton. -/
lemma pathV_eq (p : (EnrichedCategory.Hom (e0.{v}) e1 : SSet.{v}) _⦋0⦌) : p = pathV := by
  apply nerveEquiv.injective
  rw [pathV, Equiv.apply_symm_apply]
  apply SimplicialThickening.Path.ext
  ext k
  simp only [fullP, Set.mem_univ, iff_true]
  rcases k with ⟨k⟩
  fin_cases k
  · exact (nerveEquiv p).left
  · exact (nerveEquiv p).right

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- **The vertex arrow** of an edge of `N_hc C`. -/
def vArrow (F : (hcNerve.{v, u} O) _⦋1⦌) : (H (F.obj e0) (F.obj e1) : SSet.{v}) _⦋0⦌ :=
  (F.map e0 e1).app (op ⦋0⦌) pathV

/-- **Invertibility in `π₀ C` is insensitive to identifications of the objects.** -/
lemma isIso_vArr_eqToHom {a a' b b' : O} (ha : a = a') (hb : b = b') (e : H a b = H a' b') (f : (H a b) _⦋0⦌) :
    IsIso (vArr ((eqToHom e).app (op ⦋0⦌) f)) ↔ IsIso (vArr f) := by
  subst ha hb
  rfl

/-! ### The first edge of the horn missing `0` -/

section Zero

variable {n : ℕ}

/-- The edge `0 → 1` of `Δ[m]` (the map of `hornEdge`). -/
def e01 (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 2⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
    fun i i' h => show i.val ≤ i'.val from h⟩

lemma adm01 : Adm (0 : Fin (n + 3)) (e01 n) :=
  ⟨Fin.last (n + 2), fun e => by simp [Fin.ext_iff] at e, fun i e => by
    have := congrArg Fin.val e
    have hi : i.val < 2 := i.2
    change i.val = n + 2 at this
    omega⟩

lemma sm01 : StrictMono (e01 n).toOrderHom := fun i i' h => show i.val < i'.val from h

lemma hornEdge_eq_hσ : hornEdge.{max u v} (n + 2) (by omega) = hσ (e01 n) adm01 := rfl

/-- `e01 = θ ≫ δ_m` with `θ : [1] → [m - 1]` the edge `0 → 1`. -/
def th01 (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
    fun i i' h => show i.val ≤ i'.val from h⟩

lemma th01_comp : th01 n ≫ SimplexCategory.δ (Fin.last (n + 2)) = e01 n := by
  ext i : 3
  fin_cases i <;> rfl

lemma sm_th01 : StrictMono (th01 n).toOrderHom := fun i i' h => show i.val < i'.val from h

/-- **`f_{01}` is the vertex arrow of the horn's first edge**, up to the identification of objects. -/
theorem isIso_f01_of_edge (h : (horn.{max u v} (n + 2) (0 : Fin (n + 3)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
    (he : IsIso (vArr (vArrow (SSet.yonedaEquiv (hornEdge (n + 2) (by omega) ≫ h))))) :
    IsIso (vArr (f01 h)) := by
  have hl0 : (Fin.last (n + 2)).succAbove (0 : Fin (n + 2)) = 0 := by
    rw [Fin.succAbove_last]; rfl
  have hl1 : (Fin.last (n + 2)).succAbove (1 : Fin (n + 2)) = 1 := by
    rw [Fin.succAbove_last]; ext; simp
  have hθ0 : (th01 n ≫ SimplexCategory.δ (Fin.last (n + 2))).toOrderHom 0 = 0 := by rw [th01_comp]; rfl
  have hθ1 : (th01 n ≫ SimplexCategory.δ (Fin.last (n + 2))).toOrderHom 1 = 1 := by
    rw [th01_comp]; ext; rfl
  have hfull : ∀ s : Fin (n + 2), (th01 n).toOrderHom 0 < s → s < (th01 n).toOrderHom 1 →
      ∃ s'', (th01 n).toOrderHom s'' = s := fun s h1 h2 => by
    exfalso
    change (0 : ℕ) < s.val at h1
    change s.val < 1 at h2
    omega
  have e1' : fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one =
      canG h (hv0 n) (e01 n) adm01 sm01 0 1 0 1 rfl (by ext; rfl) (Fin.zero_le _) := by
    refine (fPc_eq h (hv0 n) 0 1 _ _ (Fin.last (n + 2)) (by simp [Fin.ext_iff])
      (fun hh => by have := hh.2; simp [Fin.lt_def] at this) 0 1 hl0 hl1 (Fin.zero_le _)).trans ?_
    refine (canG_preimage h (hv0 n) (SimplexCategory.δ (Fin.last (n + 2))) (adm_δ _ (by simp [Fin.ext_iff]))
      (strictMono_δ _) 0 1 0 1 ((th01 n).toOrderHom 0) ((th01 n).toOrderHom 1) hl0 hl1
      hθ0 hθ1 (Fin.zero_le _) (sm_th01.monotone (Fin.zero_le _))).trans ?_
    refine (canG_restrict h (hv0 n) (th01 n) sm_th01 _ _ _ 0 1 0 1 hθ0 hθ1 (Fin.zero_le _) hfull).symm.trans ?_
    exact canG_congr h (hv0 n) th01_comp _ _ _ _ 0 1 0 1 _ _ _ _ _
  unfold f01
  rw [e1']
  unfold canG cf tF tmap
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (isIso_vArr_eqToHom (congrArg (xo h (hv0 n)) (by ext; rfl)) (congrArg (xo h (hv0 n)) (by ext; rfl)) _ _).2 ?_
  refine (isIso_vArr_eqToHom (Fφ_obj h (hv0 n) _ _ _) (Fφ_obj h (hv0 n) _ _ _) _ _).2 ?_
  rw [pathV_eq ((cubeIso _).inv.app (op ⦋0⦌) _)]
  exact he

end Zero

/-! ### The last edge of the horn missing `m` -/

section Last

variable {n : ℕ}

/-- The edge `m - 1 → m` of `Δ[m]` (the map of `hornEdgeLast`). -/
def eL (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 2⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨n + 2 - 1 + i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
    fun i i' h => show n + 2 - 1 + i.val ≤ n + 2 - 1 + i'.val by have : i.val ≤ i'.val := h; omega⟩

lemma admL : Adm (Fin.last (n + 2)) (eL n) :=
  ⟨0, fun e => by simp [Fin.ext_iff] at e, fun i e => by
    have := congrArg Fin.val e
    change n + 2 - 1 + i.val = 0 at this
    omega⟩

lemma smL : StrictMono (eL n).toOrderHom := fun i i' h => by
  change n + 2 - 1 + i.val < n + 2 - 1 + i'.val
  have : i.val < i'.val := h
  omega

lemma hornEdgeLast_eq_hσ : hornEdgeLast.{max u v} (n + 2) (by omega) = hσ (eL n) admL := rfl

/-- `θ : [1] → [m - 1]`, the edge `m - 2 → m - 1`, with `θ ≫ δ_0 = eL`. -/
def thL (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨n + i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
    fun i i' h => show n + i.val ≤ n + i'.val by have : i.val ≤ i'.val := h; omega⟩

lemma thL_comp : thL n ≫ SimplexCategory.δ 0 = eL n := by
  ext i : 3
  fin_cases i <;> rfl

lemma sm_thL : StrictMono (thL n).toOrderHom := fun i i' h => by
  change n + i.val < n + i'.val
  have : i.val < i'.val := h
  omega

/-- **`f_{m-1, m}` is the vertex arrow of the horn's last edge**, up to the identification of objects. -/
theorem isIso_fL_of_edge (h : (horn.{max u v} (n + 2) (Fin.last (n + 2)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
    (he : IsIso (vArr (vArrow (SSet.yonedaEquiv (hornEdgeLast (n + 2) (by omega) ≫ h))))) :
    IsIso (vArr (fL h)) := by
  have hpn : (eL n).toOrderHom 0 = pn n := by ext; change n + 2 - 1 + 0 = n + 1; omega
  have hla : (eL n).toOrderHom 1 = Fin.last (n + 2) := by ext; change n + 2 - 1 + 1 = n + 2; omega
  have ha' : (0 : Fin (n + 3)).succAbove ((thL n).toOrderHom 0) = pn n := by
    rw [← hpn, ← thL_comp]; rfl
  have hb' : (0 : Fin (n + 3)).succAbove ((thL n).toOrderHom 1) = Fin.last (n + 2) := by
    rw [← hla, ← thL_comp]; rfl
  have hθ0 : (thL n ≫ SimplexCategory.δ 0).toOrderHom 0 = pn n := by rw [thL_comp]; exact hpn
  have hθ1 : (thL n ≫ SimplexCategory.δ 0).toOrderHom 1 = Fin.last (n + 2) := by rw [thL_comp]; exact hla
  have hfull : ∀ s : Fin (n + 2), (thL n).toOrderHom 0 < s → s < (thL n).toOrderHom 1 →
      ∃ s'', (thL n).toOrderHom s'' = s := fun s h1 h2 => by
    exfalso
    change n + 0 < s.val at h1
    change s.val < n + 1 at h2
    omega
  have e1' : fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last =
      canG h (hvL n) (eL n) admL smL (pn n) (Fin.last (n + 2)) 0 1 hpn hla (Fin.zero_le _) := by
    refine (fPc_eq h (hvL n) (pn n) (Fin.last (n + 2)) _ _ 0 (by simp [Fin.ext_iff])
      (fun hh => by have := hh.1; simp [Fin.lt_def] at this) _ _ ha' hb' (sm_thL.monotone (Fin.zero_le _))).trans ?_
    refine (canG_restrict h (hvL n) (thL n) sm_thL _ _ _ _ _ 0 1 hθ0 hθ1 (Fin.zero_le _) hfull).symm.trans ?_
    exact canG_congr h (hvL n) thL_comp _ _ _ _ _ _ 0 1 _ _ _ _ _
  unfold fL
  rw [e1']
  unfold canG cf tF tmap
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (isIso_vArr_eqToHom (congrArg (xo h (hvL n)) hpn) (congrArg (xo h (hvL n)) hla) _ _).2 ?_
  refine (isIso_vArr_eqToHom (Fφ_obj h (hvL n) _ _ _) (Fφ_obj h (hvL n) _ _ _) _ _).2 ?_
  rw [pathV_eq ((cubeIso _).inv.app (op ⦋0⦌) _)]
  exact he

end Last

end CohEq

end StableAdams.SectionedFibrationClassification
