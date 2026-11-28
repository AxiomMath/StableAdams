module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Gluing
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.HomIsoNaturality
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.MappingSpaceComparison
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.LetterCalculus
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The flagged necklace of a word

A word `w = (b₁, …, b_k)` of flagged beads `bᵢ = (σᵢ ∈ K_{mᵢ+1}, Fᵢ)` chaining from `x` to `y`
defines a flagged necklace: the necklace `Δ[m₁ + 1] ∨ ⋯ ∨ Δ[m_k + 1]`, the glued map to `K`, and the
flag `z_w ∈ 𝔖T(α, ω)_q` realized by the word of the bead simplices of `T` with the flags `Fᵢ`.

* `up`, `tailIn`: the inclusion of the tail necklace; `headB`: the first bead simplex;
* `nw w`: the bead word of `T`; it pushes forward along `glue` to `w` (`nw_push`);
* `rz_push`: `𝔖 g` on realizations is the realization of the pushed word (any `g : K ⟶ K'`);
* **`fnOf w`** and **`fnVal_fnOf : fnVal (fnOf w) = rz w`**: every simplex of `𝔖K(x, y)_q` is the
  value of a flagged necklace (with `nfEquiv`, surjectivity of the component map).
-/

open CategoryTheory Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

universe u

open Simplicial
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone

/-! ### The tail inclusion and the head bead -/

section Tail

variable {m : ℕ} {l : List ℕ} {U : SimplexCategory}

/-- Shift an ordinal map into the tail up by `m + 1`. -/
def up (m : ℕ) (g : U ⟶ ⦋tot l⦌) : U ⟶ ⦋tot (m :: l)⦌ :=
  SimplexCategory.mkHom ⟨fun t => ⟨(g.toOrderHom t).val + (m + 1), by
      have : (g.toOrderHom t).val < tot l + 1 := (g.toOrderHom t).isLt
      change _ < m + 1 + tot l + 1
      omega⟩,
    fun s t hst => Fin.le_def.2 (by
      have := Fin.le_def.1 (g.toOrderHom.monotone hst)
      simp only; omega)⟩

lemma up_val (g : U ⟶ ⦋tot l⦌) (t : Fin (U.len + 1)) :
    ((up (l := l) m g).toOrderHom t).val = (g.toOrderHom t).val + (m + 1) := rfl

lemma nok_up {g : U ⟶ ⦋tot l⦌} (hg : NOk (shL l) g) : NOk (shL (m :: l)) (up m g) := by
  rw [nok_iff (m :: l) rfl]
  intro v hv hlt
  have h1 : (g.toOrderHom 0).val + (m + 1) < v := hlt.1
  have h2 : v < (g.toOrderHom (Fin.last U.len)).val + (m + 1) := hlt.2
  rcases (isJ_cons m l v).1 hv with rfl | ⟨hv1, hv2⟩
  · omega
  · refine (nok_iff l rfl g).1 hg (v - (m + 1)) hv2 ⟨?_, ?_⟩
    · change (g.toOrderHom 0).val < v - (m + 1); omega
    · change v - (m + 1) < (g.toOrderHom (Fin.last U.len)).val; omega

lemma up_comp {V : SimplexCategory} (θ : V ⟶ U) (g : U ⟶ ⦋tot l⦌) :
    up m (θ ≫ g) = θ ≫ up m g := by
  ext t : 3; rfl

/-- **The inclusion of the tail necklace.** -/
def tailIn (m : ℕ) (l : List ℕ) : neck.{u} (shL l) ⟶ neck.{u} (shL (m :: l)) where
  app U := ↾fun a => ⟨up m a.g, nok_up a.ok⟩
  naturality U V θ := by
    ext a
    exact NSx.ext (up_comp θ.unop a.g)

lemma tailIn_g {V : SimplexCategoryᵒᵖ} (a : (neck.{u} (shL l)).obj V) :
    ((tailIn.{u} m l).app V a).g = up m a.g := rfl

lemma shift_up (g : U ⟶ ⦋tot l⦌) (h : m + 1 ≤ gF (up (l := l) m g)) : shift (up m g) h = g := by
  ext t : 3
  exact Fin.ext (by rw [shift_val, up_val]; omega)

/-- The first bead simplex `[0, m + 1] ⊆ [tot]`. -/
def headG (m : ℕ) (l : List ℕ) : ⦋m + 1⦌ ⟶ ⦋tot (m :: l)⦌ :=
  SimplexCategory.mkHom ⟨fun t => ⟨t.val, by
      have := t.isLt
      change _ < m + 1 + tot l + 1
      omega⟩, fun s t hst => hst⟩

lemma headG_val (t : Fin (m + 2)) : ((headG m l).toOrderHom t).val = t.val := rfl

lemma nok_headG : NOk (shL (m :: l)) (headG m l) := by
  rw [nok_iff (m :: l) rfl]
  intro v hv hlt
  have h1 : 0 < v := hlt.1
  have h2 : v < m + 1 := hlt.2
  rcases (isJ_cons m l v).1 hv with rfl | ⟨hv1, -⟩ <;> omega

/-- **The head bead** of `Δ[m + 1] ∨ T`. -/
def headB (m : ℕ) (l : List ℕ) : (neck.{u} (shL (m :: l))) _⦋m + 1⦌ := ⟨headG m l, nok_headG⟩

lemma cut_headG (h : gL (headG m l) ≤ m + 1) : cut (headG m l) h = 𝟙 _ := by
  ext t : 3; rfl

end Tail

/-! ### The glued map on the head bead and on the tail -/

section GlueBead

variable {X : SSet.{u}}

lemma glue_headB {m : ℕ} {l : List ℕ} (σ : X _⦋m + 1⦌) (bs : BD X l) (x y : X _⦋0⦌)
    (h : ChS x y (BD.cons σ bs)) :
    (glue (BD.cons σ bs) x y h).app _ (headB.{u} m l) = σ := by
  rw [glue_app]
  refine (gval_cons_lt σ bs x (headG m l) nok_headG (by
    change (0 : ℕ) < m + 1; omega)).trans ?_
  rw [cut_headG, op_id, Functor.map_id_apply]

lemma glue_tailIn {m : ℕ} {l : List ℕ} (σ : X _⦋m + 1⦌) (bs : BD X l) (x y : X _⦋0⦌)
    (h : ChS x y (BD.cons σ bs)) :
    tailIn.{u} m l ≫ glue (BD.cons σ bs) x y h = glue bs (v1 σ) y h.2 := by
  ext U a
  change gval (BD.cons σ bs) x (up m a.g) (nok_up a.ok) = gval bs (v1 σ) a.g a.ok
  have hge : m + 1 ≤ gF (up (l := l) m a.g) := by
    change m + 1 ≤ (a.g.toOrderHom 0).val + (m + 1); omega
  refine (gval_cons_ge σ bs x _ _ hge).trans ?_
  congr 1
  exact shift_up a.g hge

end GlueBead

/-! ### The bead word of a list shape -/

section Words

variable {K : SSet.{u}} {q : ℕ}

/-- The dimensions of a word of flagged beads. -/
abbrev wd (w : List (NB K q)) : List ℕ := w.map NB.m

/-- The underlying beads of a word. -/
def wS (w : List (NB K q)) : BD K (wd w) := match w with
  | [] => BD.nil
  | b :: w => BD.cons b.τ (wS w)

lemma chS_of_chn (w : List (NB K q)) {x y : K _⦋0⦌} (h : Chn x y w) : ChS x y (wS w) := by
  induction w generalizing x with
  | nil => exact (h : x = y)
  | cons b w ih => exact ⟨h.1, ih h.2⟩

/-- **The bead word of the necklace of a word**: the bead simplices with the flags of `w`. -/
def nw (w : List (NB K q)) : List (NB (neck.{u} (shL (wd w))) q) := match w with
  | [] => []
  | b :: w => ⟨b.m, headB b.m (wd w), b.F⟩ :: (nw w).map (NB.push (tailIn b.m (wd w)))

lemma vtx_headB_zero (m : ℕ) (l : List ℕ) :
    vtx (neck.{u} (shL (m :: l))) (headB m l) (tO _ 0) = nα (shL (m :: l)) :=
  nv_ext rfl

lemma vtx_headB_last (m : ℕ) (l : List ℕ) :
    vtx (neck.{u} (shL (m :: l))) (headB m l) (tO _ (Fin.last _)) =
      (tailIn.{u} m l).app _ (nα (shL l)) :=
  nv_ext (Fin.ext (by change m + 1 = 0 + (m + 1); omega))

lemma tailIn_ω (m : ℕ) (l : List ℕ) :
    (tailIn.{u} m l).app _ (nω (shL l)) = nω (shL (m :: l)) :=
  nv_ext (Fin.ext (by change tot l + (m + 1) = m + 1 + tot l; omega))

/-- The bead word chains from `α` to `ω`. -/
lemma chn_nw (w : List (NB K q)) :
    Chn (nα (shL (wd w))) (nω (shL (wd w))) (nw.{u} w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    refine ⟨vtx_headB_zero b.m (wd w), ?_⟩
    have e := vtx_headB_last.{u} b.m (wd w)
    have := chn_push (tailIn b.m (wd w)) (nw w) ih
    rw [tailIn_ω] at this
    exact chn_src e.symm this

lemma map_push_comp {K' K'' : SSet.{u}} (g : K ⟶ K') (g' : K' ⟶ K'') (l : List (NB K q)) :
    (l.map (NB.push g)).map (NB.push g') = l.map (NB.push (g ≫ g')) := by
  rw [List.map_map]; rfl

/-- **The bead word pushes forward to the word.** -/
lemma nw_push (w : List (NB K q)) {x y : K _⦋0⦌} (h : ChS x y (wS w)) :
    (nw.{u} w).map (NB.push (glue (wS w) x y h)) = w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    change NB.push _ ⟨b.m, headB b.m (wd w), b.F⟩ :: ((nw w).map (NB.push (tailIn b.m (wd w)))).map _ =
      b :: w
    rw [map_push_comp, show glue (wS (b :: w)) x y h = glue (BD.cons b.τ (wS w)) x y h from rfl,
      glue_tailIn b.τ (wS w) x y h, ih h.2]
    congr 1
    change (⟨b.m, (glue (BD.cons b.τ (wS w)) x y h).app _ (headB b.m (wd w)), b.F⟩ : NB K q) = b
    rw [glue_headB b.τ (wS w) x y h]

/-! ### `𝔖 g` on realizations -/

lemma rz_list_congr {x y : K _⦋0⦌} {l l' : List (NB K q)} (e : l = l') (h : Chn x y l)
    (h' : Chn x y l') : rz l x y h = rz l' x y h' := by
  subst e; rfl

lemma rz_ends {x y x' y' : K _⦋0⦌} (l : List (NB K q)) (h : Chn x y l) (h' : Chn x' y' l)
    (e1 : x = x') (e2 : y' = y) :
    eqToHom (congrArg (mkO K q) e1) ≫ rz l x' y' h' ≫ eqToHom (congrArg (mkO K q) e2) = rz l x y h := by
  subst e1 e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **`𝔖 g` on a realization is the realization of the pushed word.** -/
theorem rz_push {K' : SSet.{u}} (g : K ⟶ K') (l : List (NB K q)) (x y : K _⦋0⦌) (h : Chn x y l) :
    (((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) (rz l x y h) :
      mkO K' q (g.app _ x) ⟶ mkO K' q (g.app _ y)) =
      rz (l.map (NB.push g)) (g.app _ x) (g.app _ y) (chn_push g l h) := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact ((rigData g).lev q).map_id _
  | cons b l ih =>
    have hc : ((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) (rz (b :: l) x y h) =
        (gen (pushE g (⟨b.lt, h.1, rfl⟩ : @Quiver.Hom (Q K q) _ x b.tgt)) :
          mkO K' q (g.app _ x) ⟶ mkO K' q (g.app _ b.tgt)) ≫
          ((rigMap g).map (Rig.mk b.tgt) (Rig.mk y)).app (op ⦋q⦌) (rz l b.tgt y h.2) :=
      (((rigData g).lev q).map_comp _ _).trans
        (congrArg₂ (fun a c => a ≫ c) ((rigData g).lev_gen q _) rfl)
    refine hc.trans ?_
    rw [ih b.tgt h.2]
    refine Eq.trans ?_ (congrArg (gen _ ≫ ·)
      (rz_src (vtx_push g b.τ _) _ (chn_push g l h.2) _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (gen_eqToHom' _ _ (vtx_push g b.τ _)).symm)
    rfl

/-! ### The flagged necklace of a word -/

variable {x y : K _⦋0⦌}

/-- **The flagged necklace of a word** `w` from `x` to `y`. -/
noncomputable def fnOf (w : List (NB K q)) (h : Chn x y w) : FN K q x y where
  A := ⟨shL (wd w), glue (wS w) x y (chS_of_chn w h), glue_α _ _ _ _, glue_ω _ _ _ _⟩
  z := rz (nw.{u} w) _ _ (chn_nw w)

/-- **The value of the flagged necklace of a word is its realization.** -/
theorem fnVal_fnOf (w : List (NB K q)) (h : Chn x y w) : fnVal (fnOf w h) = rz w x y h := by
  unfold fnVal fnOf rH
  change (eqToHom (hom_transport2 K (glue_α (wS w) x y (chS_of_chn w h))
    (glue_ω (wS w) x y (chS_of_chn w h)))).app (op ⦋q⦌)
    (((rigMap (glue (wS w) x y (chS_of_chn w h))).map (Rig.mk (nα (shL (wd w))))
      (Rig.mk (nω (shL (wd w))))).app (op ⦋q⦌) (rz (nw.{u} w) _ _ (chn_nw w))) = _
  refine (homS_eqToHom_app (glue_α _ _ _ _) (glue_ω _ _ _ _) _ q _).trans ?_
  rw [rz_push]
  have hα := glue_α (wS w) x y (chS_of_chn w h)
  have hω := glue_ω (wS w) x y (chS_of_chn w h)
  have h2 : Chn ((glue (wS w) x y (chS_of_chn w h)).app _ (nα (shL (wd w))))
      ((glue (wS w) x y (chS_of_chn w h)).app _ (nω (shL (wd w)))) w := by
    rw [hα, hω]; exact h
  rw [rz_list_congr (nw_push w (chS_of_chn w h)) _ h2]
  exact rz_ends w h h2 hα.symm hω

end Words

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
