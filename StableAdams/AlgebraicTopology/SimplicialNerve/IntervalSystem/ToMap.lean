module

public import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller

@[expose] public section

/-!
# Maps from a face complex into the coherent nerve from an interval system

An interval system `S` on `L ⊆ Δ[N]` defines a map `S.toMap : L → N_hc C`: a simplex `y : [n] → [N]` of
`L` goes to the coherent simplex with objects `X (y k)` and, for `k ≤ l`, the cube map
`(Δ[1])^{(k, l)} → (Δ[1])^{M} → C(X (y k), X (y l))` given by the direct image along `y` into the
global coordinates `M = y((k, l)) ∩ (y k, y l)` followed by `Φ (y k) (y l) M`. The composition law
holds by the positive-face law (or the identity law on a collapsed interval), and the operators by the
negative-face law (coordinates outside the image read `0`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O] {N : ℕ}

lemma d1_ext {U : SimplexCategoryᵒᵖ} {x y : (Δ[1] : SSet.{v}).obj U}
    (h : ∀ t, (stdSimplex.objEquiv x).toOrderHom t = (stdSimplex.objEquiv y).toOrderHom t) : x = y := by
  apply stdSimplex.objEquiv.injective
  ext t : 3
  exact h t

lemma cv_crd_congr {N : ℕ} {M : Finset (Fin (N + 1))} {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U)
    {x x' : Fin (N + 1)} (h : x = x') (hx : x ∈ M) (hx' : x' ∈ M) : cv c (crd x hx) = cv c (crd x' hx') := by
  subst h; rfl

lemma cst_val (ε : Fin 2) (U : SimplexCategoryᵒᵖ) (t) : (stdSimplex.objEquiv (cst.{v} ε U)).toOrderHom t = ε := rfl

/-! ### The global coordinates of a simplex -/

section Simplex

universe w

variable {L : (Δ[N] : SSet.{w}).Subcomplex} {n : ℕ} (y : ⦋n⦌ ⟶ ⦋N⦌)

/-- The global coordinates of the interval `[k, l]` of a simplex `y`. -/
def Mk (k l : Fin (n + 1)) : Finset (Fin (N + 1)) :=
  ((Finset.univ.filter (fun s => k < s ∧ s < l)).image y.toOrderHom).filter
    (fun b => y.toOrderHom k < b ∧ b < y.toOrderHom l)

variable {y} in
lemma mem_Mk {k l : Fin (n + 1)} {b : Fin (N + 1)} :
    b ∈ Mk y k l ↔ (∃ s, k < s ∧ s < l ∧ y.toOrderHom s = b) ∧ y.toOrderHom k < b ∧ b < y.toOrderHom l := by
  simp only [Mk, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨s, ⟨h1, h2⟩, rfl⟩, h3⟩; exact ⟨⟨s, h1, h2, rfl⟩, h3⟩
  · rintro ⟨⟨s, h1, h2, rfl⟩, h3⟩; exact ⟨⟨s, ⟨h1, h2⟩, rfl⟩, h3⟩

variable (hy : stdSimplex.objEquiv.symm y ∈ L.obj (op ⦋n⦌))
include hy

lemma face_y : stdSimplex.face (Finset.univ.image y.toOrderHom) ≤ L := by
  have := OrdJoin.face_image_le hy
  rwa [Equiv.apply_symm_apply] at this

lemma vy (k : Fin (n + 1)) : stdSimplex.face {y.toOrderHom k} ≤ L :=
  vert_le (face_y y hy) (Finset.mem_image_of_mem _ (Finset.mem_univ k))

lemma hMk (k l : Fin (n + 1)) (hkl : k ≤ l) : IAdm L (y.toOrderHom k) (y.toOrderHom l) (Mk y k l) where
  le := y.toOrderHom.monotone hkl
  btw i hi := (mem_Mk.1 hi).2
  face := by
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 ?_) (face_y y hy)
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
    · obtain ⟨⟨s, -, -, rfl⟩, -⟩ := mem_Mk.1 hb
      exact Finset.mem_image_of_mem _ (Finset.mem_univ s)

omit hy

/-- The coordinates of `M` inside the open interval `(y k, y l)`. -/
def ιM (k l : Fin (n + 1)) :
    Crd.{v} (Mk y k l) → Int (y.toOrderHom.uliftMap (tt.{v} k).as) (y.toOrderHom.uliftMap (tt.{v} l).as) :=
  fun b => ⟨b.1, (mem_Mk.1 b.2).2.1, (mem_Mk.1 b.2).2.2⟩

/-- **The direct image into the global coordinates.** -/
noncomputable def gpm (k l : Fin (n + 1)) (hkl : k ≤ l) : Cube (Int (tt.{v} k).as (tt l).as) ⟶ Cb.{v} (Mk y k l) :=
  dir y.toOrderHom.uliftMap (tt k) (tt l) hkl ≫ reindex (ιM y k l)

open scoped Classical in
lemma gpm_val (k l : Fin (n + 1)) (hkl : k ≤ l) {U : SimplexCategoryᵒᵖ} (c : (Cube (Int (tt.{v} k).as (tt l).as)).obj U)
    (b : Fin (N + 1)) (hb : b ∈ Mk y k l) (t : Fin (U.unop.len + 1)) :
    (stdSimplex.objEquiv (cv ((gpm y k l hkl).app U c) (crd b hb))).toOrderHom t =
      if ∃ s : Int (tt.{v} k).as (tt l).as, y.toOrderHom s.1.down = b ∧ (stdSimplex.objEquiv (cv c s)).toOrderHom t = 1
      then 1 else 0 := by
  change (stdSimplex.objEquiv (cv ((dir y.toOrderHom.uliftMap (tt k) (tt l) hkl).app U c) (ιM y k l (crd b hb)))).toOrderHom t = _
  rw [dir_val]
  congr 1
  exact propext ⟨fun ⟨s, h1, h2⟩ => ⟨s, congrArg ULift.down h1, h2⟩, fun ⟨s, h1, h2⟩ => ⟨s, congrArg ULift.up h1, h2⟩⟩

lemma Mk_ev {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) :
    Mk (ev a b M) 0 (Fin.last _) = M := by
  ext x
  rw [mem_Mk]
  constructor
  · rintro ⟨⟨s, h1, h2, rfl⟩, -, -⟩
    exact ev_inner h s h1 h2
  · intro hx
    obtain ⟨w, hw₁, hw₂, hw⟩ := Fv_mem_inner h hx
    refine ⟨⟨w, hw₁, hw₂, hw⟩, ?_, ?_⟩
    · rw [ev_zero h]; exact (h.btw x hx).1
    · rw [ev_last h]; exact (h.btw x hx).2

end Simplex

/-! ### The coherent simplex of a simplex of `L` -/

namespace ISys

variable {L : (Δ[N] : SSet.{max u v}).Subcomplex} (S : ISys O L)

lemma ite_one_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : Fin 2) else 0) = if Q then 1 else 0 := by
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h2) h1
  · rfl

/-- **The cube data of the simplex `y`.** -/
noncomputable def bdat {n : ℕ} (y : ⦋n⦌ ⟶ ⦋N⦌) (hy : stdSimplex.objEquiv.symm y ∈ L.obj (op ⦋n⦌)) :
    CubeData (ULift.{v} (Fin (n + 1))) O where
  x a := S.X (y.toOrderHom a.as.down) (vy y hy a.as.down)
  f a b h := gpm y a.as.down b.as.down h ≫ S.Φ _ _ (Mk y a.as.down b.as.down) (hMk y hy _ _ h)
  f_id a := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun c => ?_)
    exact S.Φ_self' _ _ _ _
  comp a c b h₁ h₂ := by
    classical
    obtain ⟨⟨k⟩⟩ := a; obtain ⟨⟨p⟩⟩ := c; obtain ⟨⟨l⟩⟩ := b
    have hkp : k < p := h₁
    have hpl : p < l := h₂
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun cc => ?_)
    obtain ⟨c₁, c₂⟩ := cc
    have hg := fun (s : Int (tt.{v} k).as (tt l).as) (t : Fin (U.unop.len + 1)) =>
      glue_val (tt.{v} k).as (tt p).as (tt l).as c₁ c₂ s t
    change (S.Φ _ _ (Mk y k l) (hMk y hy k l (hkp.le.trans hpl.le))).app U ((gpm y k l _).app U
        ((glue (tt.{v} k).as (tt p).as (tt l).as).app U
          ((c₁, c₂) : (Cube (Int (tt.{v} k).as (tt p).as) ⊗ Cube (Int (tt.{v} p).as (tt l).as) : SSet.{v}).obj U))) =
      (eComp SSet.{v} _ _ _).app U ((S.Φ _ _ (Mk y k p) (hMk y hy k p hkp.le)).app U ((gpm y k p _).app U c₁),
        (S.Φ _ _ (Mk y p l) (hMk y hy p l hpl.le)).app U ((gpm y p l _).app U c₂))
    have ymono := y.toOrderHom.monotone
    -- positions below/above `p` from values below/above `y p`
    have lt_of_ylt : ∀ s, y.toOrderHom s < y.toOrderHom p → s < p := fun s hs =>
      lt_of_not_ge fun h => absurd (ymono h) (not_le.2 hs)
    have gt_of_ylt : ∀ s, y.toOrderHom p < y.toOrderHom s → p < s := fun s hs =>
      lt_of_not_ge fun h => absurd (ymono h) (not_le.2 hs)
    -- the glued point read on the left and right parts
    have hleft : ∀ (s : Int (tt.{v} k).as (tt l).as) (hs : s.1.down < p) t,
        (stdSimplex.objEquiv (cv ((glue (tt.{v} k).as (tt p).as (tt l).as).app U
          ((c₁, c₂) : (Cube (Int (tt.{v} k).as (tt p).as) ⊗ Cube (Int (tt.{v} p).as (tt l).as) : SSet.{v}).obj U)) s)).toOrderHom t =
          (stdSimplex.objEquiv (cv c₁ ⟨s.1, s.2.1, hs⟩)).toOrderHom t := fun s hs t => by
      rw [hg, dite_eq_left (show s.1 < (tt.{v} p).as from hs)]
    have hright : ∀ (s : Int (tt.{v} k).as (tt l).as) (hs : p < s.1.down) t,
        (stdSimplex.objEquiv (cv ((glue (tt.{v} k).as (tt p).as (tt l).as).app U
          ((c₁, c₂) : (Cube (Int (tt.{v} k).as (tt p).as) ⊗ Cube (Int (tt.{v} p).as (tt l).as) : SSet.{v}).obj U)) s)).toOrderHom t =
          (stdSimplex.objEquiv (cv c₂ ⟨s.1, hs, s.2.2⟩)).toOrderHom t := fun s hs t => by
      rw [hg, dite_eq_right (show ¬ s.1 < (tt.{v} p).as from not_lt.2 hs.le), dite_eq_left (show (tt.{v} p).as < s.1 from hs)]
    -- coordinates strictly between `y p` and `y l`
    have hR : ∀ b (hb : b ∈ Mk y k l) (hb' : b ∈ Mk y p l),
        cv ((gpm y k l (hkp.le.trans hpl.le)).app U ((glue (tt.{v} k).as (tt p).as (tt l).as).app U
          ((c₁, c₂) : (Cube (Int (tt.{v} k).as (tt p).as) ⊗ Cube (Int (tt.{v} p).as (tt l).as) : SSet.{v}).obj U))) (crd b hb) =
        cv ((gpm y p l hpl.le).app U c₂) (crd b hb') := by
      intro b hb hb'
      refine d1_ext fun t => ?_
      rw [gpm_val, gpm_val]
      refine ite_one_congr ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨s, hs, h⟩ => ?_⟩
      · have hps : p < s.1.down := gt_of_ylt _ (hs ▸ (mem_Mk.1 hb').2.1)
        exact ⟨⟨s.1, hps, s.2.2⟩, hs, (hright s hps t).symm.trans h⟩
      · refine ⟨⟨s.1, lt_trans hkp s.2.1, s.2.2⟩, hs, ?_⟩
        rw [hright _ s.2.1]; exact h
    have hL : ∀ b (hb : b ∈ Mk y k l) (hb' : b ∈ Mk y k p),
        cv ((gpm y k l (hkp.le.trans hpl.le)).app U ((glue (tt.{v} k).as (tt p).as (tt l).as).app U
          ((c₁, c₂) : (Cube (Int (tt.{v} k).as (tt p).as) ⊗ Cube (Int (tt.{v} p).as (tt l).as) : SSet.{v}).obj U))) (crd b hb) =
        cv ((gpm y k p hkp.le).app U c₁) (crd b hb') := by
      intro b hb hb'
      refine d1_ext fun t => ?_
      rw [gpm_val, gpm_val]
      refine ite_one_congr ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨s, hs, h⟩ => ?_⟩
      · have hsp : s.1.down < p := lt_of_ylt _ (hs ▸ (mem_Mk.1 hb').2.2)
        exact ⟨⟨s.1, s.2.1, hsp⟩, hs, (hleft s hsp t).symm.trans h⟩
      · refine ⟨⟨s.1, s.2.1, lt_trans s.2.2 hpl⟩, hs, ?_⟩
        rw [hleft _ s.2.2]; exact h
    by_cases e₁ : y.toOrderHom k = y.toOrderHom p
    · refine S.Φ_collapse_left e₁ ?_ _ _ _ _ _ _ hR
      ext b
      simp only [mem_Mk]
      constructor
      · rintro ⟨⟨s, h1, h2, rfl⟩, h3, h4⟩
        exact ⟨⟨s, gt_of_ylt s (e₁ ▸ h3), h2, rfl⟩, e₁ ▸ h3, h4⟩
      · rintro ⟨⟨s, h1, h2, rfl⟩, h3, h4⟩
        exact ⟨⟨s, lt_trans hkp h1, h2, rfl⟩, e₁ ▸ h3, h4⟩
    by_cases e₂ : y.toOrderHom p = y.toOrderHom l
    · refine S.Φ_collapse_right e₂ ?_ _ _ _ _ _ _ hL
      ext b
      simp only [mem_Mk]
      constructor
      · rintro ⟨⟨s, h1, h2, rfl⟩, h3, h4⟩
        exact ⟨⟨s, h1, lt_of_ylt s (e₂ ▸ h4), rfl⟩, h3, e₂ ▸ h4⟩
      · rintro ⟨⟨s, h1, h2, rfl⟩, h3, h4⟩
        exact ⟨⟨s, h1, lt_trans h2 hpl, rfl⟩, h3, e₂ ▸ h4⟩
    have l₁ : y.toOrderHom k < y.toOrderHom p := lt_of_le_of_ne (ymono hkp.le) e₁
    have l₂ : y.toOrderHom p < y.toOrderHom l := lt_of_le_of_ne (ymono hpl.le) e₂
    have hpM : y.toOrderHom p ∈ Mk y k l := mem_Mk.2 ⟨⟨p, hkp, hpl, rfl⟩, l₁, l₂⟩
    refine S.Φ_comp_strict _ hpM _ _ ?_ ?_ _ _ _ ?_ (fun b hb hb' => hL b hb hb') (fun b hb hb' => hR b hb hb')
    · ext b
      simp only [Finset.mem_filter, mem_Mk]
      constructor
      · rintro ⟨⟨⟨s, h1, h2, rfl⟩, h3, h4⟩, h5⟩
        exact ⟨⟨s, h1, lt_of_ylt s h5, rfl⟩, h3, h5⟩
      · rintro ⟨⟨s, h1, h2, rfl⟩, h3, h4⟩
        exact ⟨⟨⟨s, h1, lt_trans h2 hpl, rfl⟩, h3, lt_trans h4 l₂⟩, h4⟩
    · ext b
      simp only [Finset.mem_filter, mem_Mk]
      constructor
      · rintro ⟨⟨⟨s, h1, h2, rfl⟩, h3, h4⟩, h5⟩
        exact ⟨⟨s, gt_of_ylt s h5, h2, rfl⟩, h5, h4⟩
      · rintro ⟨⟨s, h1, h2, rfl⟩, h3, h4⟩
        exact ⟨⟨⟨s, lt_trans hkp h1, h2, rfl⟩, lt_trans l₁ h3, h4⟩, h3⟩
    · refine d1_ext fun t => ?_
      have hp1 : (stdSimplex.objEquiv (cv ((glue (tt.{v} k).as (tt p).as (tt l).as).app U
          ((c₁, c₂) : (Cube (Int (tt.{v} k).as (tt p).as) ⊗ Cube (Int (tt.{v} p).as (tt l).as) : SSet.{v}).obj U))
          ⟨ULift.up p, hkp, hpl⟩)).toOrderHom t = 1 := by
        rw [hg, dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _)]
      rw [gpm_val, cst_val, ite_eq_left ⟨⟨ULift.up p, hkp, hpl⟩, rfl, hp1⟩]


/-- **Extensionality of coherent simplices through their cube data** (any simplicial category). -/
lemma ext_data' {J : Type v} [LinearOrder J] {F G : EnrichedFunctor SSet.{v} (SimplicialThickening J) O}
    (hobj : ∀ a, F.obj a = G.obj a)
    (hf : ∀ a b (h : a.as ≤ b.as), (toData J O F).f a b h ≫ eqToHom (homEq (hobj a) (hobj b)) = (toData J O G).f a b h) :
    F = G := by
  refine EnrichedFunctor.ext SSet.{v} hobj fun a b => ?_
  by_cases h : a.as ≤ b.as
  · have eF : F.map a b = (cubeIso h).hom ≫ (toData J O F).f a b h :=
      (Iso.hom_inv_id_assoc (cubeIso h) (F.map a b)).symm
    have eG : G.map a b = (cubeIso h).hom ≫ (toData J O G).f a b h :=
      (Iso.hom_inv_id_assoc (cubeIso h) (G.map a b)).symm
    rw [eF, eG, ← hf a b h]
    exact Category.assoc _ _ _
  · exact hom_ext_of_empty (nerve_path_empty h) _ _

/-- **Operators**: the cube data of `θ ≫ y` is the restriction of that of `y`. -/
lemma bdat_pull {n n' : ℕ} (y : ⦋n⦌ ⟶ ⦋N⦌) (hy : stdSimplex.objEquiv.symm y ∈ L.obj (op ⦋n⦌)) (θ : ⦋n'⦌ ⟶ ⦋n⦌)
    (hy' : stdSimplex.objEquiv.symm (θ ≫ y) ∈ L.obj (op ⦋n'⦌)) :
    ofData _ O (S.bdat (θ ≫ y) hy') =
      (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{v} (ofData _ O (S.bdat y hy)) := by
  classical
  refine ext_data' (fun _ => rfl) fun a b h => ?_
  obtain ⟨⟨k⟩⟩ := a; obtain ⟨⟨l⟩⟩ := b
  have hkl : k ≤ l := h
  rw [CoherentHorn.toData_ofData_f, toData_comp, CoherentHorn.toData_ofData_f]
  erw [eqToHom_refl, Category.comp_id]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun c => ?_)
  change (S.Φ _ _ (Mk (θ ≫ y) k l) _).app U ((gpm (θ ≫ y) k l hkl).app U c) =
    (S.Φ _ _ (Mk y (θ.toOrderHom k) (θ.toOrderHom l)) _).app U
      ((gpm y (θ.toOrderHom k) (θ.toOrderHom l) (θ.toOrderHom.monotone hkl)).app U
        ((dir θ.toOrderHom.uliftMap (tt k) (tt l) hkl).app U c))
  have hθm := θ.toOrderHom.monotone
  have hym := y.toOrderHom.monotone
  -- a preimage of an interior value is strictly between the images of the endpoints
  have strict : ∀ s', (θ ≫ y).toOrderHom k < (θ ≫ y).toOrderHom s' → (θ ≫ y).toOrderHom s' < (θ ≫ y).toOrderHom l →
      θ.toOrderHom k < θ.toOrderHom s' ∧ θ.toOrderHom s' < θ.toOrderHom l := fun s' h1 h2 =>
    ⟨lt_of_le_of_ne (hθm (le_of_lt (lt_of_not_ge fun hh => absurd (hym (hθm hh)) (not_le.2 h1)))) fun e => by
        change y.toOrderHom (θ.toOrderHom k) < y.toOrderHom (θ.toOrderHom s') at h1
        rw [e] at h1; exact lt_irrefl _ h1,
      lt_of_le_of_ne (hθm (le_of_lt (lt_of_not_ge fun hh => absurd (hym (hθm hh)) (not_le.2 h2)))) fun e => by
        change y.toOrderHom (θ.toOrderHom s') < y.toOrderHom (θ.toOrderHom l) at h2
        rw [e] at h2; exact lt_irrefl _ h2⟩
  -- the value of the restricted point on a global coordinate
  have key : ∀ b (hb : b ∈ Mk y (θ.toOrderHom k) (θ.toOrderHom l)) t,
      (stdSimplex.objEquiv (cv ((gpm y (θ.toOrderHom k) (θ.toOrderHom l) (θ.toOrderHom.monotone hkl)).app U
        ((dir θ.toOrderHom.uliftMap (tt k) (tt l) hkl).app U c)) (crd b hb))).toOrderHom t =
      if ∃ s' : Int (tt.{v} k).as (tt l).as, (θ ≫ y).toOrderHom s'.1.down = b ∧
        (stdSimplex.objEquiv (cv c s')).toOrderHom t = 1 then 1 else 0 := by
    intro b hb t
    refine (gpm_val y _ _ (θ.toOrderHom.monotone hkl) ((dir θ.toOrderHom.uliftMap (tt k) (tt l) hkl).app U c)
      b hb t).trans ?_
    refine ite_one_congr ⟨fun ⟨s, hs, h1⟩ => ?_, fun ⟨s', hs', h1⟩ => ?_⟩
    · have h1' := (dir_val θ.toOrderHom.uliftMap (tt k) (tt l) hkl c s t).symm.trans h1
      split_ifs at h1' with hh
      · obtain ⟨s', e1, e2⟩ := hh
        refine ⟨s', ?_, e2⟩
        change y.toOrderHom (θ.toOrderHom s'.1.down) = b
        rw [← hs]; exact congrArg (fun z => y.toOrderHom (ULift.down z)) e1
      · exact absurd h1' (by decide)
    · have hst := strict s'.1.down (hs' ▸ (mem_Mk.1 hb).2.1) (hs' ▸ (mem_Mk.1 hb).2.2)
      refine ⟨⟨ULift.up (θ.toOrderHom s'.1.down), hst.1, hst.2⟩, hs', ?_⟩
      exact (dir_val θ.toOrderHom.uliftMap (tt k) (tt l) hkl c _ t).trans (ite_eq_left ⟨s', rfl, h1⟩)
  have hsub : Mk (θ ≫ y) k l ⊆ Mk y (θ.toOrderHom k) (θ.toOrderHom l) := by
    intro b hb
    obtain ⟨⟨s', h1, h2, rfl⟩, h3, h4⟩ := mem_Mk.1 hb
    exact mem_Mk.2 ⟨⟨θ.toOrderHom s', (strict s' h3 h4).1, (strict s' h3 h4).2, rfl⟩, h3, h4⟩
  refine (S.Φ_zeros _ _ _ _ hsub _ _ _ _ (fun b hb hb' => ?_) (fun b hb hb' => ?_)).symm
  · refine d1_ext fun t => ?_
    rw [key, gpm_val]
  · refine d1_ext fun t => ?_
    rw [key, cst_val, ite_eq_right]
    rintro ⟨s', hs', h1⟩
    refine hb' (mem_Mk.2 ⟨⟨s'.1.down, s'.2.1, s'.2.2, hs'⟩, ?_, ?_⟩)
    · exact (mem_Mk.1 hb).2.1
    · exact (mem_Mk.1 hb).2.2

/-- **The map of an interval system** `L → N_hc C`. -/
noncomputable def toMap : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O where
  app U := ↾fun y => ofData _ O (S.bdat (stdSimplex.objEquiv y.1)
    (by rw [Equiv.symm_apply_apply]; exact y.2))
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun y =>
    S.bdat_pull (stdSimplex.objEquiv y.1) _ θ.unop _

lemma toMap_app {n : ℕ} (y : ⦋n⦌ ⟶ ⦋N⦌) (hy : stdSimplex.objEquiv.symm y ∈ L.obj (op ⦋n⦌)) :
    S.toMap.app (op ⦋n⦌) ⟨stdSimplex.objEquiv.symm y, hy⟩ = ofData _ O (S.bdat y hy) := rfl


lemma fin2_ite (x : Fin 2) [Decidable (x = 1)] : (if x = 1 then (1 : Fin 2) else 0) = x := by
  rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with rfl | rfl <;> simp

/-- **The interval maps of the built map are the given ones.** -/
theorem Iv_toMap (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) (h : IAdm L a b M) {U : SimplexCategoryᵒᵖ}
    (c : (Cb.{v} M).obj U) : (Iv L S.toMap a b M h).app U c = (S.Φ a b M h).app U c := by
  classical
  rw [Iv_app, E_app]
  erw [CoherentHorn.toData_ofData_f]
  refine S.Φ_transport (ev_zero h) (ev_last h) (Mk_ev h) _ h _ c (fun x hx hx' => ?_)
  refine d1_ext fun t => ?_
  refine (gpm_val (ev a b M) 0 (Fin.last _) (Fin.zero_le _) _ x hx t).trans ?_
  obtain ⟨w, hw₁, hw₂, hw⟩ := Fv_mem_inner h hx'
  rw [← fin2_ite ((stdSimplex.objEquiv (cv c (crd x hx'))).toOrderHom t)]
  refine ite_one_congr ⟨fun ⟨s, hs, h1⟩ => ?_, fun h1 => ⟨⟨ULift.up w, hw₁, hw₂⟩, hw, ?_⟩⟩
  · have : s.1.down = w := (ev_strictMono a b M).injective (hs.trans hw.symm)
    rw [← h1]
    change _ = (stdSimplex.objEquiv (cv c (crd _ (ev_inner h s.1.down s.2.1 s.2.2)))).toOrderHom t
    congr 3
    exact cv_crd_congr c hs.symm _ _
  · rw [← h1]
    change (stdSimplex.objEquiv (cv c (crd _ (ev_inner h w hw₁ hw₂)))).toOrderHom t = _
    congr 3
    exact cv_crd_congr c hw _ _

end ISys


/-! ### Maps from a face complex are determined by their interval maps -/

section Ext

variable {L : (Δ[N] : SSet.{max u v}).Subcomplex}

lemma eqToHom_app_trans {X Y Z : SSet.{v}} (p : X = Y) (q : Y = Z) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    (eqToHom q).app U ((eqToHom p).app U x) = (eqToHom (p.trans q)).app U x := by
  subst p q; rfl

lemma eqToHom_chase {P Q R S' : SSet.{v}} (e₁ : P = Q) (e₂ : Q = R) (e₃ : S' = R) (e : P = S')
    {U : SimplexCategoryᵒᵖ} (a : P.obj U) (b : S'.obj U) (z : Q.obj U) (z' : R.obj U)
    (h₁ : (eqToHom e₁).app U a = z) (h₃ : (eqToHom e₃).app U b = z') (h₂ : (eqToHom e₂).app U z = z') :
    (eqToHom e).app U a = b := by
  subst e₁ e₂ e
  simp only [eqToHom_refl, NatTrans.id_app] at h₁ h₂ h₃ ⊢
  subst h₁ h₂
  exact h₃.symm

/-- The cube maps of a nondegenerate simplex, read in global coordinates, are interval maps. -/
lemma toData_eq_Iv (v : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O) {n : ℕ} (i : ⦋n⦌ ⟶ ⦋N⦌)
    (his : StrictMono i.toOrderHom) (hi : stdSimplex.objEquiv.symm i ∈ L.obj (op ⦋n⦌)) (k l : Fin (n + 1))
    (h : k ≤ l) {U : SimplexCategoryᵒᵖ} (c : (Cube (Int (tt.{v} k).as (tt l).as)).obj U) :
    (eqToHom (homEq (Ds_obj i hi k (vy i hi k)) (Ds_obj i hi l (vy i hi l)))).app U
      (((toData _ O (Ds L v i hi)).f (tt k) (tt l) h).app U c) =
      (Iv L v _ _ (Mk i k l) (hMk i hi k l h)).app U ((gpm i k l h).app U c) := by
  classical
  refine (Iv_eq_E i his hi k l h (hMk i hi k l h) rfl rfl (fun x hx => (mem_Mk.1 hx).1)
    (fun w h₁ h₂ => (⟨ULift.up w, h₁, h₂⟩ : Int (tt.{v} k).as (tt l).as)) (Ds_obj i hi k (vy i hi k))
    (Ds_obj i hi l (vy i hi l)) ((gpm i k l h).app U c) c ?_ ?_).symm
  · intro w h₁ h₂ hw
    refine d1_ext fun t => ?_
    refine Eq.trans ?_ (gpm_val i k l h c _ hw t).symm
    rw [← ISys.fin2_ite ((stdSimplex.objEquiv (cv c ⟨ULift.up w, h₁, h₂⟩)).toOrderHom t)]
    refine ISys.ite_one_congr ⟨fun h1 => ⟨⟨ULift.up w, h₁, h₂⟩, rfl, h1⟩, fun ⟨s, hs, h1⟩ => ?_⟩
    have : s = ⟨ULift.up w, h₁, h₂⟩ := Subtype.ext (congrArg ULift.up (his.injective hs))
    subst this; exact h1
  · intro w h₁ h₂ hw
    exact absurd (mem_Mk.2 ⟨⟨w, h₁, h₂, rfl⟩, his h₁, his h₂⟩) hw

/-- **Maps from a face complex into `N_hc C` are determined by their objects and interval maps.** -/
theorem maps_ext {v v' : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O}
    (hX : ∀ a ha, ob L v a ha = ob L v' a ha)
    (hΦ : ∀ a b M (h : IAdm L a b M) (U : SimplexCategoryᵒᵖ) (c : (Cb.{v} M).obj U),
      (eqToHom (homEq (hX a h.va) (hX b h.vb))).app U ((Iv L v a b M h).app U c) = (Iv L v' a b M h).app U c) :
    v = v' := by
  -- nondegenerate simplices
  have hnd : ∀ {n : ℕ} (i : ⦋n⦌ ⟶ ⦋N⦌) (his : StrictMono i.toOrderHom)
      (hi : stdSimplex.objEquiv.symm i ∈ L.obj (op ⦋n⦌)), Ds L v i hi = Ds L v' i hi := by
    intro n i his hi
    have hobj : ∀ a, (Ds L v i hi).obj a = (Ds L v' i hi).obj a := fun a =>
      (Ds_obj i hi a.as.down (vy i hi _)).trans ((hX _ _).trans (Ds_obj i hi a.as.down (vy i hi _)).symm)
    refine ISys.ext_data' hobj fun a b h => ?_
    obtain ⟨⟨k⟩⟩ := a; obtain ⟨⟨l⟩⟩ := b
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun c => ?_)
    have A := toData_eq_Iv v i his hi k l h c
    have B := toData_eq_Iv v' i his hi k l h c
    have C := hΦ _ _ _ (hMk i hi k l h) U ((gpm i k l h).app U c)
    exact eqToHom_chase _ _ _ _ _ _ _ _ A B C
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => ?_)
  obtain ⟨y, hy⟩ := y
  obtain ⟨n⟩ := U
  induction n using SimplexCategory.rec with | _ n
  let e : ⦋n⦌ ⟶ ⦋N⦌ := stdSimplex.objEquiv y
  have hfac := image.fac e
  let r := (image e).len
  let i : ⦋r⦌ ⟶ ⦋N⦌ := image.ι e
  have his : StrictMono i.toOrderHom :=
    i.toOrderHom.monotone.strictMono_of_injective (SimplexCategory.mono_iff_injective.1 inferInstance)
  have hy' : stdSimplex.objEquiv.symm (factorThruImage e ≫ i) ∈ L.obj (op ⦋n⦌) := by
    change stdSimplex.objEquiv.symm (factorThruImage e ≫ image.ι e) ∈ _
    rw [hfac]; exact hy
  haveI : IsSplitEpi (factorThruImage e) := isSplitEpi_of_epi _
  have hσ : section_ (factorThruImage e) ≫ factorThruImage e = 𝟙 _ := IsSplitEpi.id _
  have hi : (stdSimplex.objEquiv.symm i : (Δ[N] : SSet.{max u v}) _⦋r⦌) ∈ L.obj (op ⦋r⦌) := by
    have := L.map (U := op ⦋n⦌) (V := op (image e)) (Quiver.Hom.op (section_ (factorThruImage e))) hy
    have e2 : section_ (factorThruImage e) ≫ e = i := by
      refine (congrArg (section_ (factorThruImage e) ≫ ·) hfac.symm).trans ?_
      rw [← Category.assoc, hσ, Category.id_comp]
    have e3 : (Δ[N] : SSet.{max u v}).map (Quiver.Hom.op (section_ (factorThruImage e))) y =
        stdSimplex.objEquiv.symm i := by
      rw [← e2]; rfl
    have this' : (Δ[N] : SSet.{max u v}).map (Quiver.Hom.op (section_ (factorThruImage e))) y ∈ L.obj (op (image e)) :=
      this
    rw [e3] at this'
    exact this'
  have hy0 : (stdSimplex.objEquiv.symm e : (Δ[N] : SSet.{max u v}) _⦋n⦌) ∈ L.obj (op ⦋n⦌) := hy
  change Ds L v e hy0 = Ds L v' e hy0
  rw [Ds_congr (v := v) hfac.symm hy0 hy', Ds_congr (v := v') hfac.symm hy0 hy', Ds_pull i hi _ hy',
    Ds_pull i hi _ hy', hnd i his hi]

end Ext

end SufCone

end StableAdams.SectionedFibrationClassification
