module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.IntervalBoundaryMap
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Horns in the coherent nerve: faces through an unknown interval

Generic tools for fillers with unknown interval maps: re-indexing cubes along equal endpoints, and the
fact that an extension of the glued known data on an interval, restricted along an included face
through the interior of that interval, is the face's cube map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CubeNerve

universe v

open SSet

lemma mem_horn10 {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) :
    s ∈ (Λ[1, 0] : (Δ[1] : SSet.{v}).Subcomplex).obj U ↔ s = cst 0 U := by
  rw [mem_horn_iff_notMem_range (d := U.unop.len)]
  constructor
  · rintro ⟨j, hj, hjr⟩
    have hj1 : j = 1 := by
      apply Fin.ext; have h1 := Fin.val_ne_of_ne hj; have h2 : j.val < 2 := j.isLt
      change j.val ≠ 0 at h1; change j.val = 1; omega
    subst hj1
    apply stdSimplex.objEquiv.injective
    ext t : 3
    change (stdSimplex.objEquiv s).toOrderHom t = 0
    by_contra hc
    exact hjr ⟨t, by
      rcases Fin.exists_fin_two.1 (⟨(stdSimplex.objEquiv s).toOrderHom t, rfl⟩ :
        ∃ i : Fin 2, (stdSimplex.objEquiv s).toOrderHom t = i) with e | e
      · exact absurd e hc
      · exact e⟩
  · rintro rfl
    refine ⟨1, by decide, fun ⟨t, ht⟩ => ?_⟩
    change (0 : Fin 2) = 1 at ht
    exact absurd ht (by decide)

end CubeNerve

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- Cubes of an interval with prescribed endpoints. -/
def castI {n : ℕ} (a b : T.{v} (n + 2)) (a₀ b₀ : Fin (n + 3)) (ha : a.as.down = a₀) (hb : b.as.down = b₀) :
    Cube (Int a.as b.as) ⟶ Cube (Int (ULift.up.{v} a₀) (ULift.up b₀)) where
  app U := ↾fun x => mkC fun w => cv x ⟨w.1,
    by have e : a.as = ULift.up a₀ := ULift.ext ha; rw [e]; exact w.2.1,
    by have e : b.as = ULift.up b₀ := ULift.ext hb; rw [e]; exact w.2.2⟩
  naturality _ _ _ := rfl

lemma rxG_castI_dir {n : ℕ} (j : Fin (n + 3)) (a₀ b₀ : Fin (n + 3)) (a₁ b₁ : Fin (n + 2)) (hab : a₁ ≤ b₁)
    (h0 : j.succAbove a₁ = a₀) (hT : j.succAbove b₁ = b₀) {U : SimplexCategoryᵒᵖ}
    (y : (Cube (Int (ULift.up.{v} a₁) (ULift.up b₁))).obj U) :
    (rxG (SimplexCategory.δ j) (strictMono_δ j) a₀ b₀ a₁ b₁ h0 hT).app U
      ((castI ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
        ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ a₀ b₀ h0 hT).app U
        ((dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab).app U y)) = y := by
  change cv _ = cv y
  funext s
  exact dir_val_of_injective (SimplexCategory.δ j).toOrderHom.uliftMap
    (fun x y e => ULift.ext ((strictMono_δ j).injective (congrArg ULift.down e))) _ _ hab y s _ rfl

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

/-- **An extension of the known data on `[a₀, b₀]`, along an included face through its interior, is
the face's cube map.** -/
lemma special_face (a₀ b₀ : Fin (n + 3))
    (L : Cube (Int (ULift.up.{v} a₀) (ULift.up b₀)) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h hv a₀) (xo h hv b₀))
    (hL : ∀ (U : SimplexCategoryᵒᵖ) (x : (Cube (Int (ULift.up.{v} a₀) (ULift.up b₀))).obj U)
      (hx : x ∈ (subG k a₀ b₀).obj U), L.app U x = (gG h hv a₀ b₀).app U ⟨x, hx⟩)
    (j : Fin (n + 3)) (hj : j ≠ k) (a₁ b₁ : Fin (n + 2)) (hab : a₁ ≤ b₁) (h0 : j.succAbove a₁ = a₀)
    (hT : j.succAbove b₁ = b₀) (hin : a₀ < j ∧ j < b₀) :
    dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab ≫
      castI ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
        ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ a₀ b₀ h0 hT ≫ L =
      cf h hv (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab ≫
        eqToHom (congrArg₂ (fun x y => EnrichedCategory.Hom (V := SSet.{v}) (xo h hv x) (xo h hv y)) h0 hT) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let jw : Int (ULift.up.{v} a₀) (ULift.up b₀) := ⟨ULift.up j, hin.1, hin.2⟩
  have hmem : (castI ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
      ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ a₀ b₀ h0 hT).app U
      ((dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab).app U y) ∈
      (pieceSubG (k := k) (.inr ⟨jw, hj⟩)).obj U :=
    dir_val_notMem (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab y
      ⟨ULift.up j, by change j.succAbove a₁ < j; rw [h0]; exact hin.1,
        by change j < j.succAbove b₁; rw [hT]; exact hin.2⟩
      (fun (t : ULift.{v} (Fin (n + 2))) e => Fin.succAbove_ne j t.down (congrArg ULift.down e))
  refine (hL U _ ((mem_subG_iff _).2 ⟨_, hmem⟩)).trans ?_
  refine (gG_app h hv _ _ hmem).trans ?_
  have e := canG_preimage h hv (SimplexCategory.δ j) (adm_δ j hj) (strictMono_δ j) a₀ b₀ _ _ a₁ b₁
    (pre_spec _ _ (int_ne_left jw)) (pre_spec _ _ (int_ne_right jw)) h0 hT (pre_le _ _ _ _ _ (int_le jw)) hab
  refine (congrArg (fun F : Cube (Int (ULift.up.{v} a₀) (ULift.up b₀)) ⟶
      EnrichedCategory.Hom (V := SSet.{v}) (xo h hv a₀) (xo h hv b₀) => F.app U
    ((castI ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} a₁)⟩
      ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{v} b₁)⟩ a₀ b₀ h0 hT).app U
      ((dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab).app U y))) e).trans ?_
  exact congrArg (fun z : (Cube (Int (ULift.up.{v} a₁) (ULift.up b₁))).obj U =>
    (cf h hv (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab ≫
      eqToHom (congrArg₂ (fun x y => EnrichedCategory.Hom (V := SSet.{v}) (xo h hv x) (xo h hv y)) h0 hT)).app U z)
    (rxG_castI_dir j a₀ b₀ a₁ b₁ hab h0 hT y)

/-- An extension of the known data, on a piece, is the piece's map. -/
lemma L_appG (a₀ b₀ : Fin (n + 3))
    (L : Cube (Int (ULift.up.{v} a₀) (ULift.up b₀)) ⟶ EnrichedCategory.Hom (V := SSet.{v}) (xo h hv a₀) (xo h hv b₀))
    (hL : ∀ (U : SimplexCategoryᵒᵖ) (x : (Cube (Int (ULift.up.{v} a₀) (ULift.up b₀))).obj U)
      (hx : x ∈ (subG k a₀ b₀).obj U), L.app U x = (gG h hv a₀ b₀).app U ⟨x, hx⟩)
    (p : PieceG.{v} k a₀ b₀) {U : SimplexCategoryᵒᵖ} (x : (Cube (Int (ULift.up.{v} a₀) (ULift.up b₀))).obj U)
    (hp : x ∈ (pieceSubG p).obj U) : L.app U x = (pieceMapG h hv p).app U x :=
  (hL U x ((mem_subG_iff x).2 ⟨p, hp⟩)).trans (gG_app h hv p _ hp)

lemma canG_glue_app {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (hm : StrictMono φ.toOrderHom) (a c b : Fin (n + 3))
    (a' c' b' : Fin (q + 1)) (ha : φ.toOrderHom a' = a) (hc : φ.toOrderHom c' = c) (hb : φ.toOrderHom b' = b)
    (h₁ : a' ≤ c') (h₂ : c' ≤ b') {U : SimplexCategoryᵒᵖ}
    (y : (Cube (Int (ULift.up.{v} a) (ULift.up c))).obj U) (z : (Cube (Int (ULift.up.{v} c) (ULift.up b))).obj U) :
    (canG h hv φ hφ hm a b a' b' ha hb (h₁.trans h₂)).app U ((glue (ULift.up.{v} a) (ULift.up c) (ULift.up b)).app U
      ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)) =
      (eComp SSet.{v} (xo h hv a) (xo h hv c) (xo h hv b)).app U
        ((canG h hv φ hφ hm a c a' c' ha hc h₁).app U y, (canG h hv φ hφ hm c b c' b' hc hb h₂).app U z) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (canG_comp h hv φ hφ hm a c b a' c' b' ha hc hb h₁ h₂) U)
    ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up b)) : SSet.{v}).obj U)
  simp only [NatTrans.comp_app] at e
  exact e

end Horn

end CoherentHorn

end StableAdams.SectionedFibrationClassification
