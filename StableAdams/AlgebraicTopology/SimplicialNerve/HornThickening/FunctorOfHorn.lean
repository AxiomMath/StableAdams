module

public import StableAdams.AlgebraicTopology.SimplicialNerve.HornThickening.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.ConstantEnrichment
import Mathlib.Algebra.Order.Algebra
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceRestriction
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerCubicalDescription

@[expose] public section

/-!
# Enriched functors `B_k ⥤ C` from inner horns of `N_hc C`

For an inner horn `h : Λ^k[m] ⟶ N_hc C` (`m = n + 2`, `0 < k < m`, `C` any `SSet`-enriched
category), `Gh h : B_k ⥤ C` has objects the horn vertices `x_a`, on proper intervals the proper
interval maps `f_{ab}` of `StableAdams.SectionedFibrationClassification.CoherentHorn` and on `(0, m)` the prescribed map
`H_k → C(x_0, x_m)` (`CoherentHorn.gH`). It restricts on every included face to the face of `h`
(`hornFun_comp_Gh`), hence `iH ≫ N_hc(Gh h) = h` (`iH_comp_Gh`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening

namespace StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

universe u

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.CoherentHorn

variable {n : ℕ} {k : Fin (n + 3)} (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
  {O : Type u} [EnrichedCategory SSet.{u} O]

/-- The cube point of a simplex of `B_k(a, b)` over `(0, m)`, in `H_k`. -/
noncomputable def hornLift (a b : T.{u} (n + 2)) (hnp : NP a b) :
    ((SB hk0 hkm a b : (EnrichedCategory.Hom (V := SSet.{u}) a b).Subcomplex) : SSet.{u}) ⟶
      ((hornK (kc hk0 hkm) : (Qc.{u} n).Subcomplex) : SSet.{u}) :=
  Subcomplex.lift ((SB hk0 hkm a b).ι ≫ toCube a.as b.as ≫ castQ (n := n) a b hnp.1 hnp.2)
    (by rintro U _ ⟨x, rfl⟩; exact x.2 hnp)

variable (h : (horn.{u} (n + 2) k : SSet.{u}) ⟶ hcNerve.{u, u} O)

open scoped Classical in
/-- The hom maps of `Gh h`. -/
noncomputable def Gmap (a b : T.{u} (n + 2)) :
    ((SB hk0 hkm a b : (EnrichedCategory.Hom (V := SSet.{u}) a b).Subcomplex) : SSet.{u}) ⟶
      EnrichedCategory.Hom (V := SSet.{u}) (xo h (adm_const hk0 hkm) a.as.down) (xo h (adm_const hk0 hkm) b.as.down) :=
  if hab : a.as ≤ b.as then
    if hp : Proper a.as.down b.as.down then
      (SB hk0 hkm a b).ι ≫ toCube a.as b.as ≫ fP h hk0 hkm a.as.down b.as.down hab hp
    else hornLift hk0 hkm a b ((np_iff_not_proper a b).2 hp) ≫ gH h hk0 hkm ≫
      eqToHom (by rw [(not_proper hp).1, (not_proper hp).2])
  else (SB hk0 hkm a b).ι ≫ fromEmpty hab _

lemma Gmap_proper (a b : T.{u} (n + 2)) (hab : a.as ≤ b.as) (hp : Proper a.as.down b.as.down)
    {U : SimplexCategoryᵒᵖ} (z : ((SB hk0 hkm a b : (EnrichedCategory.Hom (V := SSet.{u}) a b).Subcomplex) : SSet.{u}).obj U) :
    (Gmap hk0 hkm h a b).app U z = (fP h hk0 hkm a.as.down b.as.down hab hp).app U ((toCube a.as b.as).app U z.1) := by
  unfold Gmap
  rw [dite_eq_left hab, dite_eq_left hp]
  rfl

lemma Gmap_proper' (x y : Bk hk0 hkm) (hab : x.as.as ≤ y.as.as) (hp : Proper x.as.as.down y.as.as.down)
    {U : SimplexCategoryᵒᵖ} (z : (EnrichedCategory.Hom (V := SSet.{u}) x y).obj U) :
    (Gmap hk0 hkm h x.as y.as).app U z =
      (fP h hk0 hkm x.as.as.down y.as.as.down hab hp).app U ((toCube x.as.as y.as.as).app U z.1) :=
  Gmap_proper hk0 hkm h x.as y.as hab hp z

lemma Gmap_np (U : SimplexCategoryᵒᵖ)
    (z : (EnrichedCategory.Hom (V := SSet.{u}) (⟨⟨ULift.up 0⟩⟩ : Bk hk0 hkm) ⟨⟨ULift.up (Fin.last (n + 2))⟩⟩).obj U) :
    (Gmap hk0 hkm h ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩).app U z =
      (gH h hk0 hkm).app U ((hornLift hk0 hkm ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ ⟨rfl, rfl⟩).app U z) := by
  unfold Gmap
  rw [dite_eq_left (show (⟨ULift.up 0⟩ : T.{u} (n + 2)).as ≤ (⟨ULift.up (Fin.last (n + 2))⟩ : T.{u} (n + 2)).as from
    Fin.zero_le _), dite_eq_right (show ¬ Proper (⟨ULift.up 0⟩ : T.{u} (n + 2)).as.down
      (⟨ULift.up (Fin.last (n + 2))⟩ : T.{u} (n + 2)).as.down from not_proper_zero_top (n := n))]
  simp only [eqToHom_refl, Category.comp_id]
  rfl

/-- `id ∘ g = g`, elementwise in any degree. -/
lemma eId_comp_app {A : Type*} [EnrichedCategory SSet.{u} A] {a b : A} {U : SimplexCategoryᵒᵖ}
    (g : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj U) :
    (eComp SSet.{u} a a b).app U ((eId SSet.{u} a).app U PUnit.unit, g) = g :=
  congrArg (fun F => F.app U g) (e_id_comp SSet.{u} a b)

/-- `f ∘ id = f`, elementwise in any degree. -/
lemma comp_eId_app {A : Type*} [EnrichedCategory SSet.{u} A] {a b : A} {U : SimplexCategoryᵒᵖ}
    (f : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj U) :
    (eComp SSet.{u} a b b).app U (f, (eId SSet.{u} b).app U PUnit.unit) = f :=
  congrArg (fun F => F.app U f) (e_comp_id SSet.{u} a b)

lemma path_le_of {a b : T.{u} (n + 2)} {U : SimplexCategoryᵒᵖ}
    (z : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj U) : a.as ≤ b.as :=
  (show SimplicialThickening.Path a.as b.as from (z : ComposableArrows (SimplicialThickening.Path a.as b.as) U.unop.len).obj 0).le

lemma proper_self (a : Fin (n + 3)) : Proper a a := fun hh => by
  have := congrArg Fin.val (hh.1.symm.trans hh.2); simp at this

/-- **The enriched functor `B_k ⥤ C` of an inner horn.** -/
noncomputable def Gh : EnrichedFunctor SSet.{u} (Bk hk0 hkm) O where
  obj x := xo h (adm_const hk0 hkm) x.as.as.down
  map x y := Gmap hk0 hkm h x.as y.as
  map_id x := by
    ext U z
    refine (Gmap_proper hk0 hkm h x.as x.as le_rfl (proper_self _) _).trans ?_
    rw [fP_id]
    rfl
  map_comp x y z := by
    ext U fg
    obtain ⟨f, g⟩ := fg
    change (Gmap hk0 hkm h x.as z.as).app U ((Sub.compS _ x y z).app U (f, g)) =
      (eComp SSet.{u} _ _ _).app U ((Gmap hk0 hkm h x.as y.as).app U f, (Gmap hk0 hkm h y.as z.as).app U g)
    have hab := path_le_of f.1
    have hbc := path_le_of g.1
    by_cases hp : Proper x.as.as.down z.as.as.down
    · rw [Gmap_proper' hk0 hkm h x z (hab.trans hbc) hp, Gmap_proper' hk0 hkm h x y hab (proper_left hbc hp),
        Gmap_proper' hk0 hkm h y z hbc (proper_right hab hp)]
      change (fP h hk0 hkm _ _ _ hp).app U ((toCube x.as.as z.as.as).app U
        ((eComp SSet.{u} x.as y.as z.as).app U (f.1, g.1))) = _
      rw [toCube_eComp_app]
      exact congrArg (fun F => F.app U ((toCube x.as.as y.as.as).app U f.1, (toCube y.as.as z.as.as).app U g.1))
        (fP_comp h hk0 hkm _ _ _ hab hbc hp)
    · obtain ⟨⟨⟨a⟩⟩⟩ := x
      obtain ⟨⟨⟨b⟩⟩⟩ := y
      obtain ⟨⟨⟨c⟩⟩⟩ := z
      obtain ⟨ha, hc⟩ := not_proper hp
      change a = 0 at ha
      change c = Fin.last (n + 2) at hc
      subst ha hc
      rcases (Fin.zero_le b).lt_or_eq with hb0 | hb0
      · rcases (Fin.le_last b).lt_or_eq with hbT | hbT
        · -- the positive face `t_b = 1`
          have hmem : ((hornLift hk0 hkm ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ ⟨rfl, rfl⟩).app U
              ((Sub.compS _ _ _ _).app U (f, g))).1 ∈ (pieceSub hk0 hkm (.inl ⟨ULift.up b, hb0, hbT⟩)).obj U := by
            change cv ((castQ (n := n) _ _ rfl rfl).app U ((toCube _ _).app U
              ((eComp SSet.{u} _ _ _).app U (f.1, g.1)))) _ = cst 1 U
            rw [cv_castQ, toCube_eComp_app]
            exact cv_glue_eq _ _ _ _ _ _ rfl
          rw [Gmap_np, gH_app h hk0 hkm _ _ hmem, Gmap_proper' hk0 hkm h _ _ hab (proper_zero.{u} (n := n) ⟨ULift.up b, hb0, hbT⟩),
            Gmap_proper' hk0 hkm h _ _ hbc (proper_top.{u} (n := n) ⟨ULift.up b, hb0, hbT⟩)]
          change (Mp h hk0 hkm 0 b (Fin.last (n + 2)) hb0 hbT _ _).app U _ = _
          rw [Mp_app]
          have e1 : (rdL _ _ _ (show ULift.up.{u} b < ULift.up (Fin.last (n + 2)) from hbT)).app U
              ((hornLift hk0 hkm ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ ⟨rfl, rfl⟩).app U
                ((Sub.compS _ _ _ _).app U (f, g))).1 = (toCube _ _).app U f.1 := by
            change (rdL _ _ _ _).app U ((castQ (n := n) _ _ rfl rfl).app U ((toCube _ _).app U
              ((eComp SSet.{u} _ _ _).app U (f.1, g.1)))) = _
            rw [toCube_eComp_app]
            exact rdL_glue _ _ _ hbT _ _
          have e2 : (rdR _ _ _ (show ULift.up.{u} (0 : Fin (n + 3)) < ULift.up b from hb0)).app U
              ((hornLift hk0 hkm ⟨ULift.up 0⟩ ⟨ULift.up (Fin.last (n + 2))⟩ ⟨rfl, rfl⟩).app U
                ((Sub.compS _ _ _ _).app U (f, g))).1 = (toCube _ _).app U g.1 := by
            change (rdR _ _ _ _).app U ((castQ (n := n) _ _ rfl rfl).app U ((toCube _ _).app U
              ((eComp SSet.{u} _ _ _).app U (f.1, g.1)))) = _
            rw [toCube_eComp_app]
            exact rdR_glue _ _ _ hb0 _ _
          rw [e1, e2]
        · subst hbT
          have hg : g = (eId SSet.{u} (⟨⟨ULift.up (Fin.last (n + 2))⟩⟩ : Bk hk0 hkm)).app U PUnit.unit :=
            Subtype.ext ((nerve_path_self_subsingleton _ U).elim _ _)
          subst hg
          have hcomp : (Sub.compS _ _ _ _).app U
              (f, (eId SSet.{u} (⟨⟨ULift.up (Fin.last (n + 2))⟩⟩ : Bk hk0 hkm)).app U PUnit.unit) = f :=
            Subtype.ext (comp_eId_app (A := T.{u} (n + 2)) f.1)
          rw [hcomp, Gmap_proper' hk0 hkm h _ _ le_rfl (proper_self _), fP_id]
          exact (comp_eId_app _).symm
      · subst hb0
        have hf : f = (eId SSet.{u} (⟨⟨ULift.up 0⟩⟩ : Bk hk0 hkm)).app U PUnit.unit :=
          Subtype.ext ((nerve_path_self_subsingleton _ U).elim _ _)
        subst hf
        have hcomp : (Sub.compS _ _ _ _).app U
            ((eId SSet.{u} (⟨⟨ULift.up 0⟩⟩ : Bk hk0 hkm)).app U PUnit.unit, g) = g :=
          Subtype.ext (eId_comp_app (A := T.{u} (n + 2)) g.1)
        rw [hcomp, Gmap_proper' hk0 hkm h _ _ le_rfl (proper_self _), fP_id]
        exact (eId_comp_app _).symm

end StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

namespace StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

universe u

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.CoherentHorn

variable {n : ℕ} {k : Fin (n + 3)} (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
  {O : Type u} [EnrichedCategory SSet.{u} O] (h : (horn.{u} (n + 2) k : SSet.{u}) ⟶ hcNerve.{u, u} O)

lemma hornFun_dir (j : Fin (n + 3)) (hj : j ≠ k) (a₁ b₁ : Fin (n + 2)) (hab : (ULift.up.{u} a₁) ≤ ULift.up b₁) :
    (cubeIso hab).inv ≫ (hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).map ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ ≫
      (SB hk0 hkm _ _).ι ≫ toCube _ _ =
    dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{u} a₁⟩ ⟨ULift.up b₁⟩ hab := rfl

/-- **The faces of `Gh h` are the faces of the horn**, on cube maps. -/
lemma Gh_face_cube (j : Fin (n + 3)) (hj : j ≠ k) (a₁ b₁ : Fin (n + 2)) (hab : (ULift.up.{u} a₁) ≤ ULift.up b₁) :
    (cubeIso hab).inv ≫ (hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).map ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ ≫
      Gmap hk0 hkm h ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} a₁)⟩
        ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} b₁)⟩ =
      cf h (adm_const hk0 hkm) (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab := by
  classical
  have hab' : ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} a₁)) ≤
      ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} b₁)) := mono_le _ hab
  by_cases hp : Proper (j.succAbove a₁) (j.succAbove b₁)
  · have hp' : Proper ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} a₁)).down
        ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} b₁)).down := hp
    unfold Gmap
    rw [dite_eq_left hab', dite_eq_left hp']
    have hmab := (Fin.strictMono_succAbove j).monotone hab
    exact face_dir h (adm_const hk0 hkm) j (j₀ (j.succAbove a₁)) hj (j₀_ne_k hk0 hkm _) a₁ b₁ hab
      (j₀_not_inside _ _) _ _ (pre_spec _ _ (ne_j₀_left _)) (pre_spec _ _ (ne_j₀_right hmab hp))
      (pre_le _ _ _ _ _ hmab)
  · obtain ⟨h0, hT⟩ := not_proper hp
    have hp' : ¬ Proper ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} a₁)).down
        ((SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} b₁)).down := hp
    have hj0 : 0 < j := by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exfalso; rw [Fin.succAbove_zero] at h0; exact Fin.succ_ne_zero _ h0
      · exact Fin.succ_pos _
    have hjT : j < Fin.last (n + 2) := by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · exact Fin.castSucc_lt_last _
      · exfalso; rw [Fin.succAbove_last] at hT; exact Fin.castSucc_ne_last _ hT
    let jc : Co.{u} n := ⟨ULift.up j, hj0, hjT⟩
    have hjc : jc ≠ kc hk0 hkm := fun e => hj (congrArg (fun w : Co.{u} n => w.1.down) e)
    unfold Gmap
    rw [dite_eq_left hab', dite_eq_right hp']
    have claim : (cubeIso hab).inv ≫ (hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).map ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ ≫
        hornLift hk0 hkm _ _ ((np_iff_not_proper _ _).2 hp') ≫ gH h hk0 hkm =
        cf h (adm_const hk0 hkm) (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab ≫
          eqToHom (congrArg₂ (fun x y => EnrichedCategory.Hom (V := SSet.{u}) (xo h (adm_const hk0 hkm) x)
            (xo h (adm_const hk0 hkm) y)) h0 hT) := by
      refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun y => ?_)
      have hmem : (castQ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} a₁)⟩
          ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} b₁)⟩ h0 hT).app U
          ((dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{u} a₁⟩ ⟨ULift.up b₁⟩ hab).app U y) ∈
          (pieceSub hk0 hkm (.inr ⟨jc, hjc⟩)).obj U :=
        dir_val_notMem (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{u} a₁⟩ ⟨ULift.up b₁⟩ hab y
          ⟨ULift.up j, by change j.succAbove a₁ < j; rw [h0]; exact hj0,
            by change j < j.succAbove b₁; rw [hT]; exact hjT⟩
          (fun (t : ULift.{u} (Fin (n + 2))) e => Fin.succAbove_ne j t.down (congrArg ULift.down e))
      refine (gH_app h hk0 hkm _ _ hmem).trans ?_
      have e := canG_preimage h (adm_const hk0 hkm) (SimplexCategory.δ j) (adm_δ j (down_ne_k hk0 hkm hjc))
        (strictMono_δ j) 0 (Fin.last (n + 2)) _ _ a₁ b₁ (pre_spec _ _ (zero_ne_co jc)) (pre_spec _ _ (top_ne_co jc))
        h0 hT (pre_le _ _ _ _ _ (Fin.zero_le _)) hab
      refine (congrArg (fun F : Qc.{u} n ⟶ EnrichedCategory.Hom (V := SSet.{u}) (xo h (adm_const hk0 hkm) 0)
          (xo h (adm_const hk0 hkm) (Fin.last (n + 2))) => F.app U
        ((castQ ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} a₁)⟩
          ⟨(SimplexCategory.δ j).toOrderHom.uliftMap (ULift.up.{u} b₁)⟩
          h0 hT).app U ((dir (SimplexCategory.δ j).toOrderHom.uliftMap ⟨ULift.up.{u} a₁⟩ ⟨ULift.up b₁⟩ hab).app U y)))
        e).trans ?_
      exact congrArg (fun z : (Cube (Int (ULift.up.{u} a₁) (ULift.up b₁))).obj U =>
        (cf h (adm_const hk0 hkm) (SimplexCategory.δ j) (adm_δ j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab ≫
          eqToHom (congrArg₂ (fun x y => EnrichedCategory.Hom (V := SSet.{u}) (xo h (adm_const hk0 hkm) x)
            (xo h (adm_const hk0 hkm) y)) h0 hT)).app U z) (rxG_castQ_dir j a₁ b₁ hab h0 hT y)
    have e2 := congrArg (fun F => F ≫ eqToHom (show EnrichedCategory.Hom (V := SSet.{u})
      (xo h (adm_const hk0 hkm) 0) (xo h (adm_const hk0 hkm) (Fin.last (n + 2))) =
        EnrichedCategory.Hom (V := SSet.{u}) (xo h (adm_const hk0 hkm) (j.succAbove a₁))
          (xo h (adm_const hk0 hkm) (j.succAbove b₁)) by rw [h0, hT])) claim
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at e2
    exact e2

/-- **`Gh h` restricts on each included face `δ_j` (`j ≠ k`) to the face of the horn.** -/
theorem hornFun_comp_Gh (j : Fin (n + 3)) (hj : j ≠ k) :
    (hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).comp SSet.{u} (Gh hk0 hkm h) =
      Fφ h (SimplexCategory.δ j) (adm_δ j hj) := by
  refine eq_of_tmap (fun t => xo h (adm_const hk0 hkm) ((SimplexCategory.δ j).toOrderHom t.as.down)) (fun t => rfl)
    (Fφ_obj h (adm_const hk0 hkm) _ _) fun a' b' => ?_
  by_cases hab : a'.as ≤ b'.as
  · rw [← cancel_epi (cubeIso hab).inv]
    obtain ⟨⟨a₁⟩⟩ := a'
    obtain ⟨⟨b₁⟩⟩ := b'
    have := Gh_face_cube hk0 hkm h j hj a₁ b₁ hab
    unfold tmap
    simp only [eqToHom_refl, Category.comp_id]
    exact this
  · exact hom_ext_of_empty (nerve_path_empty hab) _ _

/-- **`Gh h` realizes the horn**: `iH ≫ N_hc(Gh h) = h`. -/
theorem iH_comp_Gh : iH hk0 hkm ≫ DiscreteHc.hcMap (Gh hk0 hkm h) = h := by
  apply horn.hom_ext
  intro j hj
  have e1 : (iH hk0 hkm ≫ DiscreteHc.hcMap (Gh hk0 hkm h)).app _ (horn.face k j hj) =
      (hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).comp SSet.{u} (Gh hk0 hkm h) := rfl
  rw [e1, hornFun_comp_Gh]
  unfold Fφ
  rw [← horn_ι_eq_hσ j hj, SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι]
  exact hj

end StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification
