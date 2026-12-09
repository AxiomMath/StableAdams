module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.FlankedWordNormalForm
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.DegeneracyInvariance
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Maps
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bead reduction of flanked word necklaces

Let `v` be a word with flanked flags and `h : T_v ⟶ X` any map out of its list necklace. The normal
form of the pushed bead word is `u = ⨆ₖ EZ(h(bead_k), F_k)` (`nfF_rz_any`). Then:

* **`reduce`**: there is an endpoint-preserving necklace map `red : T_v ⟶ T_u` with
  `red ≫ glue u = h` and whose pushed bead word has normal form the bead word of `T_u` (bead `k`
  goes to the corresponding bead of `T_u` by its Eilenberg–Zilber degeneracy, or to a vertex);
* **`red_unique`**: for a *normal* word `w` in `X`, any two endpoint-preserving maps
  `r₁, r₂ : T_v ⟶ T_w` over `X` whose pushed bead words have normal form the bead word of `T_w`
  are equal (bead by bead: `head_cases`, Eilenberg–Zilber uniqueness in `X`, and the factorization
  of the remaining beads through the tail).
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

variable {q : ℕ}

lemma push_flanked {m n : ℕ} (F : Fl (m + 1) q) (p : ⦋m + 1⦌ ⟶ ⦋n + 1⦌) [Epi p]
    (hF : F.bot = {0, Fin.last (m + 1)} ∧ F.top = Finset.univ) :
    (F.push p (epi_zero p) (epi_last p)).bot = {0, Fin.last (n + 1)} ∧
      (F.push p (epi_zero p) (epi_last p)).top = Finset.univ := by
  classical
  constructor
  · change (F.push p (epi_zero p) (epi_last p)).S 0 = _
    rw [Fl.push_S]
    change Finset.image _ F.bot = _
    rw [hF.1, Finset.image_insert, Finset.image_singleton, epi_zero p, epi_last p]
  · change (F.push p (epi_zero p) (epi_last p)).S (Fin.last q) = _
    rw [Fl.push_S]
    change Finset.image _ F.top = _
    rw [hF.2, Finset.image_univ_of_surjective (surj_of_epi p)]

lemma flatMap_nw_cons {Y X : SSet.{u}} (b : NB Y q) (v : List (NB Y q))
    (f : neck.{u} (shL (wd (b :: v))) ⟶ X) :
    ((nw.{u} (b :: v)).map (NB.push f)).flatMap nB =
      normB (b.m + 1) (f.app _ (headB b.m (wd v))) b.F ++
        ((nw.{u} v).map (NB.push (tailIn b.m (wd v) ≫ f))).flatMap nB := by
  rw [show nw.{u} (b :: v) = ⟨b.m, headB b.m (wd v), b.F⟩ ::
      (nw.{u} v).map (NB.push (tailIn b.m (wd v))) from rfl, List.map_cons, List.flatMap_cons,
    map_push_comp]
  rfl

/-- **Bead reduction.** -/
theorem reduce {Y X : SSet.{u}} : ∀ (v : List (NB Y q)) (_ : Flanked v)
    (h : neck.{u} (shL (wd v)) ⟶ X) (w : List (NB X q))
    (_ : ((nw.{u} v).map (NB.push h)).flatMap nB = w)
    (hc : ChS (h.app _ (nα _)) (h.app _ (nω _)) (wS w)),
    ∃ red : neck.{u} (shL (wd v)) ⟶ neck.{u} (shL (wd w)),
      red.app _ (nα _) = nα _ ∧ red.app _ (nω _) = nω _ ∧
      red ≫ glue (wS w) _ _ hc = h ∧ ((nw.{u} v).map (NB.push red)).flatMap nB = nw.{u} w := by
  intro v
  induction v with
  | nil =>
    intro _ h w hw hc
    have hw' : w = [] := hw.symm
    subst hw'
    exact ⟨𝟙 _, rfl, rfl, (Category.id_comp _).trans (neck_ext [] _ _ (glue_α _ _ _ _)), rfl⟩
  | cons b v ih =>
    intro hv h w hw hc
    have hb := hv b List.mem_cons_self
    have hv' : Flanked v := fun c hc => hv c (List.mem_cons_of_mem _ hc)
    rw [flatMap_nw_cons, normB_flanked _ _ hb.1 hb.2] at hw
    set σ := h.app _ (headB b.m (wd v)) with hσdef
    have hα : v0 σ = h.app _ (nα _) := by rw [hσdef, v0_app, v0_headB]; rfl
    have hβ : v1 σ = (tailIn b.m (wd v) ≫ h).app _ (nα _) := by
      rw [hσdef, v1_app, v1_headB]; rfl
    have hω : (tailIn b.m (wd v) ≫ h).app _ (nω _) = h.app _ (nω _) := by
      change h.app _ ((tailIn b.m (wd v)).app _ _) = _; rw [tailIn_ω]; rfl
    obtain ⟨d, p, hp, τ, hτ⟩ := X.exists_nonDegenerate σ
    rw [ezB_eq σ b.F p τ hτ] at hw
    cases d with
    | zero =>
      have hσ : σ = cstU _ (h.app _ (nα _)) := by
        rw [← hα, hτ, map_zero_eq_cstU, v0_cstU]
      have hβ' : (tailIn b.m (wd v) ≫ h).app _ (nα _) = h.app _ (nα _) := by
        rw [← hβ, hσ, v1_cstU]
      have hc' : ChS ((tailIn b.m (wd v) ≫ h).app _ (nα _)) ((tailIn b.m (wd v) ≫ h).app _ (nω _))
          (wS w) := chS_congr hβ'.symm hω.symm hc
      obtain ⟨red', r1, r2, r3, r4⟩ := ih hv' (tailIn b.m (wd v) ≫ h) w hw hc'
      refine ⟨consMap (cstU ⦋b.m + 1⦌ (nα _)) red' (by rw [v1_cstU, r1]), ?_, ?_, ?_, ?_⟩
      · exact (consMap_α _ _ _).trans (v0_cstU _)
      · exact (consMap_ω _ _ _).trans r2
      · refine neck_ext_cons _ _ ?_ ?_
        · change (glue (wS w) _ _ hc).app _ ((consMap _ red' _).app _ (headB b.m (wd v))) = σ
          rw [consMap_headB, app_cstU, glue_α, hσ]
        · rw [← Category.assoc, tailIn_consMap, glue_congr (wS w) hβ'.symm hω.symm hc hc']
          exact r3
      · rw [flatMap_nw_cons, tailIn_consMap, r4, consMap_headB,
          normB_flanked _ _ hb.1 hb.2,
          ezB_eq (cstU ⦋b.m + 1⦌ (nα (shL (wd w)))) b.F (SimplexCategory.const _ ⦋0⦌ 0)
            ⟨nα _, vtx_nonDeg _⟩ rfl]
        rfl
    | succ d =>
      have hw' : w = ⟨d, τ.1, b.F.push p (epi_zero p) (epi_last p)⟩ ::
          ((nw.{u} v).map (NB.push (tailIn b.m (wd v) ≫ h))).flatMap nB := hw.symm
      subst hw'
      set R := ((nw.{u} v).map (NB.push (tailIn b.m (wd v) ≫ h))).flatMap nB with hR
      have hβ' : (tailIn b.m (wd v) ≫ h).app _ (nα _) = v1 τ.1 := by
        rw [← hβ, hτ, v1_map_epi]
      have hc' : ChS ((tailIn b.m (wd v) ≫ h).app _ (nα _)) ((tailIn b.m (wd v) ≫ h).app _ (nω _))
          (wS R) := chS_congr hβ'.symm hω.symm hc.2
      obtain ⟨red', r1, r2, r3, r4⟩ := ih hv' (tailIn b.m (wd v) ≫ h) R rfl hc'
      let σ₀ := (neck.{u} (shL (d :: wd R))).map p.op (headB d (wd R))
      have hσ₀ : v1 σ₀ = (red' ≫ tailIn d (wd R)).app _ (nα _) := by
        change _ = (tailIn d (wd R)).app _ (red'.app _ _)
        rw [r1, v1_map_epi, v1_headB]
      refine ⟨consMap σ₀ (red' ≫ tailIn d (wd R)) hσ₀, ?_, ?_, ?_, ?_⟩
      · exact (consMap_α _ _ _).trans ((v0_map_epi p _).trans (v0_headB _ _))
      · refine (consMap_ω _ _ _).trans ?_
        change (tailIn d (wd R)).app _ (red'.app _ _) = _
        rw [r2, tailIn_ω]; rfl
      · refine neck_ext_cons _ _ ?_ ?_
        · change (glue (wS (_ :: R)) _ _ hc).app _ ((consMap σ₀ _ _).app _ (headB b.m (wd v))) = σ
          rw [consMap_headB]
          change (glue (wS (_ :: R)) _ _ hc).app _ ((neck.{u} (shL (d :: wd R))).map p.op _) = σ
          refine (NatTrans.naturality_apply (glue (wS (_ :: R)) _ _ hc) p.op (headB d (wd R))).trans ?_
          exact (congrArg (X.map p.op) (glue_headB τ.1 (wS R) _ _ hc)).trans hτ.symm
        · rw [← Category.assoc, tailIn_consMap, Category.assoc]
          refine (congrArg (red' ≫ ·) (glue_tailIn τ.1 (wS R) _ _ hc)).trans ?_
          rw [glue_congr (wS R) hβ'.symm hω.symm hc.2 hc']
          exact r3
      · have htail : ((nw.{u} v).map (NB.push (red' ≫ tailIn d (wd R)))).flatMap nB =
            (nw.{u} R).map (NB.push (tailIn d (wd R))) := by
          rw [show (nw.{u} v).map (NB.push (red' ≫ tailIn d (wd R))) =
              ((nw.{u} v).map (NB.push red')).map (NB.push (tailIn d (wd R))) from
              (map_push_comp _ _ _).symm,
            flatMap_push_mono _ _ (flanked_push _ (flanked_nw hv')), r4]
        have hhead : normB (b.m + 1) σ₀ b.F =
            [⟨d, headB d (wd R), b.F.push p (epi_zero p) (epi_last p)⟩] := by
          rw [normB_ep p (epi_zero p) (epi_last p)]
          exact normB_normal ⟨d, headB d (wd R), _⟩ ⟨headB_nonDeg d (wd R), push_flanked b.F p hb⟩
        refine (flatMap_nw_cons b v _).trans ?_
        rw [tailIn_consMap, consMap_headB]
        rw [hhead]
        exact congrArg (List.cons ⟨d, headB d (wd R), b.F.push p (epi_zero p) (epi_last p)⟩) htail

/-- In `Δ[M + 1] ∨ T`, a map whose start vertex is the start of the tail lies in the tail. -/
lemma tail_ge {l : List ℕ} {M : ℕ} {L : List ℕ} (φ : neck.{u} (shL l) ⟶ neck.{u} (shL (M :: L)))
    (hφ : φ.app _ (nα _) = (tailIn M L).app _ (nα _)) :
    ∀ z : (neck.{u} (shL l)) _⦋0⦌, M + 1 ≤ ((φ.app _ z).g.toOrderHom 0).val := by
  intro z
  have e : (φ.app _ z).g.toOrderHom 0 = vf φ (z.g.toOrderHom 0) := by
    rw [neck_vtx_eq z]; rfl
  rw [e]
  have hm := vf_mono φ (Fin.zero_le (z.g.toOrderHom 0))
  have h0 : (vf φ 0).val = 0 + (M + 1) := by
    unfold vf
    rw [hφ]; rfl
  rw [Fin.le_def] at hm
  omega

/-- **Uniqueness of bead reductions onto a normal word.** -/
theorem red_unique {Y X : SSet.{u}} : ∀ (v : List (NB Y q)) (_ : Flanked v) (w : List (NB X q))
    (_ : ∀ b ∈ w, b.Normal) (x y : X _⦋0⦌) (hc : ChS x y (wS w))
    (h : neck.{u} (shL (wd v)) ⟶ X) (r₁ r₂ : neck.{u} (shL (wd v)) ⟶ neck.{u} (shL (wd w))),
    r₁.app _ (nα _) = nα _ → r₂.app _ (nα _) = nα _ →
    r₁ ≫ glue (wS w) x y hc = h → r₂ ≫ glue (wS w) x y hc = h →
    ((nw.{u} v).map (NB.push r₁)).flatMap nB = nw.{u} w →
    ((nw.{u} v).map (NB.push r₂)).flatMap nB = nw.{u} w → r₁ = r₂ := by
  intro v
  induction v with
  | nil =>
    intro _ w _ x y hc h r₁ r₂ h1 h2 _ _ _ _
    exact neck_ext [] _ _ (h1.trans h2.symm)
  | cons b v ih =>
    intro hv w hw x y hc h r₁ r₂ h1 h2 g1 g2 f1 f2
    have hb := hv b List.mem_cons_self
    have hv' : Flanked v := fun c hc => hv c (List.mem_cons_of_mem _ hc)
    cases w with
    | nil => exact neck_nil_hom_ext _ _
    | cons c w =>
      have hcn := hw c List.mem_cons_self
      have hw' : ∀ b ∈ w, b.Normal := fun b hb => hw b (List.mem_cons_of_mem _ hb)
      rw [flatMap_nw_cons] at f1 f2
      set σ := h.app _ (headB b.m (wd v)) with hσdef
      set G := glue (wS (c :: w)) x y hc with hG
      have hGa : ∀ {r : neck.{u} (shL (wd (b :: v))) ⟶ neck.{u} (shL (wd (c :: w)))},
          r ≫ G = h → G.app _ (r.app _ (headB b.m (wd v))) = σ := by
        intro r hr; rw [hσdef, ← hr]; rfl
      have hGh : G.app _ (headB c.m (wd w)) = c.τ := glue_headB c.τ (wS w) x y hc
      have hv0 : ∀ {r : neck.{u} (shL (wd (b :: v))) ⟶ neck.{u} (shL (wd (c :: w)))},
          r.app _ (nα _) = nα _ → v0 (r.app _ (headB b.m (wd v))) = nα _ := by
        intro r hr; exact (v0_app _ _).trans ((congrArg _ (v0_headB _ _)).trans hr)
      have hv1 : ∀ (r : neck.{u} (shL (wd (b :: v))) ⟶ neck.{u} (shL (wd (c :: w)))),
          (tailIn b.m (wd v) ≫ r).app _ (nα _) = v1 (r.app _ (headB b.m (wd v))) := by
        intro r; rw [v1_app, v1_headB]; rfl
      -- the constant case and the head case of each map
      have hconst : ∀ {r : neck.{u} (shL (wd (b :: v))) ⟶ neck.{u} (shL (wd (c :: w)))},
          r.app _ (nα _) = nα _ → r.app _ (headB b.m (wd v)) = cstU _ (v0 (r.app _ (headB b.m (wd v)))) →
          r ≫ G = h → σ = cstU _ x := by
        intro r hr ha hg
        rw [← hGa hg, ha, hv0 hr, app_cstU, glue_α]
      have hhead : ∀ {r : neck.{u} (shL (wd (b :: v))) ⟶ neck.{u} (shL (wd (c :: w)))}
          (p : ⦋b.m + 1⦌ ⟶ ⦋c.m + 1⦌),
          r.app _ (headB b.m (wd v)) = (neck.{u} (shL (c.m :: wd w))).map p.op (headB c.m (wd w)) →
          r ≫ G = h → σ = X.map p.op c.τ := by
        intro r p ha hg
        rw [← hGa hg, ha, ← hGh]
        exact NatTrans.naturality_apply G _ _
      rcases head_cases _ b.F hb c.F _ _ f1 with ⟨-, t1, c1⟩ | ⟨p₁, hp₁, e1, -, -, t1⟩ <;>
        rcases head_cases _ b.F hb c.F _ _ f2 with ⟨-, t2, c2⟩ | ⟨p₂, hp₂, e2, -, -, t2⟩
      · -- both constant
        have ha : r₁.app _ (headB b.m (wd v)) = r₂.app _ (headB b.m (wd v)) := by
          rw [c1, c2, hv0 h1, hv0 h2]
        refine neck_ext_cons _ _ ha ?_
        refine ih hv' (c :: w) hw x y hc (tailIn b.m (wd v) ≫ h) _ _ ?_ ?_ ?_ ?_ t1 t2
        · rw [hv1, c1, v1_cstU, hv0 h1]
        · rw [hv1, c2, v1_cstU, hv0 h2]
        · rw [Category.assoc, g1]
        · rw [Category.assoc, g2]
      · exfalso
        have e := (hconst h1 c1 g1).symm.trans (hhead p₂ e2 g2)
        have := X.unique_nonDegenerate_dim σ (SimplexCategory.const _ ⦋0⦌ 0) ⟨x, vtx_nonDeg x⟩
          (hconst h1 c1 g1) p₂ ⟨c.τ, hcn.1⟩ (hhead p₂ e2 g2)
        omega
      · exfalso
        have := X.unique_nonDegenerate_dim σ (SimplexCategory.const _ ⦋0⦌ 0) ⟨x, vtx_nonDeg x⟩
          (hconst h2 c2 g2) p₁ ⟨c.τ, hcn.1⟩ (hhead p₁ e1 g1)
        omega
      · -- both the head bead
        have hp : p₁ = p₂ := X.unique_nonDegenerate_map σ p₁ ⟨c.τ, hcn.1⟩ (hhead p₁ e1 g1) p₂
          ⟨c.τ, hcn.1⟩ (hhead p₂ e2 g2)
        subst hp
        have ha : r₁.app _ (headB b.m (wd v)) = r₂.app _ (headB b.m (wd v)) := e1.trans e2.symm
        refine neck_ext_cons _ _ ha ?_
        have hφ : ∀ {r : neck.{u} (shL (wd (b :: v))) ⟶ neck.{u} (shL (wd (c :: w)))},
            r.app _ (headB b.m (wd v)) = (neck.{u} (shL (c.m :: wd w))).map p₁.op (headB c.m (wd w)) →
            (tailIn b.m (wd v) ≫ r).app _ (nα _) = (tailIn c.m (wd w)).app _ (nα _) := by
          intro r hr; rw [hv1, hr, v1_map_epi, v1_headB]
        rw [← factorTail_comp (tailIn b.m (wd v) ≫ r₁) (tail_ge _ (hφ e1)),
          ← factorTail_comp (tailIn b.m (wd v) ≫ r₂) (tail_ge _ (hφ e2))]
        congr 1
        have hα' : ∀ {r : neck.{u} (shL (wd (b :: v))) ⟶ neck.{u} (shL (wd (c :: w)))}
            (hr : r.app _ (headB b.m (wd v)) =
              (neck.{u} (shL (c.m :: wd w))).map p₁.op (headB c.m (wd w))),
            (factorTail (tailIn b.m (wd v) ≫ r) (tail_ge _ (hφ hr))).app _ (nα _) = nα _ := by
          intro r hr
          refine tailIn_app_inj (m := c.m) (l := wd w) _ ?_
          rw [← hφ hr]
          exact congrArg (fun f => f.app _ (nα (shL (wd v))))
            (factorTail_comp (tailIn b.m (wd v) ≫ r) (tail_ge _ (hφ hr)))
        have hg' : ∀ {r : neck.{u} (shL (wd (b :: v))) ⟶ neck.{u} (shL (wd (c :: w)))}
            (hr : r.app _ (headB b.m (wd v)) =
              (neck.{u} (shL (c.m :: wd w))).map p₁.op (headB c.m (wd w))),
            r ≫ G = h →
            factorTail (tailIn b.m (wd v) ≫ r) (tail_ge _ (hφ hr)) ≫ glue (wS w) (v1 c.τ) y hc.2 =
              tailIn b.m (wd v) ≫ h := by
          intro r hr hg
          rw [← glue_tailIn c.τ (wS w) x y hc, ← Category.assoc, factorTail_comp, Category.assoc]
          exact congrArg (tailIn b.m (wd v) ≫ ·) hg
        have hf' : ∀ {r : neck.{u} (shL (wd (b :: v))) ⟶ neck.{u} (shL (wd (c :: w)))}
            (hr : r.app _ (headB b.m (wd v)) =
              (neck.{u} (shL (c.m :: wd w))).map p₁.op (headB c.m (wd w))),
            ((nw.{u} v).map (NB.push (tailIn b.m (wd v) ≫ r))).flatMap nB =
              (nw.{u} w).map (NB.push (tailIn c.m (wd w))) →
            ((nw.{u} v).map (NB.push (factorTail (tailIn b.m (wd v) ≫ r) (tail_ge _ (hφ hr))))).flatMap
              nB = nw.{u} w := by
          intro r hr ht
          refine map_push_inj (tailIn c.m (wd w)) ?_
          rw [← flatMap_push_mono _ _ (flanked_push _ (flanked_nw hv')), map_push_comp,
            factorTail_comp]
          exact ht
        exact ih hv' w hw' (v1 c.τ) y hc.2 (tailIn b.m (wd v) ≫ h) _ _ (hα' e1) (hα' e2)
          (hg' e1 g1) (hg' e2 g2) (hf' e1 t1) (hf' e2 t2)

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
