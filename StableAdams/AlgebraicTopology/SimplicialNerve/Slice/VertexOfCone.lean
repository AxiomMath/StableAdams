module

public import StableAdams.AlgebraicTopology.SimplicialSet.Join.ConeFaces
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.ToMap

@[expose] public section

/-!
# From cones in `Q_d` to cone vertices of `G_d(A)`

A vertex of `Q_d` is a map `f : J_0(K) = Δ[0] ⋆ K → N_hc C` restricting to `d` on `K`; its apex object is
that of the vertex `sliceProj f`. For a face `σ = B ∪ {t}` of `K`, the cone face `{*} ∪ σ` carries the
interval map `Iv f * t B : I^B → C(f(*), f(t))`; with apex `A` these are the families of a vertex of
`G_d(A)`: the deletion and composition equations are the negative and positive face laws of interval
maps, the suffix intervals being those of `d = f|_K`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve OrdJoin

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-! ### Transport helpers -/

lemma eComp_eqToHom_app {X X' Y Y' Z Z' : O} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {U : SimplexCategoryᵒᵖ}
    (f : (EnrichedCategory.Hom (V := SSet.{v}) X Y).obj U) (g : (EnrichedCategory.Hom (V := SSet.{v}) Y Z).obj U) :
    (eComp SSet.{v} X' Y' Z').app U ((eqToHom (homEq hX hY)).app U f, (eqToHom (homEq hY hZ)).app U g) =
      (eqToHom (homEq hX hZ)).app U ((eComp SSet.{v} X Y Z).app U (f, g)) := by
  subst hX hY hZ; rfl

section Univ

universe w

/-- The cone `J_0(K)` as a face complex. -/
abbrev LK {m : ℕ} (K : (Δ[m] : SSet.{w}).Subcomplex) : (Δ[0 + 1 + m] : SSet.{w}).Subcomplex :=
  join (⊤ : (Δ[0] : SSet.{w}).Subcomplex) K

lemma vert_sf {m : ℕ} {K : (Δ[m] : SSet.{w}).Subcomplex} {j : Fin (m + 1)} (hj : stdSimplex.face {j} ≤ K) :
    stdSimplex.face {sf j} ≤ LK K := by
  refine face_join_of ?_
  rwa [show ({sf j} : Finset (Fin (0 + 1 + m + 1))) = ({j} : Finset (Fin (m + 1))).image sf by simp,
    sfPart_image]

end Univ

variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex}

/-- The suffix index of a non-apex vertex. -/
def unsf (k : Fin (0 + 1 + m + 1)) (hk : k ≠ apex m) : Fin (m + 1) :=
  ⟨k.val - 1, by
    have : k.val ≠ 0 := fun e => hk (Fin.ext (by simp [apex, OrdJoin.pre, e]))
    omega⟩

lemma sf_unsf (k : Fin (0 + 1 + m + 1)) (hk : k ≠ apex m) : sf (unsf k hk) = k := by
  have : k.val ≠ 0 := fun e => hk (Fin.ext (by simp [apex, OrdJoin.pre, e]))
  exact Fin.ext (by simp [sf, suf, unsf]; omega)

lemma unsf_sf (j : Fin (m + 1)) (h : sf j ≠ apex m) : unsf (sf j) h = j :=
  Fin.ext (by simp [sf, suf, unsf])

/-! ### Objects -/

variable (f : (OrdJoin.J 0 K : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

lemma Ds_sufIncl {n : ℕ} (e : ⦋n⦌ ⟶ ⦋m⦌) (he : stdSimplex.objEquiv.symm e ∈ K.obj (op ⦋n⦌))
    (he' : stdSimplex.objEquiv.symm (e ≫ sufHom 0) ∈ (LK K).obj (op ⦋n⦌)) :
    Ds K (sufIncl ⊤ K ≫ f) e he = Ds (LK K) f (e ≫ sufHom 0) he' := rfl

/-- **The suffix objects of a cone are those of its restriction.** -/
lemma ob_sf (j : Fin (m + 1)) (hj : stdSimplex.face {j} ≤ K) :
    ob K (sufIncl ⊤ K ≫ f) j hj = ob (LK K) f (sf j) (vert_sf hj) := by
  have hc : SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫ sufHom 0 = SimplexCategory.const ⦋0⦌ ⦋0 + 1 + m⦌ (sf j) := by
    ext i : 3; rfl
  have he' : stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫ sufHom 0) ∈ (LK K).obj (op ⦋0⦌) := by
    rw [hc]; exact vert_mem _ _ (vert_sf hj)
  exact congrArg (fun G : EnrichedFunctor SSet.{v} (T.{v} 0) O => G.obj (tt 0))
    (Ds_congr (L := LK K) (v := f) hc he' (vert_mem _ _ (vert_sf hj)))

/-- **The apex object of a cone is the object of its slice projection.** -/
lemma ob_apex : ob (LK K) f (apex m) vert_apex =
    (SSet.yonedaEquiv (preIncl (q := 0) K ≫ f)).obj (tt 0) := by
  have hc : (𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌) ≫ preHom (r := 0) m = SimplexCategory.const ⦋0⦌ ⦋0 + 1 + m⦌ (apex m) := by
    ext i : 3
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rfl
  have he' : stdSimplex.objEquiv.symm ((𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌) ≫ preHom (r := 0) m) ∈ (LK K).obj (op ⦋0⦌) := by
    rw [hc]; exact vert_mem _ _ vert_apex
  exact (congrArg (fun G : EnrichedFunctor SSet.{v} (T.{v} 0) O => G.obj (tt 0))
    (Ds_congr (L := LK K) (v := f) hc he' (vert_mem _ _ vert_apex))).symm


/-! ### Suffix intervals of a cone are those of its restriction -/

/-- **Interval maps of the restriction `f|_K` are suffix interval maps of `f`.** -/
theorem Iv_sufIncl (a b : Fin (m + 1)) (M : Finset (Fin (m + 1))) (h : IAdm K a b M) {U : SimplexCategoryᵒᵖ}
    (c : (Cb.{v} M).obj U) (c' : (Cb.{v} (M.image sf)).obj U)
    (hc : ∀ j (hj : j ∈ M) (hj' : sf j ∈ M.image sf), cv c (crd j hj) = cv c' (crd (sf j) hj')) :
    (Iv K (sufIncl ⊤ K ≫ f) a b M h).app U c =
      (eqToHom (homEq (ob_sf f a h.va).symm (ob_sf f b h.vb).symm)).app U
        ((Iv (LK K) f (sf a) (sf b) (M.image sf) h.sufL).app U c') := by
  let e := ev a b M ≫ sufHom (m := m) 0
  have hes : StrictMono e.toOrderHom := fun i j hij => sf_lt_sf.2 (ev_strictMono a b M hij)
  have he' : stdSimplex.objEquiv.symm e ∈ (LK K).obj (op ⦋(Fv a b M).card - 1⦌) :=
    mem_of_face _ _ _ h.sufL.face fun k => by
      have hk := ev_mem a b M k
      change sf ((ev a b M).toOrderHom k) ∈ _
      rcases Finset.mem_insert.1 hk with hk | hk
      · rw [hk]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hk with hk | hk
      · rw [hk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
  have hX' : (Ds (LK K) f e he').obj (tt 0) = ob (LK K) f (sf a) h.sufL.va :=
    (ev_obj_zero (L := K) (v := sufIncl ⊤ K ≫ f) h).trans (ob_sf f a h.va)
  have hY' : (Ds (LK K) f e he').obj (tt (Fin.last _)) = ob (LK K) f (sf b) h.sufL.vb :=
    (ev_obj_last (L := K) (v := sufIncl ⊤ K ≫ f) h).trans (ob_sf f b h.vb)
  rw [Iv_eq_E (L := LK K) (v := f) e hes he' 0 (Fin.last _) (Fin.zero_le _) h.sufL
    (congrArg sf (ev_zero h)) (congrArg sf (ev_last h)) (fun x hx => ?_)
    (fun w h₁ h₂ => crd ((ev a b M).toOrderHom w) (ev_inner h w h₁ h₂)) hX' hY' c' c
    (fun w h₁ h₂ hw => hc _ _ hw) (fun w h₁ h₂ hw => absurd (Finset.mem_image_of_mem _ (ev_inner h w h₁ h₂)) hw)]
  · rw [Iv_app, E_app, E_app]
    exact (eqToHom_app_trans _ _ _).symm
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, h₁, h₂, hw⟩ := Fv_mem_inner h hj
    exact ⟨w, h₁, h₂, congrArg sf hw⟩


/-! ### The forward map -/

lemma ob_map_congr {N : ℕ} {L : (Δ[N] : SSet.{max u v}).Subcomplex} {v₁ v₂ : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O}
    (h : v₁ = v₂) (a : Fin (N + 1)) (ha : stdSimplex.face {a} ≤ L) : ob L v₁ a ha = ob L v₂ a ha := by
  subst h; rfl

lemma ne_apex_of_mem_image {B : Finset (Fin (m + 1))} {k : Fin (0 + 1 + m + 1)} (hk : k ∈ B.image sf) :
    k ≠ apex m := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
  exact sf_ne_apex j

lemma unsf_mem {B : Finset (Fin (m + 1))} {k : Fin (0 + 1 + m + 1)} (hk : k ∈ B.image sf) :
    unsf k (ne_apex_of_mem_image hk) ∈ B := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
  rwa [unsf_sf]

/-- Global cone coordinates `sf j` read as suffix coordinates `j`. -/
def σimg (B : Finset (Fin (m + 1))) : Crd.{v} (B.image sf) → Crd.{v} B :=
  fun k => crd (unsf k.1.down (ne_apex_of_mem_image k.2)) (unsf_mem k.2)

lemma cv_σimg {B : Finset (Fin (m + 1))} {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} B).obj U) (j : Fin (m + 1))
    (hj : sf j ∈ B.image sf) (hj' : j ∈ B) : cv ((reindex (σimg B)).app U c) (crd (sf j) hj) = cv c (crd j hj') :=
  cv_crd_congr c (unsf_sf j _) _ _

variable {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A : O}

lemma hsuf (hf : sufIncl ⊤ K ≫ f = d) (t : Fin (m + 1)) (ht : stdSimplex.face {t} ≤ K) :
    ob (LK K) f (sf t) (vert_sf ht) = ob K d t ht :=
  (ob_sf f t ht).symm.trans (ob_map_congr hf t ht)

/-- **The cone family of a cone** `f` with apex `A`. -/
noncomputable def cfam (hf : sufIncl ⊤ K ≫ f = d) (hA : ob (LK K) f (apex m) vert_apex = A) :
    Fam K d A (Δ[0] : SSet.{v}) := fun t B h =>
  snd _ _ ≫ reindex (σimg B) ≫ Iv (LK K) f (apex m) (sf t) (B.image sf) (IAdm.cone h) ≫
    eqToHom (homEq hA (hsuf f hf t h.vert))

lemma cfam_app (hf : sufIncl ⊤ K ≫ f = d) (hA : ob (LK K) f (apex m) vert_apex = A) (t B h) {U : SimplexCategoryᵒᵖ}
    (y : (Δ[0] : SSet.{v}).obj U) (c : (Cb.{v} B).obj U) :
    (cfam f hf hA t B h).app U ((y, c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (eqToHom (homEq hA (hsuf f hf t h.vert))).app U
        ((Iv (LK K) f (apex m) (sf t) (B.image sf) (IAdm.cone h)).app U ((reindex (σimg B)).app U c)) := rfl

lemma isCone_cfam (hf : sufIncl ⊤ K ≫ f = d) (hA : ob (LK K) f (apex m) vert_apex = A) : IsCone (cfam f hf hA) := by
  subst hf
  refine ⟨fun t B h w hw U y c hc => ?_, fun t B h w hw U y c hc => ?_⟩
  · rw [cfam_app, cfam_app]
    congr 1
    have hw' : sf w ∈ B.image sf := Finset.mem_image_of_mem _ hw
    rw [Iv_neg _ _ _ (IAdm.cone h) (sf w) hw' _ (by rw [cv_σimg c w hw' hw]; exact hc)]
    refine Iv_congr ?_ _ _ _ _ fun k hk hk' => ?_
    · rw [Finset.image_erase suf_injective]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk'
      rw [resC_app]
      refine (cv_σimg c j _ (Finset.mem_of_mem_erase hj)).trans ?_
      exact (cv_σimg ((resC (Finset.erase_subset w B)).app U c) j hk' hj).symm
  · rw [cfam_app, cfam_app]
    have hw' : sf w ∈ B.image sf := Finset.mem_image_of_mem _ hw
    have hfs : ∀ j, sf j ∈ (B.filter (w < ·)).image sf → j ∈ B.filter (w < ·) := fun j hj => by
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hj
      rwa [← suf_injective e]
    rw [Iv_sufIncl f w t _ (h.suf hw) ((resC (Finset.filter_subset _ B)).app U c)
      ((reindex (σimg _)).app U ((resC (Finset.filter_subset _ B)).app U c))
      (fun j hj hj' => (cv_σimg _ j hj' hj).symm)]
    rw [Iv_pos _ _ _ (IAdm.cone h) (sf w) hw' _ (by rw [cv_σimg c w hw' hw]; exact hc)]
    erw [eComp_eqToHom_app hA (hsuf f rfl w (h.pre hw).vert) (hsuf f rfl t h.vert)]
    congr 2
    refine Prod.ext ?_ ?_
    · refine Iv_congr ?_ _ _ _ _ fun k hk hk' => ?_
      · ext k
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, h2⟩; exact ⟨j, ⟨hj, sf_lt_sf.1 h2⟩, rfl⟩
        · rintro ⟨j, ⟨hj, h2⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, sf_lt_sf.2 h2⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk'
        rw [resC_app]
        refine (cv_σimg c j _ (Finset.mem_filter.1 hj).1).trans ?_
        exact (cv_σimg ((resC (Finset.filter_subset _ B)).app U c) j hk' hj).symm
    · refine Iv_congr ?_ _ _ _ _ fun k hk hk' => ?_
      · ext k
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, h2⟩; exact ⟨j, ⟨hj, sf_lt_sf.1 h2⟩, rfl⟩
        · rintro ⟨j, ⟨hj, h2⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, sf_lt_sf.2 h2⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk'
        rw [resC_app]
        refine (cv_σimg c j _ (Finset.mem_filter.1 hj).1).trans ?_
        exact (cv_σimg ((resC (Finset.filter_subset _ B)).app U c) j hk' (hfs j hk')).symm


/-! ### Cone vertices of `Q_d` over `A` -/

variable (K d A) in
/-- **The cones over `A` in `Q_d`**: vertices of the suffix slice whose apex object is `A`. -/
def VQ : Type (max u v) := {x : (Q K d) _⦋0⦌ // ((OrdJoin.sliceProj K d).app _ x).obj (tt 0) = A}

lemma VQ.apex (x : VQ K d A) : ob (LK K) x.1.1 (apex m) vert_apex = A :=
  (ob_apex x.1.1).trans x.2

/-- **The cone vertex of `G_d(A)` of a cone over `A`.** -/
noncomputable def coneToG (x : VQ K d A) : (G K d A) _⦋0⦌ :=
  ⟨cfam x.1.1 x.1.2 x.apex, isCone_cfam x.1.1 x.1.2 x.apex⟩

end SufCone

end StableAdams.SectionedFibrationClassification
