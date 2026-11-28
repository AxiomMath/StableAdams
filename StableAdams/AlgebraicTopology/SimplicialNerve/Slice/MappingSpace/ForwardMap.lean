module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.CubeMaps
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.WalkingIsoZigzag
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.CurryEvaluation
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.PinchedCubeDescent
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.MappingPathFibration
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.IntervalMaps
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeFamilyExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward map `Map^R_{Q_d}(u, v)_n → Hom(Sⁿ₊, H⁺(u, v))`

For a simplex `σ`, the interval maps `ΓF σ`, `ΓG σ` descend to the positive pinched cube:
`fσ σ : Sⁿ₊ → C(A, P)` (the `V`-coordinate) and the cone family `gσ σ` over `I × Sⁿ₊`
(the path coordinate, a map `I × Sⁿ₊ → G_d(A)`). The cubical face equations are the negative and
positive face laws at suffix vertices; at `t_P = 0` the face omits `P` and is the constant cone `u`; at
`t_P = 1` the composition equation is `v ∘ f`. Hence a map `Φσ σ : Sⁿ₊ → H⁺(u, v)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {n : ℕ}

/-! ### The `V`-coordinate -/

/-- **The `V`-coordinate** `Sⁿ₊ → C(A, P)` of a simplex of `Map^R`. -/
noncomputable def fσ (σ : (RM uA vP).obj (op ⦋n⦌)) : SpU.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) A P :=
  lift (lift (ProductCone.toPt _) (𝟙 _)) (ProductCone.toPt _) ≫
    descNF (Y := (Δ[0] : SSet.{v})) (Z := (Δ[0] : SSet.{v})) (fst _ _ ≫ snd _ _ ≫ ΓF σ)
      (fun _ _ z z' _ hr => ΓF_rel σ z z' hr)

lemma fσ_app (σ : (RM uA vP).obj (op ⦋n⦌)) {U : SimplexCategoryᵒᵖ} (s : (SpU.{v} n).obj U) :
    (fσ σ).app U s = (ΓF σ).app U (rep lab s) := rfl

lemma fσ_nf (σ : (RM uA vP).obj (op ⦋n⦌)) {U : SimplexCategoryᵒᵖ} (z : (cube.{v} n).obj U) :
    (fσ σ).app U (nf lab z) = (ΓF σ).app U z :=
  descNF_app (Y := (Δ[0] : SSet.{v})) (Z := (Δ[0] : SSet.{v})) (fst _ _ ≫ snd _ _ ≫ ΓF σ)
    (fun _ _ z z' _ hr => ΓF_rel σ z z' hr) _ z _

/-! ### The path coordinate -/

/-- **The cone family of the path coordinate**, over `I × Sⁿ₊`. -/
noncomputable def gσ (σ : (RM uA vP).obj (op ⦋n⦌)) : Fam K d A ((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) := fun t B hB =>
  descNF (ΓG σ t B hB) (fun _ a z z' c hr => ΓG_rel σ t B hB a z z' c hr)

lemma gσ_app (σ : (RM uA vP).obj (op ⦋n⦌)) (t B hB) {U : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{v}).obj U)
    (s : (SpU.{v} n).obj U) (c : (Cb.{v} B).obj U) :
    (gσ σ t B hB).app U (((a, s), c) : (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (ΓG σ t B hB).app U ((a, rep lab s), c) := rfl

lemma gσ_nf (σ : (RM uA vP).obj (op ⦋n⦌)) (t B hB) {U : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{v}).obj U)
    (z : (cube.{v} n).obj U) (c : (Cb.{v} B).obj U) :
    (gσ σ t B hB).app U (((a, nf lab z), c) : (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (ΓG σ t B hB).app U ((a, z), c) :=
  descNF_app _ _ a z c

/-! ### The cubical face equations -/

lemma Mg_erase_sv (B : Finset (Fin (m + 1))) (w : Fin (m + 1)) :
    (Mg n B).erase (sv (n + 1) w) = Mg n (B.erase w) := by
  ext k
  rw [Finset.mem_erase, mem_Mg, mem_Mg]
  constructor
  · rintro ⟨hne, h0, hB⟩
    refine ⟨h0, fun j e => Finset.mem_erase.2 ⟨fun e' => hne (e.trans (e' ▸ rfl)), hB j e⟩⟩
  · rintro ⟨h0, hB⟩
    exact ⟨fun e => (Finset.mem_erase.1 (hB w e)).1 rfl, h0, fun j e => (Finset.mem_erase.1 (hB j e)).2⟩

lemma Mg_filter_lt_sv (B : Finset (Fin (m + 1))) (w : Fin (m + 1)) :
    (Mg n B).filter (· < sv (n + 1) w) = Mg n (B.filter (· < w)) := by
  ext k
  rw [Finset.mem_filter, mem_Mg, mem_Mg]
  constructor
  · rintro ⟨⟨h0, hB⟩, hw⟩
    refine ⟨h0, fun j e => Finset.mem_filter.2 ⟨hB j e, ?_⟩⟩
    rw [e] at hw; exact sv_lt_sv.1 hw
  · rintro ⟨h0, hB⟩
    refine ⟨⟨h0, fun j e => (Finset.mem_filter.1 (hB j e)).1⟩, ?_⟩
    rcases vcases (m := m) k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact pv_lt_sv _ _
    · exact sv_lt_sv.2 (Finset.mem_filter.1 (hB j rfl)).2

lemma sfP_Mg_filter_gt_sv (B : Finset (Fin (m + 1))) (w : Fin (m + 1)) :
    sfP ((Mg n B).filter (sv (n + 1) w < ·)) = B.filter (w < ·) := by
  rw [sfP_filter_gt_sv, sfP_Mg]

lemma eqToHom_app_congr {P₁ Q₁ : SSet.{v}} (p q : P₁ = Q₁) {U : SimplexCategoryᵒᵖ} {x y : P₁.obj U} (h : x = y) :
    (eqToHom p).app U x = (eqToHom q).app U y := by subst h; rfl

lemma eComp_tr_mixed {X₁ Y₁ Z₁ X Y Z : O} (hX : X₁ = X) (hY : Y₁ = Y) (hZ : Z₁ = Z) {U : SimplexCategoryᵒᵖ}
    (f : (EnrichedCategory.Hom (V := SSet.{v}) X₁ Y₁).obj U) (g : (EnrichedCategory.Hom (V := SSet.{v}) Y Z).obj U)
    (p : EnrichedCategory.Hom (V := SSet.{v}) X₁ Z₁ = EnrichedCategory.Hom (V := SSet.{v}) X Z)
    (q : EnrichedCategory.Hom (V := SSet.{v}) Y Z = EnrichedCategory.Hom (V := SSet.{v}) Y₁ Z₁)
    (r : EnrichedCategory.Hom (V := SSet.{v}) X₁ Y₁ = EnrichedCategory.Hom (V := SSet.{v}) X Y) :
    (eqToHom p).app U ((eComp SSet.{v} X₁ Y₁ Z₁).app U (f, (eqToHom q).app U g)) =
      (eComp SSet.{v} X Y Z).app U ((eqToHom r).app U f, g) := by
  subst hX hY hZ
  simp only [eqToHom_refl, NatTrans.id_app]
  rfl

/-- **The negative face at a suffix vertex.** -/
theorem ΓG_neg (σ : (RM uA vP).obj (op ⦋n⦌)) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (hB : Adm K t B)
    (w : Fin (m + 1)) (hw : w ∈ B) {U : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{v}).obj U) (z : (cube.{v} n).obj U)
    (c : (Cb.{v} B).obj U) (hc : cv c (crd w hw) = CubeNerve.cst 0 U) :
    (ΓG σ t B hB).app U (((a, z), c) : (((Δ[1] : SSet.{v}) ⊗ cube.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (ΓG σ t (B.erase w) (hB.erase w)).app U ((a, z), (resC (Finset.erase_subset w B)).app U c) := by
  have hk : sv (n + 1) w ∈ Mg n B := sv_mem_Mg.2 hw
  rw [ΓG_app, ΓG_app, (Sσ σ).neg _ _ _ _ _ hk U _ (by change glo _ _ _ = _; rw [glo_sv, wext_mem c hw]; exact hc)]
  refine eqToHom_app_congr _ _ ((Sσ σ).Φ_congr (Mg_erase_sv B w) _ _ _ _ fun k hk₁ hk₂ => ?_)
  change glo (zp z a) (wext c) k = glo (zp z a) (wext ((resC (Finset.erase_subset w B)).app U c)) k
  rcases vcases (m := m) k with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [glo_pv, glo_pv]
  · rw [glo_sv, glo_sv]
    have hj : j ∈ B.erase w := (mem_Mg.1 hk₂).2 j rfl
    rw [wext_mem _ hj, wext_mem _ (Finset.mem_of_mem_erase hj)]
    rfl

/-- **The positive face at a suffix vertex.** -/
theorem ΓG_pos (σ : (RM uA vP).obj (op ⦋n⦌)) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (hB : Adm K t B)
    (w : Fin (m + 1)) (hw : w ∈ B) {U : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{v}).obj U) (z : (cube.{v} n).obj U)
    (c : (Cb.{v} B).obj U) (hc : cv c (crd w hw) = CubeNerve.cst 1 U) :
    (ΓG σ t B hB).app U (((a, z), c) : (((Δ[1] : SSet.{v}) ⊗ cube.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (eComp SSet.{v} A (ob K d w (hB.pre hw).vert) (ob K d t hB.vert)).app U
        ((ΓG σ w _ (hB.pre hw)).app U ((a, z), (resC (Finset.filter_subset _ B)).app U c),
          (Iv K d w t _ (hB.suf hw)).app U ((resC (Finset.filter_subset _ B)).app U c)) := by
  have hk : sv (n + 1) w ∈ Mg n B := sv_mem_Mg.2 hw
  rw [ΓG_app, ΓG_app, (Sσ σ).pos _ _ _ _ _ hk U _ (by change glo _ _ _ = _; rw [glo_sv, wext_mem c hw]; exact hc)]
  have hS := Sσ_suf σ w t _ ((iadm_Mg hB).suf hk) (U := U)
    ((resC (Finset.filter_subset (sv (n + 1) w < ·) (Mg n B))).app U (gc (glo (zp z a) (wext c)) (Mg n B)))
  rw [hS]
  have h1 := (Sσ σ).Φ_congr (Mg_filter_lt_sv B w) ((iadm_Mg hB).pre hk) (iadm_Mg (hB.pre hw)) (U := U)
    ((resC (Finset.filter_subset (· < sv (n + 1) w) (Mg n B))).app U (gc (glo (zp z a) (wext c)) (Mg n B)))
    (gc (glo (zp z a) (wext ((resC (Finset.filter_subset (· < w) B)).app U c))) (Mg n (B.filter (· < w))))
    (fun k hk₁ hk₂ => by
      change glo (zp z a) (wext c) k = glo (zp z a) (wext ((resC (Finset.filter_subset (· < w) B)).app U c)) k
      rcases vcases (m := m) k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [glo_pv, glo_pv]
      · rw [glo_sv, glo_sv]
        have hj : j ∈ B.filter (· < w) := (mem_Mg.1 hk₂).2 j rfl
        rw [wext_mem _ hj, wext_mem _ (Finset.mem_filter.1 hj).1]
        rfl)
  rw [h1]
  have h2 := Iv_congr (L := K) (v := d) (sfP_Mg_filter_gt_sv B w) (IAdm.ofSufJ ((iadm_Mg hB).suf hk)) (hB.suf hw)
    (rdS.app U ((resC (Finset.filter_subset (sv (n + 1) w < ·) (Mg n B))).app U (gc (glo (zp z a) (wext c)) (Mg n B))))
    ((resC (Finset.filter_subset (w < ·) B)).app U c) (fun j hj hj' => by
      change glo (zp z a) (wext c) (sv (n + 1) j) = _
      rw [glo_sv, wext_mem c (Finset.mem_filter.1 hj').1]
      rfl)
  rw [h2]
  exact eComp_tr_mixed (Xc_zero (K := K) (d := d) (P := P) (n := n)) (Xc_sv w (hB.pre hw).vert) (Xc_sv t hB.vert) _ _ _ _ _

/-- **The path coordinate is a cone family.** -/
theorem gσ_isCone (σ : (RM uA vP).obj (op ⦋n⦌)) : IsCone (gσ σ) := by
  refine ⟨fun t B h w hw U y c hc => ?_, fun t B h w hw U y c hc => ?_⟩
  · obtain ⟨a, s⟩ := y
    exact ΓG_neg σ t B h w hw a (rep lab s) c hc
  · obtain ⟨a, s⟩ := y
    exact ΓG_pos σ t B h w hw a (rep lab s) c hc

/-! ### The endpoint equations -/

lemma eqToHom_app_id {P₁ : SSet.{v}} (p : P₁ = P₁) {U : SimplexCategoryᵒᵖ} (x : P₁.obj U) : (eqToHom p).app U x = x := by
  rw [eqToHom_refl]; rfl

lemma pv_last_mem_Mg (B : Finset (Fin (m + 1))) : pv m (Fin.last (n + 1)) ∈ Mg n B :=
  pv_mem_Mg (Fin.last_pos.ne')

lemma Mg_filter_lt_P (B : Finset (Fin (m + 1))) : (Mg n B).filter (· < pv m (Fin.last (n + 1))) = Mp n m := by
  ext k
  rw [Finset.mem_filter, mem_Mg, mem_Mp]
  constructor
  · rintro ⟨⟨h0, -⟩, h1⟩; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0, fun j e => ?_⟩, h1⟩
    rw [e] at h1; exact absurd h1 (not_lt.2 (pv_lt_sv _ _).le)

/-- **At `t_P = 0` the path is the constant cone `u`.** -/
theorem gσ_zero (σ : (RM uA vP).obj (op ⦋n⦌)) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (hB : Adm K t B)
    {U : SimplexCategoryᵒᵖ} (s : (SpU.{v} n).obj U) (c : (Cb.{v} B).obj U) :
    (gσ σ t B hB).app U (((CubeNerve.cst 0 U, s), c) : (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (uA.1 t B hB).app U ((pt0 U, c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U) := by
  rw [gσ_app, ΓG_app, (Sσ σ).neg _ _ _ _ _ (pv_last_mem_Mg B) U _
    (by change glo _ _ _ = _; rw [glo_pv, zp_last])]
  have hP : pv m (Fin.last (n + 1)) ∉ (Mg n B).erase (pv m (Fin.last (n + 1))) := Finset.notMem_erase _ _
  rw [Sσ_cone σ 0 zero_ne_last'' t _ _ hP]
  have hBe : sfP ((Mg n B).erase (pv m (Fin.last (n + 1)))) = B := by rw [sfP_erase_pv, sfP_Mg]
  refine (eqToHom_app_trans _ _ _).trans ((eqToHom_app_id _ _).trans
    (fam_congr uA.1 t hBe _ hB _ _ _ fun j hj hj' => ?_))
  change glo (zp (rep lab s) (CubeNerve.cst 0 U)) (wext c) (sv (n + 1) j) = _
  rw [glo_sv, wext_mem c hj']

/-- **At `t_P = 1` the path is `v ∘ f`.** -/
theorem gσ_one (σ : (RM uA vP).obj (op ⦋n⦌)) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (hB : Adm K t B)
    {U : SimplexCategoryᵒᵖ} (s : (SpU.{v} n).obj U) (c : (Cb.{v} B).obj U) :
    (gσ σ t B hB).app U (((CubeNerve.cst 1 U, s), c) : (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (eComp SSet.{v} A P (ob K d t hB.vert)).app U ((fσ σ).app U s,
        (vP.1 t B hB).app U ((pt0 U, c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U)) := by
  rw [gσ_app, ΓG_app, (Sσ σ).pos _ _ _ _ _ (pv_last_mem_Mg B) U _
    (by change glo _ _ _ = _; rw [glo_pv, zp_last])]
  have hS := Sσ_last σ t _ ((iadm_Mg hB).suf (pv_last_mem_Mg B)) (U := U)
    ((resC (Finset.filter_subset (pv m (Fin.last (n + 1)) < ·) (Mg n B))).app U
      (gc (glo (zp (rep lab s) (CubeNerve.cst 1 U)) (wext c)) (Mg n B)))
  rw [hS]
  have h1 := (Sσ σ).Φ_congr (Mg_filter_lt_P B) ((iadm_Mg hB).pre (pv_last_mem_Mg B)) iadm_Mp (U := U)
    ((resC (Finset.filter_subset (· < pv m (Fin.last (n + 1))) (Mg n B))).app U
      (gc (glo (zp (rep lab s) (CubeNerve.cst 1 U)) (wext c)) (Mg n B)))
    (gc (glo (zp (rep lab s) (CubeNerve.cst 0 U)) (fun _ => CubeNerve.cst 0 U)) (Mp n m))
    (fun k hk₁ hk₂ => by
      change glo (zp (rep lab s) (CubeNerve.cst 1 U)) (wext c) k = glo (zp (rep lab s) (CubeNerve.cst 0 U)) _ k
      obtain ⟨h0, hl⟩ := mem_Mp.1 hk₂
      obtain ⟨i, rfl, -⟩ := le_pv_iff hl.le
      rw [glo_pv, glo_pv]
      induction i using Fin.lastCases with
      | last => exact absurd hl (lt_irrefl _)
      | cast i =>
        induction i using Fin.cases with
        | zero => exact absurd h0 (lt_irrefl _)
        | succ i => rw [zp_pos, zp_pos])
  rw [h1]
  have h2 := fam_congr vP.1 t (by rw [sfP_filter_gt_pv, sfP_Mg]) (Adm.ofJoin ((iadm_Mg hB).suf (pv_last_mem_Mg B))) hB
    (pt0 U) (rdS.app U ((resC (Finset.filter_subset (pv m (Fin.last (n + 1)) < ·) (Mg n B))).app U
      (gc (glo (zp (rep lab s) (CubeNerve.cst 1 U)) (wext c)) (Mg n B)))) c (fun j hj hj' => by
        change glo (zp (rep lab s) (CubeNerve.cst 1 U)) (wext c) (sv (n + 1) j) = _
        rw [glo_sv, wext_mem c hj'])
  rw [h2, fσ_app, ΓF_app]
  exact eComp_tr_mixed (Xc_zero (K := K) (d := d) (P := P) (n := n)) Xc_P (Xc_sv t hB.vert) _ _ _ _ _

/-! ### The map `Sⁿ₊ → H⁺(u, v)` -/

section Plus

variable {Y : SSet.{v}}

lemma toFam_comp_app {Y' : SSet.{v}} {X : O} (φ : Y' ⟶ Y) (ψ : Y ⟶ G K d X) (t B h) {U : SimplexCategoryᵒᵖ}
    (y : Y'.obj U) (c : (Cb.{v} B).obj U) :
    (toFam (φ ≫ ψ) t B h).app U ((y, c) : (Y' ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (toFam ψ t B h).app U ((φ.app U y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) := rfl

lemma const_vtx (e : Fin 2) {U : SimplexCategoryᵒᵖ} {Z : SSet.{v}} (x : Z.obj U) :
    (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm e : (Δ[1] : SSet.{v}) _⦋0⦌)).app U x = CubeNerve.cst e U := by
  apply stdSimplex.objEquiv.injective
  ext k : 3
  rfl

lemma toFam_ptW {X : O} (w : (G K d X) _⦋0⦌) (t B h) {U : SimplexCategoryᵒᵖ} (y : Y.obj U) (c : (Cb.{v} B).obj U) :
    (toFam (ProductCone.toPt Y ≫ ptW w) t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (w.1 t B h).app U ((pt0 U, c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U) := by
  change ((((ptW w).app U ((ProductCone.toPt Y).app U y))).1 t B h).app U
    ((ProductCone.idS U, c) : (SSet.stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj U) = _
  have e : (ptW w).app U ((ProductCone.toPt Y).app U y) = (G K d X).map (U.unop.const ⦋0⦌ 0).op w := rfl
  rw [e, G_map_val, Fam.pull_app]
  congr 2

lemma toFam_bMap (f : Y ⟶ EnrichedCategory.Hom (V := SSet.{v}) A P) (t B h) {U : SimplexCategoryᵒᵖ} (y : Y.obj U)
    (c : (Cb.{v} B).obj U) :
    (toFam (f ≫ bMap K d A P vP) t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (eComp SSet.{v} A P (ob K d t h.vert)).app U (f.app U y,
        (vP.1 t B h).app U ((pt0 U, c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U)) := by
  change ((((pre K d A P).app U ((f.app U y, (SSet.const vP).app U (f.app U y)) :
    (EnrichedCategory.Hom (V := SSet.{v}) A P ⊗ G K d P : SSet.{v}).obj U))).1 t B h).app U
      ((ProductCone.idS U, c) : (SSet.stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj U) = _
  rw [pre_val, Fam.pre_app]
  congr 2
  exact yonedaEquiv_symm_app_id _


/-- **The path coordinate** `I × Sⁿ₊ → G_d(A)`. -/
noncomputable def Gσ (σ : (RM uA vP).obj (op ⦋n⦌)) : (Δ[1] : SSet.{v}) ⊗ SpU.{v} n ⟶ G K d A :=
  ofFam (gσ σ) (gσ_isCone σ)

/-- The path coordinate as `Sⁿ₊ → G_d(A)^I`. -/
noncomputable def lamσ (σ : (RM uA vP).obj (op ⦋n⦌)) : SpU.{v} n ⟶ FunComplex.pathObj (G K d A) :=
  PW.curryM (Gσ σ)

lemma lamσ_one (σ : (RM uA vP).obj (op ⦋n⦌)) :
    lamσ σ ≫ FunComplex.eval (G K d A) 1 = fσ σ ≫ bMap K d A P vP := by
  rw [lamσ, MapPathT.curry_eval]
  apply toFam_injective
  funext t B h
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun sc => ?_)
  obtain ⟨s, c⟩ := sc
  rw [toFam_comp_app, Gσ, toFam_ofFam, toFam_bMap]
  change (gσ σ t B h).app U ((((SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 1)).app U s, s), c) :
    (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) = _
  rw [const_vtx, gσ_one]

lemma lamσ_zero (σ : (RM uA vP).obj (op ⦋n⦌)) :
    lamσ σ ≫ FunComplex.eval (G K d A) 0 = ProductCone.toPt _ ≫ ptW uA := by
  rw [lamσ, MapPathT.curry_eval]
  apply toFam_injective
  funext t B h
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun sc => ?_)
  obtain ⟨s, c⟩ := sc
  rw [toFam_comp_app, Gσ, toFam_ofFam, toFam_ptW]
  change (gσ σ t B h).app U ((((SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 0)).app U s, s), c) :
    (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) = _
  rw [const_vtx, gσ_zero]

/-- **The map `Φσ σ : Sⁿ₊ → H⁺(u, v)` of a simplex of `Map^R_{Q_d}(u, v)`.** -/
noncomputable def Φσ (σ : (RM uA vP).obj (op ⦋n⦌)) : SpU.{v} n ⟶ Hplus K d A P uA vP :=
  pbLift (fσ σ) (lamσ σ) (lamσ_one σ) (lamσ_zero σ)

end Plus

end SufComma

end StableAdams.SectionedFibrationClassification
