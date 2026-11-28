module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.InverseIntervalSystem
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.ForwardMap
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeFamilyExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The interval system of a map `Sⁿ₊ → H⁺(u, v)`: the laws

The interval maps `Ψm h` satisfy the negative-face, positive-face and identity laws of an interval system
on `Δ[n + 1] ⋆ K`: the positive quotient relations of `Sⁿ₊` and the cubical face equations of
`G_d(A)` are precisely the required composition equations, and the endpoint equations of `H⁺` give
the faces at `t_P`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin

/-! ### Coordinate lemmas -/

section CoordLemmas

variable {U : SimplexCategoryᵒᵖ} {n m : ℕ}

lemma ext0_erase {N : ℕ} {M : Finset (Fin (N + 1))} (c : (Cb.{v} M).obj U) {k : Fin (N + 1)} (hk : k ∈ M)
    (hc : cv c (crd k hk) = CubeNerve.cst 0 U) : ext0 ((resC (Finset.erase_subset k M)).app U c) = ext0 c := by
  funext k'
  by_cases e : k' = k
  · subst e
    rw [ext0_notMem _ (Finset.notMem_erase _ _), ext0_mem c hk, hc]
  · by_cases hk' : k' ∈ M
    · rw [ext0_mem _ (Finset.mem_erase.2 ⟨e, hk'⟩), ext0_mem c hk']; rfl
    · rw [ext0_notMem _ (fun h => hk' (Finset.mem_of_mem_erase h)), ext0_notMem c hk']

lemma ext0_filter {N : ℕ} {M : Finset (Fin (N + 1))} (p : Fin (N + 1) → Prop) [DecidablePred p] (c : (Cb.{v} M).obj U)
    {k : Fin (N + 1)} (hk : p k) : ext0 ((resC (Finset.filter_subset p M)).app U c) k = ext0 c k := by
  by_cases hk' : k ∈ M
  · rw [ext0_mem _ (Finset.mem_filter.2 ⟨hk', hk⟩), ext0_mem c hk']; rfl
  · rw [ext0_notMem _ (fun h => hk' (Finset.mem_of_mem_filter _ h)), ext0_notMem c hk']

lemma padv_congr (i : Fin (n + 1 + 1)) (γ γ' : Fin (n + 1 + 1 + m + 1) → (Δ[1] : SSet.{v}).obj U)
    (h : ∀ j : Fin n, i < j.succ.castSucc → γ (pv m j.succ.castSucc) = γ' (pv m j.succ.castSucc)) :
    padv i γ = padv i γ' := by
  funext j
  unfold padv
  split_ifs with h1
  · exact h j h1
  · rfl
  · rfl

/-- **The positive relation**: padding from `i` with coordinate `k > i` equal to `1` is related to
padding from `k`. -/
lemma nf_padv_rel (i k : Fin (n + 1 + 1)) (hik : i < k) (hk : k ≠ Fin.last _)
    (γ γ' : Fin (n + 1 + 1 + m + 1) → (Δ[1] : SSet.{v}).obj U) (h1 : γ (pv m k) = CubeNerve.cst 1 U)
    (hag : ∀ j : Fin n, k < j.succ.castSucc → γ (pv m j.succ.castSucc) = γ' (pv m j.succ.castSucc)) :
    nf lab (padv i γ) = nf lab (padv k γ') := by
  obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 hk
  have hk0 : k' ≠ 0 := by
    rintro rfl
    exact absurd hik (not_lt.2 (Fin.zero_le _))
  obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.2 hk0
  apply nf_eq_of_rel _ lab_ne_bot
  refine ⟨j₀, ?_, ?_, fun j hj => ?_⟩
  · change IsOne (if i < j₀.succ.castSucc then _ else _)
    rw [ite_eq_left hik, h1]; exact isOne_cst U
  · change IsOne (if j₀.succ.castSucc < j₀.succ.castSucc then _ else _)
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]; exact isOne_cst U
  · rw [lab_le_lab] at hj
    change (if i < j.succ.castSucc then _ else _) = (if j₀.succ.castSucc < j.succ.castSucc then _ else _)
    rcases hj.lt_or_eq with hj | rfl
    · have hj' : j₀.succ.castSucc < j.succ.castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff]; exact hj
      rw [ite_eq_left (lt_trans hik hj'), ite_eq_left hj']
      exact hag j hj'
    · rw [ite_eq_left hik, ite_eq_right (lt_irrefl _), ite_eq_left rfl, h1]

lemma eq_sv_of_last_lt {k : Fin (n + 1 + 1 + m + 1)} (h : pv m (Fin.last (n + 1)) < k) : ∃ w, k = sv (n + 1) w := by
  rcases vcases (m := m) k with ⟨i, rfl⟩ | ⟨w, rfl⟩
  · exact absurd (pv_lt_pv.1 h) (not_lt.2 (Fin.le_last _))
  · exact ⟨w, rfl⟩

end CoordLemmas

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {n : ℕ}

/-! ### The negative-face law -/

section Neg

variable (hh : SpU.{v} n ⟶ Hplus K d A P uA vP)

theorem Ψm_neg (a b : Fin (n + 1 + 1 + m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1))) (h : IAdm (LJ K n) a b M)
    (k : Fin (n + 1 + 1 + m + 1)) (hk : k ∈ M) (U : SimplexCategoryᵒᵖ) (c : (Cb.{v} M).obj U)
    (hc : cv c (crd k hk) = CubeNerve.cst 0 U) :
    (Ψm hh a b M h).app U c = (Ψm hh a b (M.erase k) (h.erase k)).app U ((resC (Finset.erase_subset k M)).app U c) := by
  have hE := ext0_erase c hk hc
  have hab : a < b := lt_trans (h.btw k hk).1 (h.btw k hk).2
  rcases vcases (m := m) b with ⟨i', rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨i, rfl, -⟩ := le_pv_iff hab.le
    have hi : i ≠ Fin.last _ := fun e => by
      subst e; exact absurd (pv_lt_pv.1 hab) (not_lt.2 (Fin.le_last _))
    by_cases hi' : i' = Fin.last _
    · subst hi'
      rw [Ψm_iP hh i hi, Ψm_iP hh i hi, hE]
    · rw [Ψm_init hh i i' hi hi', Ψm_init hh i i' hi hi']
  · rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · by_cases hi : i = Fin.last _
      · subst hi
        rw [Ψm_Ps, Ψm_Ps]
        obtain ⟨w, rfl⟩ := eq_sv_of_last_lt (h.btw k hk).1
        have hw : w ∈ sfP M := mem_sfP.2 hk
        rw [(vP.2.1 t (sfP M) (Adm.ofJoin h) w hw U (pt0 U) (rdS.app U c) hc)]
        exact eqToHom_app_congr _ _ (fam_congr vP.1 t (sfP_erase_sv _ _).symm _ _ _ _ _ fun j _ _ => rfl)
      · rw [Ψm_is hh i hi, Ψm_is hh i hi]
        refine eqToHom_app_congr _ _ ?_
        rcases vcases (m := m) k with ⟨i₀, rfl⟩ | ⟨w, rfl⟩
        · rw [hE]
          exact fam_congr _ t (sfP_erase_pv _ _).symm _ _ _ _ _ fun j _ _ => rfl
        · have hw : w ∈ sfP M := mem_sfP.2 hk
          refine ((isCone_toFam (Gh hh)).1 t (sfP M) (Adm.ofJoin h) w hw U _ (rdS.app U c) hc).trans ?_
          rw [hE]
          exact fam_congr _ t (sfP_erase_sv _ _).symm _ _ _ _ _ fun j _ _ => rfl
    · rw [Ψm_ss, Ψm_ss]
      obtain ⟨w, rfl, -⟩ := sv_le_iff (h.btw k hk).1.le
      refine eqToHom_app_congr _ _ ?_
      rw [Iv_neg (L := K) (v := d) s t (sfP M) (IAdm.ofSufJ h) w (mem_sfP.2 hk) (rdS.app U c) hc]
      exact Iv_congr (sfP_erase_sv _ _).symm _ _ _ _ fun j _ _ => rfl

end Neg

/-! ### The positive-face law -/

section Pos

variable (hh : SpU.{v} n ⟶ Hplus K d A P uA vP)

lemma fam_congr2 {Y : SSet.{v}} {X : O} (g : Fam K d X Y) (t : Fin (m + 1)) {B B' : Finset (Fin (m + 1))}
    (hB : B = B') (h : Adm K t B) (h' : Adm K t B') {U : SimplexCategoryᵒᵖ} {y y' : Y.obj U} (hy : y = y')
    (c : (Cb.{v} B).obj U) (c' : (Cb.{v} B').obj U) (hc : ∀ k (hk : k ∈ B) (hk' : k ∈ B'), cv c (crd k hk) = cv c' (crd k hk')) :
    (g t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) = (g t B' h').app U ((y', c') : (Y ⊗ Cb.{v} B' : SSet.{v}).obj U) := by
  subst hy; exact fam_congr g t hB h h' y c c' hc

lemma eComp_tr2 {X Y Z X' Y' Z' : O} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {U : SimplexCategoryᵒᵖ}
    (f : (EnrichedCategory.Hom (V := SSet.{v}) X Y).obj U) (g : (EnrichedCategory.Hom (V := SSet.{v}) Y Z).obj U)
    (x : (EnrichedCategory.Hom (V := SSet.{v}) X Z).obj U) (hx : x = (eComp SSet.{v} X Y Z).app U (f, g)) :
    (eqToHom (homEq hX hZ)).app U x =
      (eComp SSet.{v} X' Y' Z').app U ((eqToHom (homEq hX hY)).app U f, (eqToHom (homEq hY hZ)).app U g) := by
  subst hx hX hY hZ; rfl

lemma eComp_id_tr {A' X Y Z : O} (e₁ : A' = X) (e₂ : A' = Y) {Y₀ Z₀ : O} (eY₀ : Y₀ = Y) (eZ₀ : Z₀ = Z)
    {U : SimplexCategoryᵒᵖ} (g : (EnrichedCategory.Hom (V := SSet.{v}) Y₀ Z₀).obj U) :
    (eqToHom (homEq (eY₀.trans (e₂.symm.trans e₁)) eZ₀)).app U g =
      (eComp SSet.{v} X Y Z).app U ((eqToHom (homEq e₁ e₂)).app U ((eId SSet.{v} A').app U PUnit.unit),
        (eqToHom (homEq eY₀ eZ₀)).app U g) := by
  subst e₁ e₂ eY₀ eZ₀
  rw [eComp_eqId rfl rfl]
  exact (eqToHom_app_trans _ _ _).symm

theorem Ψm_pos (a b : Fin (n + 1 + 1 + m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1))) (h : IAdm (LJ K n) a b M)
    (k : Fin (n + 1 + 1 + m + 1)) (hk : k ∈ M) (U : SimplexCategoryᵒᵖ) (c : (Cb.{v} M).obj U)
    (hc : cv c (crd k hk) = CubeNerve.cst 1 U) :
    (Ψm hh a b M h).app U c = (eComp SSet.{v} _ _ _).app U
      ((Ψm hh a k _ (h.pre hk)).app U ((resC (Finset.filter_subset _ M)).app U c),
        (Ψm hh k b _ (h.suf hk)).app U ((resC (Finset.filter_subset _ M)).app U c)) := by
  have hak := (h.btw k hk).1
  have hkb := (h.btw k hk).2
  have hck : ext0 c k = CubeNerve.cst 1 U := by rw [ext0_mem c hk, hc]
  rcases vcases (m := m) b with ⟨i', rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨k', rfl, -⟩ := le_pv_iff hkb.le
    obtain ⟨i, rfl, -⟩ := le_pv_iff hak.le
    have hk' : k' ≠ Fin.last _ := fun e => by
      subst e; exact absurd (pv_lt_pv.1 hkb) (not_lt.2 (Fin.le_last _))
    have hi : i ≠ Fin.last _ := fun e => by
      subst e; exact absurd (pv_lt_pv.1 hak) (not_lt.2 (Fin.le_last _))
    rw [Ψm_init hh i k' hi hk']
    by_cases hi' : i' = Fin.last _
    · subst hi'
      rw [Ψm_iP hh i hi, Ψm_iP hh k' hk']
      refine (eqToHom_app_congr _ _ ?_).trans (eComp_id_tr (Xc_pv hi).symm (Xc_pv hk').symm (Xc_pv hk').symm
        Xc_P.symm _)
      congr 1
      exact nf_padv_rel i k' (pv_lt_pv.1 hak) hk' _ _ hck fun j hj => (ext0_filter _ c (pv_lt_pv.2 hj)).symm
    · rw [Ψm_init hh i i' hi hi', Ψm_init hh k' i' hk' hi']
      exact (eqToHom_app_congr _ _ rfl).trans (eComp_id_tr (Xc_pv hi).symm (Xc_pv hk').symm (Xc_pv hk').symm
        (Xc_pv hi').symm _)
  · rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · by_cases hi : i = Fin.last _
      · subst hi
        obtain ⟨w, rfl⟩ := eq_sv_of_last_lt hak
        rw [Ψm_Ps, Ψm_Ps, Ψm_ss]
        have hw : w ∈ sfP M := mem_sfP.2 hk
        refine eComp_tr2 Xc_P.symm (Xc_sv w (Adm.ofJoin (h.pre hk)).vert).symm (Xc_sv t (Adm.ofJoin h).vert).symm
          _ _ _ ?_
        rw [vP.2.2 t (sfP M) (Adm.ofJoin h) w hw U (pt0 U) (rdS.app U c) hc]
        congr 2
        · exact fam_congr _ w (sfP_filter_lt_sv _ _).symm _ _ _ _ _ fun j _ _ => rfl
        · exact Iv_congr (sfP_filter_gt_sv _ _).symm _ _ _ _ fun j _ _ => rfl
      · rw [Ψm_is hh i hi]
        rcases vcases (m := m) k with ⟨k', rfl⟩ | ⟨w, rfl⟩
        · by_cases hk' : k' = Fin.last _
          · subst hk'
            rw [Ψm_iP hh i hi, Ψm_Ps]
            refine eComp_tr2 (Xc_pv hi).symm Xc_P.symm (Xc_sv t (Adm.ofJoin h).vert).symm _ _ _ ?_
            rw [hck]
            refine (gh_one hh t _ _ _ _).trans ?_
            congr 2
            · congr 2
              exact padv_congr i _ _ fun j hj =>
                (ext0_filter (· < pv m (Fin.last (n + 1))) c (pv_lt_pv.2 (Fin.castSucc_lt_last _))).symm
            · exact fam_congr _ t (sfP_filter_gt_pv _ _).symm _ _ _ _ _ fun j _ _ => rfl
          · rw [Ψm_init hh i k' hi hk', Ψm_is hh k' hk']
            refine (eqToHom_app_congr _ _ ?_).trans (eComp_id_tr (Xc_pv hi).symm (Xc_pv hk').symm (Xc_pv hk').symm
              (Xc_sv t (Adm.ofJoin h).vert).symm _)
            refine fam_congr2 _ t (sfP_filter_gt_pv _ _).symm _ _ ?_ _ _ fun j _ _ => rfl
            refine Prod.ext ?_ ?_
            · exact (ext0_filter _ c (pv_lt_pv.2 (lt_of_le_of_ne (Fin.le_last _) hk'))).symm
            · exact nf_padv_rel i k' (pv_lt_pv.1 hak) hk' _ _ hck fun j hj => (ext0_filter _ c (pv_lt_pv.2 hj)).symm
        · rw [Ψm_is hh i hi, Ψm_ss]
          have hw : w ∈ sfP M := mem_sfP.2 hk
          refine eComp_tr2 (Xc_pv hi).symm (Xc_sv w (Adm.ofJoin (h.pre hk)).vert).symm
            (Xc_sv t (Adm.ofJoin h).vert).symm _ _ _ ?_
          refine ((isCone_toFam (Gh hh)).2 t (sfP M) (Adm.ofJoin h) w hw U _ (rdS.app U c) hc).trans ?_
          congr 2
          · refine fam_congr2 _ w (sfP_filter_lt_sv _ _).symm _ _ ?_ _ _ fun j _ _ => rfl
            refine Prod.ext ?_ ?_
            · exact (ext0_filter (· < sv (n + 1) w) c (pv_lt_sv _ _)).symm
            · exact congrArg (nf lab) (padv_congr i _ _ fun j _ => (ext0_filter (· < sv (n + 1) w) c (pv_lt_sv _ _)).symm)
          · exact Iv_congr (sfP_filter_gt_sv _ _).symm _ _ _ _ fun j _ _ => rfl
    · obtain ⟨w, rfl, -⟩ := sv_le_iff hak.le
      rw [Ψm_ss, Ψm_ss, Ψm_ss]
      refine eComp_tr2 (Xc_sv s (IAdm.ofSufJ h).va).symm (Xc_sv w (IAdm.ofSufJ (h.suf hk)).va).symm
        (Xc_sv t (IAdm.ofSufJ h).vb).symm _ _ _ ?_
      rw [Iv_pos (L := K) (v := d) s t (sfP M) (IAdm.ofSufJ h) w (mem_sfP.2 hk) (rdS.app U c) hc]
      congr 2
      · exact Iv_congr (sfP_filter_lt_sv _ _).symm _ _ _ _ fun j _ _ => rfl
      · exact Iv_congr (sfP_filter_gt_sv _ _).symm _ _ _ _ fun j _ _ => rfl

end Pos

/-! ### The identity law and the interval system -/

section Self

variable (hh : SpU.{v} n ⟶ Hplus K d A P uA vP)

theorem Ψm_self (a : Fin (n + 1 + 1 + m + 1)) (h : IAdm (LJ K n) a a ∅) :
    Ψm hh a a ∅ h = toUnit _ ≫ eId SSet.{v} (Xc K d A P n a) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun c => ?_)
  change _ = (eId SSet.{v} (Xc K d A P n a)).app U PUnit.unit
  rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨s, rfl⟩
  · by_cases hi : i = Fin.last _
    · subst hi
      rw [Ψm_PP]
      exact eId_eqToHom_app (Xc_P (K := K) (d := d) (A := A) (P := P) (n := n) (m := m)).symm
        (Xc_P (K := K) (d := d) (A := A) (P := P) (n := n) (m := m)).symm U
    · rw [Ψm_init hh i i hi hi]
      exact eId_eqToHom_app (Xc_pv hi).symm (Xc_pv hi).symm U
  · rw [Ψm_ss]
    have := (ISys.ofMap d).Φ_self' s _ (IAdm.ofSufJ h) (rdS.app U c)
    erw [this]
    exact eId_eqToHom_app (Xc_sv s (IAdm.ofSufJ h).va).symm (Xc_sv s (IAdm.ofSufJ h).va).symm U

/-- **The interval system of `h : Sⁿ₊ → H⁺(u, v)`.** -/
noncomputable def ΨS : ISys O (LJ K n) where
  X a _ := Xc K d A P n a
  Φ := Ψm hh
  neg := Ψm_neg hh
  pos := Ψm_pos hh
  self := Ψm_self hh

lemma ΨS_Φ : (ΨS hh).Φ = Ψm hh := rfl

/-- **The map `Δ[n + 1] ⋆ K → N_hc C` of `h : Sⁿ₊ → H⁺(u, v)`.** -/
noncomputable def Ψmap : (LJ K n : SSet.{max u v}) ⟶ hcNerve.{v, u} O := (ΨS hh).toMap

lemma ob_Ψmap (a : Fin (n + 1 + 1 + m + 1)) (ha : stdSimplex.face {a} ≤ LJ K n) :
    ob (LJ K n) (Ψmap hh) a ha = Xc K d A P n a := rfl

lemma Iv_Ψmap (a b M) (h : IAdm (LJ K n) a b M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Iv (LJ K n) (Ψmap hh) a b M h).app U c = (Ψm hh a b M h).app U c := ISys.Iv_toMap _ a b M h c

end Self

end SufComma

end StableAdams.SectionedFibrationClassification
