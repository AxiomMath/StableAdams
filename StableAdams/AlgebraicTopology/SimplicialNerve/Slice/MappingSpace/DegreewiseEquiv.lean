module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.InverseMap
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.ForwardMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two constructions are inverse

`Φσ (Ψσ h) = h` (the interval data of the built simplex are those of `h`) and `Ψσ (Φσ σ) = σ`
(a simplex is determined by its interval maps, `maps_ext`; the shorter mixed intervals are recovered by
setting the required initial coordinate to one, and omitted vertices by setting coordinates to zero).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin MappingSpace

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {n : ℕ}

lemma padv0_gc {U : SimplexCategoryᵒᵖ} (z : (cube.{v} n).obj U) (a : (Δ[1] : SSet.{v}).obj U)
    (w : Fin (m + 1) → (Δ[1] : SSet.{v}).obj U) (M : Finset (Fin (n + 1 + 1 + m + 1)))
    (hM : ∀ j : Fin n, pv m j.succ.castSucc ∈ M) : padv 0 (ext0 (gc (glo (zp z a) w) M)) = z := by
  funext j
  unfold padv
  rw [ite_eq_left (Fin.pos_iff_ne_zero.2 (succ_castSucc_ne_zero j)), ext0_mem _ (hM j)]
  change glo (zp z a) w (pv m j.succ.castSucc) = z j
  rw [glo_pv, zp_pos]

lemma prefix_mem_Mp (j : Fin n) : pv m j.succ.castSucc ∈ Mp n m :=
  mem_Mp.2 ⟨pv_lt_pv.2 (Fin.pos_iff_ne_zero.2 (succ_castSucc_ne_zero j)), pv_lt_pv.2 (Fin.castSucc_lt_last _)⟩

lemma Sσ_Ψσ_app (hh : SpU.{v} n ⟶ Hplus K d A P uA vP) (a b M h) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    ((Sσ (Ψσ hh)).Φ a b M h).app U c = (Ψm hh a b M h).app U c := by
  rw [Sσ_Φ_app]
  exact (eqToHom_app_id _ _).trans (Iv_Ψmap hh a b M h c)

/-! ### `Φσ ∘ Ψσ = id` -/

theorem fσ_Ψσ (hh : SpU.{v} n ⟶ Hplus K d A P uA vP) : fσ (Ψσ hh) = fh hh := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_)
  rw [fσ_app, ΓF_app, Sσ_Ψσ_app, Ψm_iP hh 0 zero_ne_last'', padv0_gc _ _ _ _ prefix_mem_Mp]
  refine (eqToHom_app_trans _ _ _).trans ((eqToHom_app_id _ _).trans ?_)
  exact congrArg _ (nf_rep lab lab_ne_bot lab_surj (s : Flag (Lb.{v} n) U.unop.len))

lemma gσ_Ψσ (hh : SpU.{v} n ⟶ Hplus K d A P uA vP) : gσ (Ψσ hh) = gh hh := by
  funext t B hB
  refine descNF_ext fun U a z c => ?_
  rw [gσ_nf, ΓG_app, Sσ_Ψσ_app, Ψm_is hh 0 zero_ne_last'']
  refine (eqToHom_app_trans _ _ _).trans ((eqToHom_app_id _ _).trans ?_)
  refine fam_congr2 _ t (sfP_Mg B) _ hB ?_ _ _ fun j hj hj' => ?_
  · refine Prod.ext ?_ ?_
    · change ext0 _ _ = a
      rw [ext0_mem _ (pv_last_mem_Mg B)]
      change glo (zp z a) (wext c) (pv m (Fin.last (n + 1))) = a
      rw [glo_pv, zp_last]
    · change nf lab _ = nf lab z
      rw [padv0_gc _ _ _ _ fun j => pv_mem_Mg (succ_castSucc_ne_zero j)]
  · change glo (zp z a) (wext c) (sv (n + 1) j) = _
    rw [glo_sv, wext_mem c hj']

/-- **`Φσ ∘ Ψσ = id`.** -/
theorem Φσ_Ψσ (hh : SpU.{v} n ⟶ Hplus K d A P uA vP) : Φσ (Ψσ hh) = hh := by
  refine pb_hom_ext ?_ ?_
  · rw [Φσ, pbLift_πV, fσ_Ψσ]; rfl
  · rw [Φσ, pbLift_πL, lamσ, ← curry_Gh, Gσ]
    congr 1
    rw [← ofFam_toFam (Gh hh)]
    congr 1
    exact gσ_Ψσ hh

/-! ### `Ψσ ∘ Φσ = id` -/

lemma fh_Φσ (σ : (RM uA vP).obj (op ⦋n⦌)) : fh (Φσ σ) = fσ σ := pbLift_πV _ _ _ _

lemma gh_Φσ (σ : (RM uA vP).obj (op ⦋n⦌)) : gh (Φσ σ) = gσ σ := by
  rw [gh, Gh, Φσ, pbLift_πL, lamσ, PW.uncurry_curry, Gσ, toFam_ofFam]

/-- **Intervals from `0` read from a later initial vertex**: set the coordinate `i` to one (forget the
earlier ones) and the omitted coordinates to zero. -/
theorem Sσ_from0 (σ : (RM uA vP).obj (op ⦋n⦌)) (i : Fin (n + 1 + 1)) (hi : i ≠ Fin.last _)
    (b : Fin (n + 1 + 1 + m + 1)) (M₀ M : Finset (Fin (n + 1 + 1 + m + 1))) (h₀ : IAdm (LJ K n) (pv m 0) b M₀)
    (h : IAdm (LJ K n) (pv m i) b M) (hsub : M ⊆ M₀) (hi₀ : i ≠ 0 → pv m i ∈ M₀) {U : SimplexCategoryᵒᵖ}
    (γ : Fin (n + 1 + 1 + m + 1) → (Δ[1] : SSet.{v}).obj U) (c : (Cb.{v} M).obj U)
    (hγi : i ≠ 0 → γ (pv m i) = CubeNerve.cst 1 U)
    (hγM : ∀ k (hk : k ∈ M), γ k = cv c (crd k hk))
    (hγ0 : ∀ k ∈ M₀, pv m i < k → k ∉ M → γ k = CubeNerve.cst 0 U) :
    ((Sσ σ).Φ _ _ M₀ h₀).app U (gc γ M₀) =
      (eqToHom (homEq ((Xc_pv hi).trans (Xc_zero (K := K) (d := d) (P := P) (n := n)).symm) rfl)).app U
        (((Sσ σ).Φ _ _ M h).app U c) := by
  by_cases hi0 : i = 0
  · subst hi0
    refine ((Sσ σ).Φ_zeros _ _ M₀ M hsub h₀ h _ c (fun k hk hk' => hγM k hk') fun k hk hk' => ?_).trans
      (eqToHom_app_id _ _).symm
    exact hγ0 k hk (h₀.btw k hk).1 hk'
  · have hlast : i ≠ Fin.last _ := hi
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hlast
    have hi'0 : i' ≠ 0 := fun e => hi0 (by rw [e]; rfl)
    obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.2 hi'0
    rw [Sσ_drop σ j₀ b M₀ h₀ (hi₀ hi0) (gc γ M₀) (hγi hi0)]
    refine eqToHom_app_congr _ _ ((Sσ σ).Φ_zeros _ _ _ M (fun k hk => Finset.mem_filter.2 ⟨hsub hk, (h.btw k hk).1⟩)
      _ h _ c (fun k hk hk' => hγM k hk') fun k hk hk' => ?_)
    exact hγ0 k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2 hk'

/-- **The interval maps of `Φσ σ` are those of `σ`.** -/
theorem Ψm_Φσ (σ : (RM uA vP).obj (op ⦋n⦌)) (a b : Fin (n + 1 + 1 + m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1)))
    (h : IAdm (LJ K n) a b M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Ψm (Φσ σ) a b M h).app U c = ((Sσ σ).Φ a b M h).app U c := by
  rcases vcases (m := m) b with ⟨i', rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨i, rfl, -⟩ := le_pv_iff h.le
    by_cases hi' : i' = Fin.last _
    · subst hi'
      by_cases hi : i = Fin.last _
      · subst hi
        obtain rfl := IAdm.empty_of_eq h rfl
        rw [Ψm_PP, (Sσ σ).Φ_self']
        exact eId_eqToHom_app (Xc_P (K := K) (d := d) (A := A) (P := P) (n := n) (m := m)).symm
          (Xc_P (K := K) (d := d) (A := A) (P := P) (n := n) (m := m)).symm U
      · rw [Ψm_iP _ i hi, fh_Φσ, fσ_nf, ΓF_app,
          Sσ_from0 σ i hi _ (Mp n m) M iadm_Mp h (fun k hk => mem_Mp.2 ⟨lt_of_le_of_lt (pv_le_pv.2 (Fin.zero_le _))
            (h.btw k hk).1, (h.btw k hk).2⟩)
            (fun hi0 => mem_Mp.2 ⟨pv_lt_pv.2 (Fin.pos_iff_ne_zero.2 hi0), pv_lt_pv.2 (lt_of_le_of_ne (Fin.le_last _) hi)⟩)
            _ c ?_ ?_ ?_]
        · refine (eqToHom_app_trans _ _ _).trans ((eqToHom_app_trans _ _ _).trans (eqToHom_app_id _ _))
        · intro hi0
          obtain ⟨i₁, rfl⟩ := Fin.exists_castSucc_eq.2 hi
          obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.2 (fun e : i₁ = 0 => hi0 (by rw [e]; rfl))
          change glo _ _ (pv m j₀.succ.castSucc) = _
          rw [glo_pv, zp_pos]
          unfold padv
          rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
        · intro k hk
          obtain ⟨i₂, rfl, -⟩ := le_pv_iff (h.btw k hk).2.le
          have hlt := pv_lt_pv.1 (h.btw _ hk).1
          have hl := pv_lt_pv.1 (h.btw _ hk).2
          obtain ⟨i₃, rfl⟩ := Fin.exists_castSucc_eq.2 hl.ne
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun e : i₃ = 0 => absurd hlt (by rw [e]; exact not_lt.2 (Fin.zero_le _)))
          change glo _ _ (pv m j.succ.castSucc) = _
          rw [glo_pv, zp_pos]
          unfold padv
          rw [ite_eq_left hlt, ext0_mem c hk]
        · intro k hk hik hkM
          obtain ⟨h0, hl⟩ := mem_Mp.1 hk
          obtain ⟨i₂, rfl, -⟩ := le_pv_iff hl.le
          obtain ⟨i₃, rfl⟩ := Fin.exists_castSucc_eq.2 (pv_lt_pv.1 hl).ne
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun e : i₃ = 0 => absurd h0 (by rw [e]; exact lt_irrefl _))
          change glo _ _ (pv m j.succ.castSucc) = _
          rw [glo_pv, zp_pos]
          unfold padv
          rw [ite_eq_left (pv_lt_pv.1 hik), ext0_notMem c hkM]
    · have hi : i ≠ Fin.last _ := fun e => by
        subst e; exact hi' (le_antisymm (Fin.le_last _) (pv_le_pv.1 h.le))
      rw [Ψm_init _ i i' hi hi', Sσ_init σ i i' hi hi']
  · rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · by_cases hi : i = Fin.last _
      · subst hi
        rw [Ψm_Ps, Sσ_last]
      · rw [Ψm_is _ i hi, gh_Φσ]
        refine (congrArg _ (gσ_nf σ t _ _ _ _ _)).trans ?_
        rw [ΓG_app, Sσ_from0 σ i hi _ (Mg n (sfP M)) M (iadm_Mg (Adm.ofJoin h)) h
          (fun k hk => mem_Mg.2 ⟨lt_of_le_of_lt (pv_le_pv.2 (Fin.zero_le _)) (h.btw k hk).1,
            fun j e => mem_sfP.2 (e ▸ hk)⟩) (fun hi0 => pv_mem_Mg hi0) _ c ?_ ?_ ?_]
        · exact (eqToHom_app_trans _ _ _).trans ((eqToHom_app_trans _ _ _).trans (eqToHom_app_id _ _))
        · intro hi0
          obtain ⟨i₁, rfl⟩ := Fin.exists_castSucc_eq.2 hi
          obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.2 (fun e : i₁ = 0 => hi0 (by rw [e]; rfl))
          change glo _ _ (pv m j₀.succ.castSucc) = _
          rw [glo_pv, zp_pos]
          unfold padv
          rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
        · intro k hk
          rcases vcases (m := m) k with ⟨i₂, rfl⟩ | ⟨j, rfl⟩
          · have hlt := pv_lt_pv.1 (h.btw _ hk).1
            change glo _ _ (pv m i₂) = _
            rw [glo_pv]
            by_cases hl : i₂ = Fin.last _
            · subst hl; rw [zp_last, ext0_mem c hk]
            · obtain ⟨i₃, rfl⟩ := Fin.exists_castSucc_eq.2 hl
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2
                (fun e : i₃ = 0 => absurd hlt (by rw [e]; exact not_lt.2 (Fin.zero_le _)))
              rw [zp_pos]
              unfold padv
              rw [ite_eq_left hlt, ext0_mem c hk]
          · change glo _ _ (sv (n + 1) j) = _
            rw [glo_sv, wext_mem _ (mem_sfP.2 hk)]
            rfl
        · intro k hk hik hkM
          rcases vcases (m := m) k with ⟨i₂, rfl⟩ | ⟨j, rfl⟩
          · change glo _ _ (pv m i₂) = _
            rw [glo_pv]
            by_cases hl : i₂ = Fin.last _
            · subst hl; rw [zp_last, ext0_notMem c hkM]
            · obtain ⟨i₃, rfl⟩ := Fin.exists_castSucc_eq.2 hl
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2
                (fun e : i₃ = 0 => absurd (pv_lt_pv.1 hik) (by rw [e]; exact not_lt.2 (Fin.zero_le _)))
              rw [zp_pos]
              unfold padv
              rw [ite_eq_left (pv_lt_pv.1 hik), ext0_notMem c hkM]
          · exact absurd (mem_sfP.1 ((mem_Mg.1 hk).2 j rfl)) hkM
    · rw [Ψm_ss, Sσ_suf]

/-- **`Ψσ ∘ Φσ = id`.** -/
theorem Ψσ_Φσ (σ : (RM uA vP).obj (op ⦋n⦌)) : Ψσ (Φσ σ) = σ := by
  apply Subtype.ext
  apply Subtype.ext
  change Ψmap (Φσ σ) = φσ σ
  refine maps_ext (fun a ha => (ob_σ σ a ha).symm) fun a b M h U c => ?_
  rw [Iv_Ψmap, Ψm_Φσ, Sσ_Φ_app]
  exact (eqToHom_app_trans _ _ _).trans (eqToHom_app_id _ _)

variable (uA vP) in
/-- **The degreewise identification** `Map^R_{Q_d}(u, v)_n ≃ Hom(Sⁿ₊, H⁺(u, v))`. -/
noncomputable def rmEquiv (U : SimplexCategoryᵒᵖ) :
    (RM uA vP).obj U ≃ (RS.{v, u} (Hplus K d A P uA vP)).obj U where
  toFun σ := ULift.up (Φσ (n := U.unop.len) σ)
  invFun g := Ψσ (n := U.unop.len) g.down
  left_inv σ := Ψσ_Φσ (n := U.unop.len) σ
  right_inv g := ULift.ext (Φσ_Ψσ (n := U.unop.len) g.down)

end SufComma

end StableAdams.SectionedFibrationClassification
