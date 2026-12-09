module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.Simplex
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.IntervalMapsPullback
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The interval maps of a simplex of `Map^R_{Q_d}(u, v)`

For an `n`-simplex `σ` of `Map^R_{Q_d}(u, v)` with interval system `Sσ σ` (canonical objects):
* intervals inside the initial block `Δ[n]` are identities (`Sσ_init`);
* intervals from the initial block to a suffix vertex avoiding `n + 1` are the families of `u`
  (`Sσ_cone`);
* intervals from `n + 1` to a suffix vertex are the families of `v` (`Sσ_last`);
* suffix intervals are those of `d` (`Sσ_suf`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone OrdJoin MappingSpace

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-! ### Transport helpers -/

lemma eqToHom_app_chain {P Q R : SSet.{v}} (p : P = R) (q : Q = R) (r : P = Q) {U : SimplexCategoryᵒᵖ}
    (x : P.obj U) (y : Q.obj U) (h : (eqToHom r).app U x = y) : (eqToHom p).app U x = (eqToHom q).app U y := by
  subst r p; exact h ▸ rfl

lemma eqToHom_app_symm' {P Q : SSet.{v}} (p : P = Q) {U : SimplexCategoryᵒᵖ} (x : P.obj U) (y : Q.obj U)
    (h : (eqToHom p).app U x = y) : x = (eqToHom p.symm).app U y := by
  subst p; exact h

section Iv

variable {N : ℕ} {L : (Δ[N] : SSet.{max u v}).Subcomplex}

/-- Interval maps of equal maps. -/
lemma Iv_map_congr {v₁ v₂ : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O} (hv : v₁ = v₂) (a b M) (h : IAdm L a b M)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Iv L v₁ a b M h).app U c =
      (eqToHom (homEq (ob_map_congr hv a h.va).symm (ob_map_congr hv b h.vb).symm)).app U ((Iv L v₂ a b M h).app U c) := by
  subst hv; rfl

/-- Interval maps with transported endpoints. -/
lemma Iv_ends (v : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O) {a b a' b' : Fin (N + 1)} (ha : a = a') (hb : b = b') (M)
    (h : IAdm L a b M) (h' : IAdm L a' b' M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Iv L v a b M h).app U c =
      (eqToHom (homEq (ob_congr ha h.va h'.va).symm (ob_congr hb h.vb h'.vb).symm)).app U ((Iv L v a' b' M h').app U c) := by
  subst ha hb; rfl

end Iv

/-- **Interval maps along an injective operator.** -/
theorem Iv_pull_inj {N N' : ℕ} {L : (Δ[N] : SSet.{max u v}).Subcomplex} {L' : (Δ[N'] : SSet.{max u v}).Subcomplex}
    {φ : ⦋N'⦌ ⟶ ⦋N⦌} {F : (L' : SSet.{max u v}) ⟶ (L : SSet.{max u v})}
    (hF : F ≫ L.ι = L'.ι ≫ SSet.stdSimplex.map φ) (hφ : StrictMono φ.toOrderHom)
    (v : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (a b : Fin (N' + 1)) (M' : Finset (Fin (N' + 1)))
    (h' : IAdm L' a b M') (M : Finset (Fin (N + 1))) (hM : M = M'.image φ.toOrderHom)
    (h : IAdm L (φ.toOrderHom a) (φ.toOrderHom b) M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U)
    (c' : (Cb.{v} M').obj U) (hc : ∀ s (hs : s ∈ M') (hs' : φ.toOrderHom s ∈ M), cv c' (crd s hs) = cv c (crd _ hs')) :
    (Iv L' (F ≫ v) a b M' h').app U c' =
      (eqToHom (homEq (ob_pullF hF v a h'.va).symm (ob_pullF hF v b h'.vb).symm)).app U
        ((Iv L v (φ.toOrderHom a) (φ.toOrderHom b) M h).app U c) := by
  refine Iv_pull hF v a b M' h' M h (fun k => ?_) c' c (fun k hk t => ?_)
  · rw [hM, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, hφ (h'.btw s hs).1, hφ (h'.btw s hs).2⟩
    · rintro ⟨⟨s, hs, rfl⟩, -⟩
      exact ⟨s, hs, rfl⟩
  · have hk' := hk
    rw [hM, Finset.mem_image] at hk'
    obtain ⟨s, hs, rfl⟩ := hk'
    constructor
    · intro h1
      exact ⟨s, hs, rfl, by rw [hc s hs hk]; exact h1⟩
    · rintro ⟨s', hs', e, h1⟩
      obtain rfl := hφ.injective e
      rw [hc s' hs' hk] at h1
      exact h1

/-! ### The suffix intervals -/

section JoinU

universe w

variable {m : ℕ} {K : (Δ[m] : SSet.{w}).Subcomplex}

lemma IAdm.ofSufJ {r : ℕ} {s t : Fin (m + 1)} {M : Finset (Fin (r + 1 + m + 1))}
    (h : IAdm (join (⊤ : (Δ[r] : SSet.{w}).Subcomplex) K) (sv r s) (sv r t) M) : IAdm K s t (sfP M) where
  le := sv_le_sv.1 h.le
  btw j hj := ⟨sv_lt_sv.1 (h.btw _ (mem_sfP.1 hj)).1, sv_lt_sv.1 (h.btw _ (mem_sfP.1 hj)).2⟩
  face := by
    have := face_of_face_join' h.face
    rwa [sfP_insert_sv, sfP_insert_sv] at this

end JoinU

variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {n : ℕ}

/-- Suffix coordinates of a cube point in join coordinates. -/
def rdS {r : ℕ} {M : Finset (Fin (r + 1 + m + 1))} : Cb.{v} M ⟶ Cb.{v} (sfP M) :=
  reindex (fun j : Crd.{v} (sfP M) => crd (sv r j.1.down) (mem_sfP.1 j.2))

lemma cv_rdS {r : ℕ} {M : Finset (Fin (r + 1 + m + 1))} {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (j : Fin (m + 1))
    (hj : j ∈ sfP M) : cv (rdS.app U c) (crd j hj) = cv c (crd (sv r j) (mem_sfP.1 hj)) := rfl

lemma sufP_strictMono (r : ℕ) : StrictMono (sufHom (m := m) r).toOrderHom := fun _ _ h => sv_lt_sv.2 h

lemma image_sfP_of_ge {r : ℕ} {s t : Fin (m + 1)} {M : Finset (Fin (r + 1 + m + 1))}
    (h : ∀ k ∈ M, sv r s < k ∧ k < sv r t) : M = (sfP M).image (sufHom (m := m) r).toOrderHom := by
  ext k
  rw [Finset.mem_image]
  constructor
  · intro hk
    obtain ⟨j, rfl, -⟩ := sv_le_iff (h k hk).1.le
    exact ⟨j, mem_sfP.2 hk, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact mem_sfP.1 hj

/-- **Suffix intervals of a simplex of `Map^R` are those of `d`.** -/
theorem Sσ_suf (σ : (RM uA vP).obj (op ⦋n⦌)) (s t : Fin (m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1)))
    (h : IAdm (LJ K n) (sv (n + 1) s) (sv (n + 1) t) M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    ((Sσ σ).Φ _ _ M h).app U c = (eqToHom (homEq (Xc_sv s (IAdm.ofSufJ h).va).symm (Xc_sv t (IAdm.ofSufJ h).vb).symm)).app U
      ((Iv K d s t (sfP M) (IAdm.ofSufJ h)).app U (rdS.app U c)) := by
  have h1 := Iv_pull_inj (sufIncl_ι ⊤ K) (sufP_strictMono (n + 1)) (φσ σ) s t (sfP M) (IAdm.ofSufJ h) M
    (image_sfP_of_ge h.btw) h c (rdS.app U c) (fun j hj hj' => rfl)
  have h2 := Iv_map_congr (φσ_suf σ) s t (sfP M) (IAdm.ofSufJ h) (rdS.app U c)
  rw [Sσ_Φ_app]
  symm
  refine eqToHom_app_chain _ _ ?_ _ _ ?_
  · exact homEq ((ob_map_congr (φσ_suf σ) s _).symm.trans (ob_pullF (sufIncl_ι ⊤ K) (φσ σ) s _))
      ((ob_map_congr (φσ_suf σ) t _).symm.trans (ob_pullF (sufIncl_ι ⊤ K) (φσ σ) t _))
  · rw [eqToHom_app_symm' _ _ _ h2.symm, h1, eqToHom_app_trans, eqToHom_app_trans]
    rfl

/-! ### Intervals avoiding the vertex `n + 1` -/

lemma eqToHom_app_bridge {P Q R S : SSet.{v}} (p : P = S) (q : Q = S) (r₁ : R = P) (r₂ : R = Q) {U : SimplexCategoryᵒᵖ}
    (X : R.obj U) (a : P.obj U) (b : Q.obj U) (ha : a = (eqToHom r₁).app U X) (hb : b = (eqToHom r₂).app U X) :
    (eqToHom p).app U a = (eqToHom q).app U b := by
  subst ha hb r₁ r₂; rfl

section JoinU2

universe w

variable {m : ℕ} {K : (Δ[m] : SSet.{w}).Subcomplex}

lemma ini_strictMono (n : ℕ) : StrictMono (joinHom m (ini n)).toOrderHom := by
  intro a b hab
  rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases vcases (m := m) b with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · rw [joinHom_pv, joinHom_pv, pv_lt_pv, ini_apply, ini_apply, Fin.castSucc_lt_castSucc_iff]; exact pv_lt_pv.1 hab
  · rw [joinHom_pv, joinHom_sv]; exact pv_lt_sv _ _
  · exact absurd hab (not_lt.2 (pv_lt_sv i' j).le)
  · rw [joinHom_sv, joinHom_sv]; exact sv_lt_sv.2 (sv_lt_sv.1 hab)

lemma fin_strictMono (n : ℕ) : StrictMono (joinHom m (fin n)).toOrderHom := by
  intro a b hab
  rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases vcases (m := m) b with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · exact absurd (pv_lt_pv.1 hab) (by
      have := Subsingleton.elim (α := Fin (0 + 1)) i i'; subst this; exact lt_irrefl _)
  · rw [joinHom_pv, joinHom_sv]; exact pv_lt_sv _ _
  · exact absurd hab (not_lt.2 (pv_lt_sv i' j).le)
  · rw [joinHom_sv, joinHom_sv]; exact sv_lt_sv.2 (sv_lt_sv.1 hab)

/-- A cone face of the join comes from a face of `K`. -/
lemma Adm.ofJoin {r : ℕ} {i : Fin (r + 1)} {t : Fin (m + 1)} {M : Finset (Fin (r + 1 + m + 1))}
    (h : IAdm (join (⊤ : (Δ[r] : SSet.{w}).Subcomplex) K) (pv m i) (sv r t) M) : Adm K t (sfP M) where
  lt j hj := sv_lt_sv.1 (h.btw _ (mem_sfP.1 hj)).2
  face := by
    have := face_of_face_join' h.face
    rwa [sfP_insert_pv, sfP_insert_sv] at this

end JoinU2

variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {n : ℕ}

/-- **Intervals from the vertex `n + 1` are the families of `v`.** -/
theorem Sσ_last (σ : (RM uA vP).obj (op ⦋n⦌)) (t : Fin (m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1)))
    (h : IAdm (LJ K n) (pv m (Fin.last (n + 1))) (sv (n + 1) t) M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    ((Sσ σ).Φ _ _ M h).app U c = (eqToHom (homEq Xc_P.symm (Xc_sv t (Adm.ofJoin h).vert).symm)).app U
      ((vP.1 t (sfP M) (Adm.ofJoin h)).app U ((pt0 U, rdS.app U c) :
        ((Δ[0] : SSet.{v}) ⊗ Cb.{v} (sfP M) : SSet.{v}).obj U)) := by
  set B := sfP M
  have hB : Adm K t B := Adm.ofJoin h
  have e3 : (joinHom m (fin n)).toOrderHom (pv m (0 : Fin 1)) = pv m (Fin.last (n + 1)) := by rw [joinHom_pv]; rfl
  have e4 : (joinHom m (fin n)).toOrderHom (sv 0 t) = sv (n + 1) t := joinHom_sv _ t
  have hM : M = (B.image (sv 0)).image (joinHom m (fin n)).toOrderHom := by
    ext k
    simp only [Finset.mem_image]
    constructor
    · intro hk
      obtain ⟨j, rfl⟩ : ∃ j, k = sv (n + 1) j := by
        rcases vcases (m := m) k with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact absurd (pv_lt_pv.1 (h.btw _ hk).1) (not_lt.2 (Fin.le_last i))
        · exact ⟨j, rfl⟩
      exact ⟨sv 0 j, ⟨j, mem_sfP.2 hk, rfl⟩, joinHom_sv _ j⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [joinHom_sv]; exact mem_sfP.1 hj
  have h3 : IAdm (LJ K n) ((joinHom m (fin n)).toOrderHom (pv m (0 : Fin 1))) ((joinHom m (fin n)).toOrderHom (sv 0 t)) M := by
    rw [e3, e4]; exact h
  let c' : (Cb.{v} (B.image (sv 0))).obj U := (reindex (σimg B)).app U (rdS.app U c)
  have hc0 : IAdm (LK K) (pv m (0 : Fin 1)) (sv 0 t) (B.image (sv 0)) := IAdm.cone hB
  have h1 := Iv_pull_inj (jMap_ι K (fin n)) (fin_strictMono n) (φσ σ) (pv m (0 : Fin 1)) (sv 0 t) (B.image (sv 0))
    hc0 M hM h3 c c' (fun s hs hs' => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
      exact (cv_σimg _ j hs hj).trans (cv_crd_congr c (joinHom_sv _ j).symm _ _))
  have h2 := Iv_map_congr (φσ_fin σ) (pv m (0 : Fin 1)) (sv 0 t) (B.image (sv 0)) hc0 c'
  have h4 := Iv_ends (φσ σ) e3.symm e4.symm M h h3 c
  have h5 := coneToG_app (gToCone vP) t B hB (pt0 U) (rdS.app U c)
  have h6 := congrArg (fun g : (G K d P) _⦋0⦌ => (g.1 t B hB).app U ((pt0 U, rdS.app U c) :
    ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U)) (coneToG_gToCone vP)
  simp only at h6
  rw [Sσ_Φ_app]
  refine eqToHom_app_bridge _ _ ?_ ?_ ((Iv (LK K) (xQ vP).1 (pv m (0 : Fin 1)) (sv 0 t) (B.image (sv 0)) hc0).app U c') _ _
    ?_ ?_
  · exact homEq ((gToCone vP).apex.trans (Xc_P.symm.trans (ob_σ σ _ h.va).symm))
      ((hsuf _ (gToCone vP).1.2 t hB.vert).trans ((Xc_sv t hB.vert).symm.trans (ob_σ σ _ h.vb).symm))
  · exact homEq (gToCone vP).apex (hsuf _ (gToCone vP).1.2 t hB.vert)
  · rw [h4, eqToHom_app_symm' _ _ _ h1.symm]
    rw [h2, eqToHom_app_trans, eqToHom_app_trans]
  · rw [← h6, h5]

/-- **The two pulls** for intervals avoiding `n + 1`: along `Δ[n] ⋆ K ⊆ Δ[n + 1] ⋆ K` and the collapse
`Δ[n] ⋆ K → Δ[0] ⋆ K`. -/
theorem Iv_avoid (σ : (RM uA vP).obj (op ⦋n⦌)) (a b : Fin (n + 1 + m + 1)) (M' : Finset (Fin (n + 1 + m + 1)))
    (h' : IAdm (join (⊤ : (Δ[n] : SSet.{max u v}).Subcomplex) K) a b M') (M : Finset (Fin (n + 1 + 1 + m + 1)))
    (hM : M = M'.image (joinHom m (ini n)).toOrderHom)
    (h : IAdm (LJ K n) ((joinHom m (ini n)).toOrderHom a) ((joinHom m (ini n)).toOrderHom b) M)
    (M'' : Finset (Fin (0 + 1 + m + 1)))
    (h'' : IAdm (LK K) ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom a)
      ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom b) M'')
    (hM'' : ∀ k, k ∈ M'' ↔ (∃ s ∈ M', (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom s = k) ∧
      (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom a < k ∧ k < (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom b)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (c'' : (Cb.{v} M'').obj U)
    (hc : ∀ k (hk : k ∈ M'') t, iv (cv c'' (crd k hk)) t = 1 ↔
      ∃ s, ∃ hs : s ∈ M', ∃ hs' : (joinHom m (ini n)).toOrderHom s ∈ M,
        (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom s = k ∧ iv (cv c (crd _ hs')) t = 1) :
    ∃ e : EnrichedCategory.Hom (V := SSet.{v}) (ob (LK K) (xQ uA).1 _ h''.va) (ob (LK K) (xQ uA).1 _ h''.vb) =
        EnrichedCategory.Hom (V := SSet.{v}) (ob (LJ K n) (φσ σ) _ h.va) (ob (LJ K n) (φσ σ) _ h.vb),
      (Iv (LJ K n) (φσ σ) _ _ M h).app U c = (eqToHom e).app U ((Iv (LK K) (xQ uA).1 _ _ M'' h'').app U c'') := by
  let c' : (Cb.{v} M').obj U := mkC fun s => cv c (crd ((joinHom m (ini n)).toOrderHom s.1.down)
    (hM ▸ Finset.mem_image_of_mem _ s.2))
  have h1 := Iv_pull_inj (jMap_ι K (ini n)) (ini_strictMono n) (φσ σ) a b M' h' M hM h c c' (fun s hs hs' => rfl)
  have h2 := Iv_map_congr (φσ_ini σ) a b M' h' c'
  have h3 := Iv_pull (jMap_ι K (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)) (xQ uA).1 a b M' h' M'' h'' hM'' c' c''
    (fun k hk t => by
      rw [hc k hk t]
      constructor
      · rintro ⟨s, hs, hs', e, h1⟩; exact ⟨s, hs, e, h1⟩
      · rintro ⟨s, hs, e, h1⟩; exact ⟨s, hs, hM ▸ Finset.mem_image_of_mem _ hs, e, h1⟩)
  refine ⟨?_, ?_⟩
  · exact homEq ((ob_pullF (jMap_ι K _) _ a h'.va).symm.trans ((ob_map_congr (φσ_ini σ) a h'.va).symm.trans
      (ob_pullF (jMap_ι K _) _ a h'.va)))
      ((ob_pullF (jMap_ι K _) _ b h'.vb).symm.trans ((ob_map_congr (φσ_ini σ) b h'.vb).symm.trans
      (ob_pullF (jMap_ι K _) _ b h'.vb)))
  · rw [eqToHom_app_symm' _ _ _ h1.symm, h2, h3, eqToHom_app_trans, eqToHom_app_trans]


section Avoid

lemma castSucc_ne_last' (i : Fin (n + 1)) : i.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last i).ne

/-- The preimage of a vertex set avoiding `n + 1` along `Δ[n] ⋆ K ⊆ Δ[n + 1] ⋆ K`. -/
noncomputable def preIni (M : Finset (Fin (n + 1 + 1 + m + 1))) : Finset (Fin (n + 1 + m + 1)) := by
  classical exact Finset.univ.filter fun s => (joinHom m (ini n)).toOrderHom s ∈ M

lemma mem_preIni {M : Finset (Fin (n + 1 + 1 + m + 1))} {s : Fin (n + 1 + m + 1)} :
    s ∈ preIni M ↔ (joinHom m (ini n)).toOrderHom s ∈ M := by
  classical
  simp [preIni]

lemma image_preIni {M : Finset (Fin (n + 1 + 1 + m + 1))} (hP : pv m (Fin.last (n + 1)) ∉ M) :
    M = (preIni M).image (joinHom m (ini n)).toOrderHom := by
  ext k
  rw [Finset.mem_image]
  constructor
  · intro hk
    rcases vcases (m := m) k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj : j ≠ Fin.last _ := fun e => hP (e ▸ hk)
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
      have e : (joinHom m (ini n)).toOrderHom (pv m j') = pv m j'.castSucc := by rw [joinHom_pv, ini_apply]
      exact ⟨pv m j', mem_preIni.2 (by rw [e]; exact hk), e⟩
    · exact ⟨sv n j, mem_preIni.2 (by rw [joinHom_sv]; exact hk), joinHom_sv _ j⟩
  · rintro ⟨s, hs, rfl⟩
    exact mem_preIni.1 hs

section AvoidU

universe w

variable {K : (Δ[m] : SSet.{w}).Subcomplex}

lemma sfP_empty {r : ℕ} : sfP (∅ : Finset (Fin (r + 1 + m + 1))) = ∅ := by
  ext j; simp [mem_sfP]

lemma IAdm.preIni {a b : Fin (n + 1 + m + 1)} {M : Finset (Fin (n + 1 + 1 + m + 1))}
    (h : IAdm (join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K) ((joinHom m (ini n)).toOrderHom a) ((joinHom m (ini n)).toOrderHom b) M) :
    IAdm (join (⊤ : (Δ[n] : SSet.{w}).Subcomplex) K) a b (preIni M) where
  le := (ini_strictMono n).le_iff_le.1 h.le
  btw s hs := ⟨(ini_strictMono n).lt_iff_lt.1 (h.btw _ (mem_preIni.1 hs)).1,
    (ini_strictMono n).lt_iff_lt.1 (h.btw _ (mem_preIni.1 hs)).2⟩
  face := by
    refine face_join_of' ?_
    have := face_of_face_join' h.face
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 fun j hj => ?_) this
    rw [mem_sfP] at hj ⊢
    rcases Finset.mem_insert.1 hj with e | hj
    · rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · exact absurd e (pv_ne_sv i j).symm
      · rw [← e, joinHom_sv]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hj with e | hj
    · rcases vcases (m := m) b with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · exact absurd e (pv_ne_sv i j).symm
      · rw [← e, joinHom_sv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have := mem_preIni.1 hj
      rw [joinHom_sv] at this
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem this)

end AvoidU

lemma const_pv (i : Fin (n + 1)) :
    (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m i) = pv m (0 : Fin 1) := by
  rw [joinHom_pv]; rfl

lemma const_sv (j : Fin (m + 1)) :
    (joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (sv n j) = sv 0 j := joinHom_sv _ j

/-- **Intervals inside the initial block are identities.** -/
theorem Sσ_init (σ : (RM uA vP).obj (op ⦋n⦌)) (i i' : Fin (n + 1 + 1)) (hi : i ≠ Fin.last _) (hi' : i' ≠ Fin.last _)
    (M : Finset (Fin (n + 1 + 1 + m + 1))) (h : IAdm (LJ K n) (pv m i) (pv m i') M) {U : SimplexCategoryᵒᵖ}
    (c : (Cb.{v} M).obj U) :
    ((Sσ σ).Φ _ _ M h).app U c = (eqToHom (homEq (Xc_pv hi).symm (Xc_pv hi').symm)).app U
      ((eId SSet.{v} A).app U PUnit.unit) := by
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
  obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hi'
  have hP : pv m (Fin.last (n + 1)) ∉ M := fun hk => by
    have := (h.btw _ hk).2
    rw [pv_lt_pv] at this
    exact absurd this (not_lt.2 (Fin.le_last _))
  have e1 : (joinHom m (ini n)).toOrderHom (pv m j) = pv m j.castSucc := by rw [joinHom_pv, ini_apply]
  have e2 : (joinHom m (ini n)).toOrderHom (pv m j') = pv m j'.castSucc := by rw [joinHom_pv, ini_apply]
  have h1 : IAdm (LJ K n) ((joinHom m (ini n)).toOrderHom (pv m j)) ((joinHom m (ini n)).toOrderHom (pv m j')) M := by
    rw [e1, e2]; exact h
  have h'' : IAdm (LK K) ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m j))
      ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m j')) ∅ := by
    rw [const_pv, const_pv]
    exact ⟨le_rfl, fun _ h => absurd h (Finset.notMem_empty _), by
      refine face_join_of' ?_
      rw [sfP_insert_pv, sfP_insert_pv, sfP_empty, stdSimplex.face_empty]; exact bot_le⟩
  obtain ⟨e, hE⟩ := Iv_avoid σ (pv m j) (pv m j') (preIni M) (IAdm.preIni h1) M (image_preIni hP) h1 ∅ h''
    (fun k => by
      simp only [Finset.notMem_empty, false_iff, not_and]
      intro _ hk1 hk2
      rw [const_pv] at hk1 hk2
      exact absurd (lt_trans hk1 hk2) (lt_irrefl _))
    c (mkC fun k => absurd k.2 (Finset.notMem_empty _)) (fun k hk => absurd hk (Finset.notMem_empty _))
  have h0 : IAdm (LK K) (pv m (0 : Fin 1)) (pv m (0 : Fin 1)) ∅ :=
    ⟨le_rfl, fun _ h => absurd h (Finset.notMem_empty _), by
      refine face_join_of' ?_
      rw [sfP_insert_pv, sfP_insert_pv, sfP_empty, stdSimplex.face_empty]; exact bot_le⟩
  have hS := Iv_self (L := LK K) (v := (xQ uA).1) _ h0
  have hE2 := Iv_ends (xQ uA).1 (const_pv j) (const_pv j') ∅ h'' h0 (U := U) (mkC fun k => absurd k.2 (Finset.notMem_empty _))
  rw [Sσ_Φ_app]
  refine eqToHom_app_bridge _ _ ?_ ?_ ((eId SSet.{v} (ob (LK K) (xQ uA).1 _ h0.va)).app U PUnit.unit) _ _ ?_ ?_
  · exact homEq ((gToCone uA).apex.trans ((Xc_pv hi).symm.trans (ob_σ σ _ h.va).symm))
      ((gToCone uA).apex.trans ((Xc_pv hi').symm.trans (ob_σ σ _ h.vb).symm))
  · exact homEq (gToCone uA).apex (gToCone uA).apex
  · rw [Iv_ends (φσ σ) e1.symm e2.symm M h h1 c, hE, hE2, hS, eqToHom_app_trans, eqToHom_app_trans]
    rfl
  · exact (eId_eqToHom_app (gToCone uA).apex (gToCone uA).apex U).symm

/-- **Intervals from the initial block to a suffix vertex avoiding `n + 1` are the families of `u`.** -/
theorem Sσ_cone (σ : (RM uA vP).obj (op ⦋n⦌)) (i : Fin (n + 1 + 1)) (hi : i ≠ Fin.last _) (t : Fin (m + 1))
    (M : Finset (Fin (n + 1 + 1 + m + 1))) (h : IAdm (LJ K n) (pv m i) (sv (n + 1) t) M)
    (hP : pv m (Fin.last (n + 1)) ∉ M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    ((Sσ σ).Φ _ _ M h).app U c = (eqToHom (homEq (Xc_pv hi).symm (Xc_sv t (Adm.ofJoin h).vert).symm)).app U
      ((uA.1 t (sfP M) (Adm.ofJoin h)).app U ((pt0 U, rdS.app U c) :
        ((Δ[0] : SSet.{v}) ⊗ Cb.{v} (sfP M) : SSet.{v}).obj U)) := by
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
  set B := sfP M
  have hB : Adm K t B := Adm.ofJoin h
  have e1 : (joinHom m (ini n)).toOrderHom (pv m j) = pv m j.castSucc := by rw [joinHom_pv, ini_apply]
  have e2 : (joinHom m (ini n)).toOrderHom (sv n t) = sv (n + 1) t := joinHom_sv _ t
  have h1 : IAdm (LJ K n) ((joinHom m (ini n)).toOrderHom (pv m j)) ((joinHom m (ini n)).toOrderHom (sv n t)) M := by
    rw [e1, e2]; exact h
  have hc0 : IAdm (LK K) (pv m (0 : Fin 1)) (sv 0 t) (B.image (sv 0)) := IAdm.cone hB
  have h'' : IAdm (LK K) ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (pv m j))
      ((joinHom m (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toOrderHom (sv n t)) (B.image (sv 0)) := by
    rw [const_pv, const_sv]; exact hc0
  let c'' : (Cb.{v} (B.image (sv 0))).obj U := (reindex (σimg B)).app U (rdS.app U c)
  obtain ⟨e, hE⟩ := Iv_avoid σ (pv m j) (sv n t) (preIni M) (IAdm.preIni h1) M (image_preIni hP) h1 _ h''
    (fun k => by
      rw [const_pv, const_sv, Finset.mem_image]
      constructor
      · rintro ⟨j', hj', rfl⟩
        refine ⟨⟨sv n j', mem_preIni.2 ?_, const_sv j'⟩, pv_lt_sv _ _, sv_lt_sv.2 (hB.lt j' hj')⟩
        rw [joinHom_sv]; exact mem_sfP.1 hj'
      · rintro ⟨⟨s, hs, rfl⟩, h₁, -⟩
        rcases vcases (m := m) s with ⟨i', rfl⟩ | ⟨j', rfl⟩
        · rw [const_pv] at h₁; exact absurd h₁ (lt_irrefl _)
        · refine ⟨j', mem_sfP.2 ?_, (const_sv j').symm⟩
          have := mem_preIni.1 hs
          rwa [joinHom_sv] at this)
    c c'' (fun k hk t' => by
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hk
      rw [show cv c'' (crd (sv 0 j') hk) = cv c (crd (sv (n + 1) j') (mem_sfP.1 hj')) from cv_σimg _ j' hk hj']
      constructor
      · intro h₁
        refine ⟨sv n j', mem_preIni.2 (by rw [joinHom_sv]; exact mem_sfP.1 hj'), by rw [joinHom_sv]; exact mem_sfP.1 hj',
          const_sv j', ?_⟩
        rw [← h₁]; exact congrArg (fun x => iv x t') (cv_crd_congr c (joinHom_sv _ j') _ _)
      · rintro ⟨s, hs, hs', e', h₁⟩
        rcases vcases (m := m) s with ⟨i', rfl⟩ | ⟨j'', rfl⟩
        · rw [const_pv] at e'; exact absurd e' (pv_ne_sv _ _)
        · rw [const_sv, sv_inj] at e'
          subst e'
          rw [← h₁]; exact congrArg (fun x => iv x t') (cv_crd_congr c (joinHom_sv _ j'').symm _ _))
  have hE2 := Iv_ends (xQ uA).1 (const_pv j) (const_sv t) (B.image (sv 0)) h'' hc0 c''
  have h5 := coneToG_app (gToCone uA) t B hB (pt0 U) (rdS.app U c)
  have h6 := congrArg (fun g : (G K d A) _⦋0⦌ => (g.1 t B hB).app U ((pt0 U, rdS.app U c) :
    ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U)) (coneToG_gToCone uA)
  simp only at h6
  rw [Sσ_Φ_app]
  refine eqToHom_app_bridge _ _ ?_ ?_ ((Iv (LK K) (xQ uA).1 (pv m (0 : Fin 1)) (sv 0 t) (B.image (sv 0)) hc0).app U c'')
    _ _ ?_ ?_
  · exact homEq ((gToCone uA).apex.trans ((Xc_pv hi).symm.trans (ob_σ σ _ h.va).symm))
      ((hsuf _ (gToCone uA).1.2 t hB.vert).trans ((Xc_sv t hB.vert).symm.trans (ob_σ σ _ h.vb).symm))
  · exact homEq (gToCone uA).apex (hsuf _ (gToCone uA).1.2 t hB.vert)
  · rw [Iv_ends (φσ σ) e1.symm e2.symm M h h1 c, hE, hE2, eqToHom_app_trans, eqToHom_app_trans]
  · rw [← h6, h5]

end Avoid

end SufComma

end StableAdams.SectionedFibrationClassification
