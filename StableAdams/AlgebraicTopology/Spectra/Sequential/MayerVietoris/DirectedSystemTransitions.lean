module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystem
public import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The corrected suspended excision directed system: all comparable valid pairs

For the actual levelwise pushout square
`A → B` (levelwise monomorphic), `A → C`, `B → D`, `C → D` of strict sequential pointed
simplicial spectra and `q : ℤ`:

* the corrected boundary on the triangular groups,
  `deltaG q n m hp : G_q(D)_{n,m} ⟶ G_{q-1}(A)_{n,m}` at a valid `(n, m) ∈ V_q`, is
  `deltaC` at `k = m - n`, `q + m = t + 3`, transported by the index identifications only
  (`deltaG_spec`);
* it commutes with the generating transitions `mTrans` (`S_abs`) and `nTrans`
  (`Σ^{m-n-1}σₙ`) (`deltaG_mTrans`, `deltaG_nTrans`), with their iterates `mIter`, `nIter` along
  valid routes (`deltaG_mIter`, `deltaG_nIter`), and hence with the transition
  `triTrans` of **every** comparable pair of valid indices (`deltaG_triTrans`; the route raises
  `m` first, then `n`, and every intermediate index is valid);
* the original maps `(i_*, -f_*)` and `g_* + h_*` commute with `triTrans` of every comparable pair
  of `T_q` (`stPhi_triTrans`, `stPsi_triTrans`), by naturality;
* an actual pushout square in the category `StableAdams.GammaSpaceHomotopyTheory.Spectrum` is levelwise a
  pushout square of pointed simplicial sets (`isPushout_level`), and a morphism of spectra that
  is levelwise an isomorphism is an isomorphism (`isIso_of_level`).
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

/-! ### Pushouts of spectra are levelwise -/

section Pushout

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} {fi : A ⟶ B} {fg : A ⟶ C} {fi' : C ⟶ D}
  {fg' : B ⟶ D}

/-- **A pushout square of spectra is levelwise a pushout square.** -/
theorem isPushout_level (hP : IsPushout fg fi fi' fg') (n : ℕ) :
    IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n) :=
  hP.map (StableAdams.GammaSpaceHomotopyTheory.Spectrum.level n)

/-- A morphism of spectra which is levelwise an isomorphism is an isomorphism. -/
theorem isIso_of_level {X Y : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (f : X ⟶ Y) (hf : ∀ n, IsIso (f.f n)) :
    IsIso f := by
  let g : Y ⟶ X :=
    { f := fun n => inv (f.f n)
      comm := fun n => by
        rw [IsIso.comp_inv_eq, Category.assoc, f.comm n, ← Category.assoc]
        have e := ((PtSSet.smashLeft StableAdams.GammaSpaceHomotopyTheory.ptCircle).map_comp (inv (f.f n)) (f.f n)).symm
        rw [IsIso.inv_hom_id, CategoryTheory.Functor.map_id] at e
        exact ((congrArg (· ≫ Y.σ n) e).trans (Category.id_comp _)).symm }
  exact ⟨g, StableAdams.GammaSpaceHomotopyTheory.Spectrum.hom_ext fun n => IsIso.hom_inv_id (f.f n),
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.hom_ext fun n => IsIso.inv_hom_id (f.f n)⟩

end Pushout

/-! ### Validity along routes -/

theorem Vq_madd {q : ℤ} {n m : ℕ} (hp : (n, m) ∈ Vq q) (j : ℕ) : (n, m + j) ∈ Vq q := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, ?_, ?_⟩ <;> simp only at * <;> push_cast <;> omega

theorem Vq_nconvex {q : ℤ} {n m i : ℕ} (hp : (n, m) ∈ Vq q) (hp' : (n + i + 1, m) ∈ Vq q) :
    (n + i, m) ∈ Vq q := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨h1', h2', h3'⟩ := hp'
  simp only at *
  refine ⟨?_, ?_, ?_⟩ <;> simp only <;> push_cast at * <;> omega

/-- The index `(n, m) ∈ V_q` as an object of `T_q`. -/
abbrev vT {q : ℤ} {n m : ℕ} (hp : (n, m) ∈ Vq q) : Tq q := ⟨(n, m), (Vq_sub_T hp).1⟩

/-- The index `(n, m) ∈ V_q` as an object of `T_{q-1}`. -/
abbrev vT' {q : ℤ} {n m : ℕ} (hp : (n, m) ∈ Vq q) : Tq (q - 1) := ⟨(n, m), (Vq_sub_T hp).2⟩

/-- `triTrans` between two valid indices, unfolded in terms of the indices. -/
theorem triTrans_vT (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}) (q' : ℤ) {q : ℤ} {n m n' m' : ℕ}
    (hp : (n, m) ∈ Vq q) (hp' : (n', m') ∈ Vq q) (hle : n ≤ n' ∧ m ≤ m') (hn : triN q' ≤ n)
    (hnm : n ≤ m) (e₁ : triG E q' n (m + (m' - m)) = triG E q' n m') (hi : n + (n' - n) ≤ m')
    (e₂ : triG E q' (n + (n' - n)) m' = triG E q' n' m') (hT : ∀ r : ℕ × ℕ, r ∈ Vq q → triN q' ≤ r.1 ∧ r.1 ≤ r.2) :
    triTrans E q' (p := ⟨(n, m), hT _ hp⟩) (p' := ⟨(n', m'), hT _ hp'⟩) hle =
      mIter E q' n m hn hnm (m' - m) ≫ eqToHom e₁ ≫ nIter E q' n m' (n' - n) hi ≫ eqToHom e₂ :=
  rfl

/-! ### The corrected boundary on the triangular groups -/

section Delta

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D)
  (fg' : B ⟶ D) [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
  (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n)) (hw : fi ≫ fg' = fg ≫ fi')

/-- The corrected boundary `δ_{n,m}` as a morphism of the index-defined groups. -/
def deltaHom (n t k : ℕ) (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2) :
    triObj D n (t + 1) k ⟶ triObj A n t k :=
  AddCommGrpCat.ofHom (deltaC fi fg fi' fg' h hw n t k hk ht)

/-- **The corrected boundary on the triangular groups** at a valid index `(n, m) ∈ V_q`:
`δ_{n,m} = (-1)^m ∂ e_d⁻¹ j_D : G_q(D)_{n,m} → G_{q-1}(A)_{n,m}`. -/
def deltaG (q : ℤ) (n m : ℕ) (hp : (n, m) ∈ Vq q) : triG D q n m ⟶ triG A (q - 1) n m :=
  eqToHom (triG_eq D hp).1 ≫
    deltaHom fi fg fi' fg' h hw n ((q + m).toNat - 3) (m - n) (Vq_stage hp).1 (Vq_stage hp).2.1 ≫
    eqToHom (triG_eq A hp).2.symm

theorem deltaG_spec (q : ℤ) (n m : ℕ) (hp : (n, m) ∈ Vq q) (t k : ℕ)
    (et : (q + m).toNat - 3 = t) (ek : m - n = k) (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2)
    (e₁ : triG D q n m = triObj D n (t + 1) k) (e₂ : triObj A n t k = triG A (q - 1) n m) :
    deltaG fi fg fi' fg' h hw q n m hp =
      eqToHom e₁ ≫ deltaHom fi fg fi' fg' h hw n t k hk ht ≫ eqToHom e₂ := by
  subst et ek; rfl

theorem deltaG_apply (q : ℤ) (n m : ℕ) (hp : (n, m) ∈ Vq q) (t k : ℕ)
    (et : (q + m).toNat - 3 = t) (ek : m - n = k) (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2)
    (e₁ : triG D q n m = triObj D n (t + 1) k) (e₂ : triObj A n t k = triG A (q - 1) n m)
    (z : triG D q n m) :
    deltaG fi fg fi' fg' h hw q n m hp z =
      eqToHom e₂ (deltaC fi fg fi' fg' h hw n t k hk ht (eqToHom e₁ z)) := by
  rw [deltaG_spec fi fg fi' fg' h hw q n m hp t k et ek hk ht e₁ e₂]; rfl

omit hm in
theorem stage_numerics {q : ℤ} {n m : ℕ} (hp : (n, m) ∈ Vq q) :
    triDeg q m = (q + m).toNat - 3 + 1 ∧ triDeg (q - 1) m = (q + m).toNat - 3 ∧
      (q + (m + 1 : ℕ)).toNat - 3 = (q + m).toNat - 3 + 1 := by
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at *
  unfold triDeg
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> omega

theorem aux_m (n t k d1 d0 k1 : ℕ) (e1 : d1 = t + 1) (e0 : d0 = t) (ek : k1 = k)
    (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2) (hk' : 3 ≤ k + 1) (ht' : t + 1 + 4 < 2 * (k + 1) - 2)
    {X Y : AddCommGrpCat.{u}}
    (a1 : triObj D n (d1 + 1) (k1 + 1) = X) (a2 : X = triObj D n (t + 1 + 1) (k + 1))
    (a3 : triObj A n (t + 1) (k + 1) = Y)
    (b1 : triObj D n d1 k1 = triObj D n (t + 1) k) (b2 : triObj A n t k = triObj A n d0 k1)
    (b3 : triObj A n (d0 + 1) (k1 + 1) = Y) :
    (sStep D n d1 k1 ≫ eqToHom a1) ≫
        (eqToHom a2 ≫ deltaHom fi fg fi' fg' h hw n (t + 1) (k + 1) hk' ht' ≫ eqToHom a3) =
      (eqToHom b1 ≫ deltaHom fi fg fi' fg' h hw n t k hk ht ≫ eqToHom b2) ≫
        (sStep A n d0 k1 ≫ eqToHom b3) := by
  subst d1 d0 k1 X Y
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext z
  exact deltaC_sStep fi fg fi' fg' h hw n t k hk ht hk' ht' z

/-- **The corrected boundary commutes with `mTrans`** (`S_abs`, `m ↦ m + 1`). -/
theorem deltaG_mTrans (q : ℤ) (n m : ℕ) (hp : (n, m) ∈ Vq q) (hn : triN q ≤ n)
    (hn' : triN (q - 1) ≤ n) (hnm : n ≤ m) :
    mTrans D q n m hn hnm ≫ deltaG fi fg fi' fg' h hw q n (m + 1) (Vq_mstep hp) =
      deltaG fi fg fi' fg' h hw q n m hp ≫ mTrans A (q - 1) n m hn' hnm := by
  obtain ⟨n1, n2, n3⟩ := stage_numerics hp
  have hst := Vq_stage hp
  rw [deltaG_spec fi fg fi' fg' h hw q n (m + 1) (Vq_mstep hp) ((q + m).toNat - 3 + 1) (m - n + 1)
      n3 (by omega) (by omega) (by omega)
      (by unfold triG; rw [triDeg_succ (by unfold triN at *; omega), n1]; congr 1; omega)
      (by unfold triG; rw [triDeg_succ (by unfold triN at *; omega), n2]; congr 1; omega),
    deltaG_spec fi fg fi' fg' h hw q n m hp ((q + m).toNat - 3) (m - n) rfl rfl hst.1 hst.2.1
      (by unfold triG; rw [n1]) (by unfold triG; rw [n2])]
  exact aux_m fi fg fi' fg' h hw n _ _ _ _ _ n1 n2 rfl _ _ _ _ _ _ _ _ _ _

theorem aux_n (n t k d1 d0 k1 : ℕ) (e1 : d1 = t + 1) (e0 : d0 = t) (ek : k1 = k + 1)
    (hk : 3 ≤ k + 1) (ht : t + 4 < 2 * (k + 1) - 2) (hk' : 3 ≤ k) (ht' : t + 4 < 2 * k - 2)
    {Y : AddCommGrpCat.{u}}
    (c1 : triObj D n d1 k1 = triObj D n d1 (k + 1)) (c2 : triObj D (n + 1) d1 k = triObj D (n + 1) (t + 1) k)
    (c3 : triObj A (n + 1) t k = triObj A (n + 1) d0 k)
    (b1 : triObj D n d1 k1 = triObj D n (t + 1) (k + 1)) (b2 : triObj A n t (k + 1) = Y)
    (b3 : Y = triObj A n d0 (k + 1)) :
    (eqToHom c1 ≫ sigmaStep D n d1 k) ≫
        (eqToHom c2 ≫ deltaHom fi fg fi' fg' h hw (n + 1) t k hk' ht' ≫ eqToHom c3) =
      (eqToHom b1 ≫ deltaHom fi fg fi' fg' h hw n t (k + 1) hk ht ≫ eqToHom b2) ≫
        (eqToHom b3 ≫ sigmaStep A n d0 k) := by
  subst d1 d0 k1 Y
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  ext z
  exact deltaC_sigmaStep fi fg fi' fg' h hw n t k hk ht hk' ht' z

/-- **The corrected boundary commutes with `nTrans`** (`Σ^{m-n-1}σₙ`, `n ↦ n + 1`). -/
theorem deltaG_nTrans (q : ℤ) (n m : ℕ) (hp : (n, m) ∈ Vq q) (hp' : (n + 1, m) ∈ Vq q)
    (hlt : n < m) :
    nTrans D q n m hlt ≫ deltaG fi fg fi' fg' h hw q (n + 1) m hp' =
      deltaG fi fg fi' fg' h hw q n m hp ≫ nTrans A (q - 1) n m hlt := by
  obtain ⟨n1, n2, -⟩ := stage_numerics hp
  have hst := Vq_stage hp
  have hst' := Vq_stage hp'
  rw [deltaG_spec fi fg fi' fg' h hw q (n + 1) m hp' ((q + m).toNat - 3) (m - (n + 1)) rfl rfl
      hst'.1 hst'.2.1 (by unfold triG; rw [n1]) (by unfold triG; rw [n2]),
    deltaG_spec fi fg fi' fg' h hw q n m hp ((q + m).toNat - 3) (m - (n + 1) + 1) rfl (by omega)
      (by omega) (by omega) (by unfold triG; rw [n1]; congr 1; omega)
      (by unfold triG; rw [n2]; congr 1; omega)]
  exact aux_n fi fg fi' fg' h hw n _ _ _ _ _ n1 n2 (by omega) _ _ _ _ _ _ _ _ _ _

/-- **Iterated `S_abs`**: the corrected boundary commutes with `mIter`. -/
@[reassoc]
theorem deltaG_mIter (q : ℤ) (n m : ℕ) (hp : (n, m) ∈ Vq q) (hn : triN q ≤ n)
    (hn' : triN (q - 1) ≤ n) (hnm : n ≤ m) :
    ∀ j : ℕ, mIter D q n m hn hnm j ≫ deltaG fi fg fi' fg' h hw q n (m + j) (Vq_madd hp j) =
      deltaG fi fg fi' fg' h hw q n m hp ≫ mIter A (q - 1) n m hn' hnm j
  | 0 => by simp [mIter]
  | j + 1 => by
    have e := deltaG_mTrans fi fg fi' fg' h hw q n (m + j) (Vq_madd hp j) hn hn' (by omega)
    simp only [mIter, Category.assoc]
    erw [e]
    rw [← Category.assoc, deltaG_mIter q n m hp hn hn' hnm j, Category.assoc]

/-- **Iterated structure maps**: the corrected boundary commutes with `nIter` along valid routes. -/
@[reassoc]
theorem deltaG_nIter (q : ℤ) (n m : ℕ) (hp : (n, m) ∈ Vq q) :
    ∀ (i : ℕ) (hi : n + i ≤ m) (hpi : (n + i, m) ∈ Vq q),
      nIter D q n m i hi ≫ deltaG fi fg fi' fg' h hw q (n + i) m hpi =
        deltaG fi fg fi' fg' h hw q n m hp ≫ nIter A (q - 1) n m i hi
  | 0, _, _ => by simp [nIter]
  | i + 1, hi, hpi => by
    simp only [nIter, Category.assoc]
    have hv := Vq_nconvex hp hpi
    have e := deltaG_nTrans fi fg fi' fg' h hw q (n + i) m hv hpi (by omega)
    erw [e]
    rw [← Category.assoc, deltaG_nIter q n m hp i (by omega) hv, Category.assoc]

@[reassoc]
theorem deltaG_eqToHom_m (q : ℤ) (n m₁ m₂ : ℕ) (e : m₁ = m₂) (hp₁ : (n, m₁) ∈ Vq q)
    (hp₂ : (n, m₂) ∈ Vq q) :
    eqToHom (congrArg (triG D q n) e) ≫ deltaG fi fg fi' fg' h hw q n m₂ hp₂ =
      deltaG fi fg fi' fg' h hw q n m₁ hp₁ ≫ eqToHom (congrArg (triG A (q - 1) n) e) := by
  subst e; simp

@[reassoc]
theorem deltaG_eqToHom_n (q : ℤ) (n₁ n₂ m : ℕ) (e : n₁ = n₂) (hp₁ : (n₁, m) ∈ Vq q)
    (hp₂ : (n₂, m) ∈ Vq q) :
    eqToHom (congrArg (fun n => triG D q n m) e) ≫ deltaG fi fg fi' fg' h hw q n₂ m hp₂ =
      deltaG fi fg fi' fg' h hw q n₁ m hp₁ ≫
        eqToHom (congrArg (fun n => triG A (q - 1) n m) e) := by
  subst e; simp

/-- **The corrected boundary commutes with the transition of every comparable pair of
valid indices** `(n, m) ≤ (n', m')` in `V_q` (`triTrans` of `T_q` on `D`, of `T_{q-1}` on `A`). -/
theorem deltaG_triTrans (q : ℤ) {n m n' m' : ℕ} (hp : (n, m) ∈ Vq q) (hp' : (n', m') ∈ Vq q)
    (hle : n ≤ n' ∧ m ≤ m') :
    triTrans D q (p := vT hp) (p' := vT hp') hle ≫ deltaG fi fg fi' fg' h hw q n' m' hp' =
      deltaG fi fg fi' fg' h hw q n m hp ≫ triTrans A (q - 1) (p := vT' hp) (p' := vT' hp') hle := by
  obtain ⟨r1, r2⟩ := Vq_route hp hp' hle.1 hle.2
  have hpm : (n, m') ∈ Vq q := r1 m' hle.2 le_rfl
  have hn'm' : n' ≤ m' := hp'.2.1
  have hnn' := hle.1
  have em : m + (m' - m) = m' := Nat.add_sub_cancel' hle.2
  have en : n + (n' - n) = n' := Nat.add_sub_cancel' hle.1
  have hpn : (n + (n' - n), m') ∈ Vq q := by rw [en]; exact hp'
  rw [triTrans_vT D q hp hp' hle (Vq_sub_T hp).1.1 (Vq_sub_T hp).1.2 (by rw [em]) (by omega)
      (by rw [en]) (fun r hr => (Vq_sub_T hr).1),
    triTrans_vT A (q - 1) hp hp' hle (Vq_sub_T hp).2.1 (Vq_sub_T hp).2.2 (by rw [em]) (by omega)
      (by rw [en]) (fun r hr => (Vq_sub_T hr).2)]
  simp only [Category.assoc]
  rw [deltaG_eqToHom_n fi fg fi' fg' h hw q _ _ m' en hpn hp',
    deltaG_nIter_assoc fi fg fi' fg' h hw q n m' hpm _ _ hpn,
    deltaG_eqToHom_m_assoc fi fg fi' fg' h hw q n _ _ em (Vq_madd hp _) hpm,
    deltaG_mIter_assoc fi fg fi' fg' h hw q n m hp _ _ _ (m' - m)]

/-- The same, elementwise. -/
theorem deltaG_triTrans_apply (q : ℤ) {n m n' m' : ℕ} (hp : (n, m) ∈ Vq q) (hp' : (n', m') ∈ Vq q)
    (hle : n ≤ n' ∧ m ≤ m') (z : triG D q n m) :
    deltaG fi fg fi' fg' h hw q n' m' hp' (triTrans D q (p := vT hp) (p' := vT hp') hle z) =
      triTrans A (q - 1) (p := vT' hp) (p' := vT' hp') hle (deltaG fi fg fi' fg' h hw q n m hp z) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (deltaG_triTrans fi fg fi' fg' h hw q hp hp' hle)) z

/-- **Exactness of the segment on the triangular groups** at a valid index. -/
theorem deltaG_exact (q : ℤ) (n m : ℕ) (hp : (n, m) ∈ Vq q) :
    Function.Exact (stPhi fi fg n (triDeg q m) (m - n)) (stPsi fi' fg' n (triDeg q m) (m - n)) ∧
    Function.Exact (stPsi fi' fg' n (triDeg q m) (m - n)) (deltaG fi fg fi' fg' h hw q n m hp) ∧
    Function.Exact (deltaG fi fg fi' fg' h hw q n m hp)
      (stPhi fi fg n (triDeg (q - 1) m) (m - n)) := by
  obtain ⟨n1, n2, -⟩ := stage_numerics hp
  have hst := Vq_stage hp
  have key : ∀ (d1 d0 t k : ℕ) (e1 : d1 = t + 1) (e0 : d0 = t) (hk : 3 ≤ k)
      (ht : t + 4 < 2 * k - 2) (δ : triObj D n d1 k ⟶ triObj A n d0 k)
      (hδ : ∀ z, δ z = eqToHom (congrArg (fun d => triObj A n d k) e0.symm)
        (deltaC fi fg fi' fg' h hw n t k hk ht
          (eqToHom (congrArg (fun d => triObj D n d k) e1) z))),
      Function.Exact (stPhi fi fg n d1 k) (stPsi fi' fg' n d1 k) ∧
      Function.Exact (stPsi fi' fg' n d1 k) δ ∧ Function.Exact δ (stPhi fi fg n d0 k) := by
    intro d1 d0 t k e1 e0 hk ht δ hδ
    subst d1 d0
    have hδ' : (δ : triObj D n (t + 1) k → triObj A n t k) = deltaC fi fg fi' fg' h hw n t k hk ht :=
      funext fun z => by simpa using hδ z
    rw [hδ']
    exact deltaC_exact fi fg fi' fg' h hw n t k hk ht
  exact key _ _ ((q + m).toNat - 3) (m - n) n1 n2 hst.1 hst.2.1 _
    (fun z => deltaG_apply fi fg fi' fg' h hw q n m hp _ _ rfl rfl hst.1 hst.2.1 _ _ z)

omit hm in
/-- **`(i_*, -f_*)` commutes with every transition of `T_q`.** -/
theorem stPhi_triTrans (q : ℤ) {p p' : Tq q} (hle : p ≤ p') (x : triG A q p.1.1 p.1.2) :
    stPhi fi fg p'.1.1 (triDeg q p'.1.2) (p'.1.2 - p'.1.1) (triTrans A q hle x) =
      (triTrans B q hle (stPhi fi fg p.1.1 (triDeg q p.1.2) (p.1.2 - p.1.1) x).1,
        triTrans C q hle (stPhi fi fg p.1.1 (triDeg q p.1.2) (p.1.2 - p.1.1) x).2) := by
  have e1 := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (triTrans_natural fi q hle)) x
  have e2 := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (triTrans_natural fg q hle)) x
  refine Prod.ext_iff.2 ⟨e1, ?_⟩
  change -(triMap fg q p'.1.1 p'.1.2).hom (triTrans A q hle x) =
    (triTrans C q hle).hom (-(triMap fg q p.1.1 p.1.2).hom x)
  rw [map_neg]
  exact congrArg Neg.neg e2

omit hm in
/-- **`g_* + h_*` commutes with every transition of `T_q`.** -/
theorem stPsi_triTrans (q : ℤ) {p p' : Tq q} (hle : p ≤ p')
    (y : triG B q p.1.1 p.1.2 × triG C q p.1.1 p.1.2) :
    stPsi fi' fg' p'.1.1 (triDeg q p'.1.2) (p'.1.2 - p'.1.1) (triTrans B q hle y.1, triTrans C q hle y.2) =
      triTrans D q hle (stPsi fi' fg' p.1.1 (triDeg q p.1.2) (p.1.2 - p.1.1) y) := by
  have e1 := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (triTrans_natural fg' q hle)) y.1
  have e2 := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (triTrans_natural fi' q hle)) y.2
  change (triMap fg' q p'.1.1 p'.1.2).hom (triTrans B q hle y.1) +
      (triMap fi' q p'.1.1 p'.1.2).hom (triTrans C q hle y.2) =
    (triTrans D q hle).hom ((triMap fg' q p.1.1 p.1.2).hom y.1 + (triMap fi' q p.1.1 p.1.2).hom y.2)
  rw [map_add]
  exact congrArg₂ (· + ·) e1 e2

end Delta

end StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
