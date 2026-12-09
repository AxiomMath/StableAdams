module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.FaceComplexIntervalMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.CubeQuotient
import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.ToMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Interval maps along maps of face complexes

For a map of face complexes `F : L' → L` induced by a monotone `φ : [N'] → [N]` and `v : L → N_hc C`,
the interval maps of `F ≫ v` are those of `v` on the image intervals, read in direct-image
coordinates: on `[a, b]` with coordinates `M`, the coordinate `k` of `(φ a, φ b)` is `1` exactly when
some coordinate `s ∈ M` with `φ s = k` is `1` (`Iv_pull`). The pointwise ingredient is `E_dir`, the
direct-image law for coherent simplices along arbitrary (not necessarily injective) operators.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- The value at `t` of a simplex of `I`. -/
abbrev iv {U : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{v}).obj U) (t : Fin (U.unop.len + 1)) : Fin 2 :=
  (stdSimplex.objEquiv x).toOrderHom t

lemma iv_ext {U : SimplexCategoryᵒᵖ} {x y : (Δ[1] : SSet.{v}).obj U} (h : ∀ t, iv x t = 1 ↔ iv y t = 1) : x = y :=
  Pinched.ival_ext h

/-- **Direct images along an arbitrary operator**, pointwise: the cube point read by the restricted
simplex has, at each coordinate `w` of the image interval, value `1` exactly when some coordinate `s`
with `θ s = w` has value `1`. -/
lemma E_dir {n n' : ℕ} (D : EnrichedFunctor SSet.{v} (T.{v} n) O) (θ : ⦋n'⦌ ⟶ ⦋n⦌) (i' j' : Fin (n' + 1))
    (hij' : i' ≤ j') {ι ι' : Type v} (ρ' : ∀ w : Fin (n' + 1), i' < w → w < j' → ι')
    (ρ : ∀ w : Fin (n + 1), θ.toOrderHom i' < w → w < θ.toOrderHom j' → ι)
    {X Y : O} (hX : D.obj (tt (θ.toOrderHom i')) = X) (hY : D.obj (tt (θ.toOrderHom j')) = Y)
    {U : SimplexCategoryᵒᵖ} (c' : (Cube ι').obj U) (c : (Cube ι).obj U)
    (hc : ∀ w h₁ h₂ t, iv (cv c (ρ w h₁ h₂)) t = 1 ↔
      ∃ s, ∃ (hs₁ : i' < s) (hs₂ : s < j'), θ.toOrderHom s = w ∧ iv (cv c' (ρ' s hs₁ hs₂)) t = 1) :
    (E ((SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{v} D) i' j' hij' ρ' hX hY).app U c' =
      (E D (θ.toOrderHom i') (θ.toOrderHom j') (θ.toOrderHom.monotone hij') ρ hX hY).app U c := by
  classical
  have hpt : (dir θ.toOrderHom.uliftMap (tt i') (tt j') hij').app U
      ((reindex (fun w : Int (tt.{v} i').as (tt j').as => ρ' w.1.down w.2.1 w.2.2)).app U c') =
      (reindex (fun w : Int (tt.{v} (θ.toOrderHom i')).as (tt (θ.toOrderHom j')).as =>
        ρ w.1.down w.2.1 w.2.2)).app U c := by
    funext w
    show cv _ w = cv _ w
    obtain ⟨⟨w⟩, hw₁, hw₂⟩ := w
    apply iv_ext
    intro t
    change (stdSimplex.objEquiv (cv ((dir θ.toOrderHom.uliftMap (tt i') (tt j') hij').app U _) _)).toOrderHom t = 1 ↔ _
    rw [dir_val]
    change _ ↔ iv (cv c (ρ w hw₁ hw₂)) t = 1
    rw [hc w hw₁ hw₂ t]
    constructor
    · intro h1
      by_contra hne
      rw [ite_eq_right] at h1
      · exact absurd h1 (by decide)
      · rintro ⟨s, hs, h2⟩
        exact hne ⟨s.1.down, s.2.1, s.2.2, congrArg ULift.down hs, h2⟩
    · rintro ⟨s, hs₁, hs₂, hs, h2⟩
      rw [ite_eq_left ⟨⟨ULift.up s, hs₁, hs₂⟩, congrArg ULift.up hs, h2⟩]
  rw [E_app]
  erw [E_app]
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toData_comp θ.toOrderHom.uliftMap D (tt i') (tt j') hij') U)
    ((reindex (fun w : Int (tt.{v} i').as (tt j').as => ρ' w.1.down w.2.1 w.2.2)).app U c')
  simp only [NatTrans.comp_app] at h2
  erw [h2, ConcreteCategory.comp_apply, hpt]
  rfl

/-! ### Maps of face complexes induced by monotone maps -/

section PullU

universe w

variable {N N' : ℕ} {L : (Δ[N] : SSet.{w}).Subcomplex} {L' : (Δ[N'] : SSet.{w}).Subcomplex}
  {φ : ⦋N'⦌ ⟶ ⦋N⦌} {F : (L' : SSet.{w}) ⟶ (L : SSet.{w})}
  (hF : F ≫ L.ι = L'.ι ≫ SSet.stdSimplex.map φ)

include hF

lemma mem_of_pull {n : ℕ} (e : ⦋n⦌ ⟶ ⦋N'⦌) (he : stdSimplex.objEquiv.symm e ∈ L'.obj (op ⦋n⦌)) :
    stdSimplex.objEquiv.symm (e ≫ φ) ∈ L.obj (op ⦋n⦌) := by
  have := (F.app (op ⦋n⦌) ⟨stdSimplex.objEquiv.symm e, he⟩).2
  have e1 : (F.app (op ⦋n⦌) ⟨stdSimplex.objEquiv.symm e, he⟩).1 = stdSimplex.objEquiv.symm (e ≫ φ) :=
    congrArg (fun g => g.app (op ⦋n⦌) ⟨stdSimplex.objEquiv.symm e, he⟩) hF
  rwa [e1] at this

lemma vert_pull {a : Fin (N' + 1)} (ha : stdSimplex.face {a} ≤ L') : stdSimplex.face {φ.toOrderHom a} ≤ L := by
  have h1 := mem_of_pull hF (SimplexCategory.const ⦋0⦌ ⦋N'⦌ a) (vert_mem L' a ha)
  intro U x hx
  have hx' := (stdSimplex.mem_face_iff _ x).1 hx
  have : x = (Δ[N] : SSet.{w}).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋N'⦌ a ≫ φ)) := by
    apply stdSimplex.objEquiv.injective
    ext k : 3
    exact (Finset.mem_singleton.1 (hx' k))
  rw [this]
  exact L.map _ h1

end PullU

section Pull

variable {N N' : ℕ} {L : (Δ[N] : SSet.{max u v}).Subcomplex} {L' : (Δ[N'] : SSet.{max u v}).Subcomplex}
  {φ : ⦋N'⦌ ⟶ ⦋N⦌} {F : (L' : SSet.{max u v}) ⟶ (L : SSet.{max u v})}
  (hF : F ≫ L.ι = L'.ι ≫ SSet.stdSimplex.map φ) (v : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

include hF

/-- **Coherent simplices of `F ≫ v`.** -/
lemma Ds_pullF {n : ℕ} (e : ⦋n⦌ ⟶ ⦋N'⦌) (he : stdSimplex.objEquiv.symm e ∈ L'.obj (op ⦋n⦌))
    (he' : stdSimplex.objEquiv.symm (e ≫ φ) ∈ L.obj (op ⦋n⦌)) :
    Ds L' (F ≫ v) e he = Ds L v (e ≫ φ) he' := by
  change v.app _ (F.app _ ⟨stdSimplex.objEquiv.symm e, he⟩) = v.app _ ⟨stdSimplex.objEquiv.symm (e ≫ φ), he'⟩
  congr 1
  exact Subtype.ext (congrArg (fun g => g.app (op ⦋n⦌) ⟨stdSimplex.objEquiv.symm e, he⟩) hF)

/-- **Vertex objects of `F ≫ v`.** -/
lemma ob_pullF (a : Fin (N' + 1)) (ha : stdSimplex.face {a} ≤ L') :
    ob L' (F ≫ v) a ha = ob L v (φ.toOrderHom a) (vert_pull hF ha) := by
  have hc : SimplexCategory.const ⦋0⦌ ⦋N'⦌ a ≫ φ = SimplexCategory.const ⦋0⦌ ⦋N⦌ (φ.toOrderHom a) := by
    ext i : 3; rfl
  unfold ob
  rw [Ds_pullF hF v _ _ (mem_of_pull hF _ (vert_mem L' a ha)), Ds_congr hc _ (vert_mem L _ (vert_pull hF ha))]

/-- **Interval maps of `F ≫ v`**: the interval maps of `v` on the image intervals, read in
direct-image coordinates. -/
theorem Iv_pull (a b : Fin (N' + 1)) (M : Finset (Fin (N' + 1))) (h : IAdm L' a b M) (M'' : Finset (Fin (N + 1)))
    (h'' : IAdm L (φ.toOrderHom a) (φ.toOrderHom b) M'')
    (hM : ∀ k, k ∈ M'' ↔ (∃ s ∈ M, φ.toOrderHom s = k) ∧ φ.toOrderHom a < k ∧ k < φ.toOrderHom b)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (c'' : (Cb.{v} M'').obj U)
    (hc : ∀ k (hk : k ∈ M'') t, iv (cv c'' (crd k hk)) t = 1 ↔
      ∃ s, ∃ hs : s ∈ M, φ.toOrderHom s = k ∧ iv (cv c (crd s hs)) t = 1) :
    (Iv L' (F ≫ v) a b M h).app U c =
      (eqToHom (homEq (ob_pullF hF v a h.va).symm (ob_pullF hF v b h.vb).symm)).app U
        ((Iv L v (φ.toOrderHom a) (φ.toOrderHom b) M'' h'').app U c'') := by
  classical
  set e := ev a b M
  set e'' := ev (φ.toOrderHom a) (φ.toOrderHom b) M''
  -- the image of each vertex of `e`
  have himg : ∀ k, (e ≫ φ).toOrderHom k ∈ Fv (φ.toOrderHom a) (φ.toOrderHom b) M'' := by
    intro k
    have hk := ev_mem a b M k
    change φ.toOrderHom (e.toOrderHom k) ∈ _
    rcases Finset.mem_insert.1 hk with hk | hk
    · rw [hk]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hk with hk | hk
    · rw [hk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have h1 := φ.toOrderHom.monotone (h.btw _ hk).1.le
      have h2 := φ.toOrderHom.monotone (h.btw _ hk).2.le
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hM _).2 ⟨⟨_, hk, rfl⟩, h1, h2⟩))
        · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [← h1]; exact Finset.mem_insert_self _ _
  let sf : Fin ((Fv a b M).card - 1 + 1) → Fin ((Fv (φ.toOrderHom a) (φ.toOrderHom b) M'').card - 1 + 1) :=
    fun k => (ev_surj _ _ _ (himg k)).choose
  have hsf : ∀ k, e''.toOrderHom (sf k) = (e ≫ φ).toOrderHom k := fun k => (ev_surj _ _ _ (himg k)).choose_spec
  have hsfm : Monotone sf := by
    intro k k' hkk'
    have := (e ≫ φ).toOrderHom.monotone hkk'
    rw [← hsf, ← hsf] at this
    exact (ev_strictMono _ _ _).le_iff_le.1 this
  let θ : ⦋(Fv a b M).card - 1⦌ ⟶ ⦋(Fv (φ.toOrderHom a) (φ.toOrderHom b) M'').card - 1⦌ :=
    SimplexCategory.Hom.mk ⟨sf, hsfm⟩
  have hθe : θ ≫ e'' = e ≫ φ := by
    ext k : 3
    exact hsf k
  have hθ0 : θ.toOrderHom 0 = 0 := by
    apply (ev_strictMono _ _ _).injective
    change e''.toOrderHom (sf 0) = _
    rw [hsf, ev_zero h'']
    change φ.toOrderHom (e.toOrderHom 0) = _
    rw [ev_zero h]
  have hθl : θ.toOrderHom (Fin.last _) = Fin.last _ := by
    apply (ev_strictMono _ _ _).injective
    change e''.toOrderHom (sf _) = _
    rw [hsf, ev_last h'']
    change φ.toOrderHom (e.toOrderHom _) = _
    rw [ev_last h]
  have he1 : stdSimplex.objEquiv.symm (e ≫ φ) ∈ L.obj (op ⦋(Fv a b M).card - 1⦌) := mem_of_pull hF e (ev_memL h)
  have he2 : stdSimplex.objEquiv.symm (θ ≫ e'') ∈ L.obj (op ⦋(Fv a b M).card - 1⦌) := by rw [hθe]; exact he1
  have hD : Ds L' (F ≫ v) e (ev_memL h) = (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{v}
      (Ds L v e'' (ev_memL h'')) :=
    (Ds_pullF hF v e (ev_memL h) he1).trans ((Ds_congr hθe.symm he1 he2).trans (Ds_pull e'' (ev_memL h'') θ he2))
  have hX : (Ds L v e'' (ev_memL h'')).obj (tt (θ.toOrderHom 0)) = ob L' (F ≫ v) a h.va := by
    rw [hθ0, ev_obj_zero h'', ob_pullF hF v a h.va]
  have hY : (Ds L v e'' (ev_memL h'')).obj (tt (θ.toOrderHom (Fin.last _))) = ob L' (F ≫ v) b h.vb := by
    rw [hθl, ev_obj_last h'', ob_pullF hF v b h.vb]
  rw [Iv_app, E_congr_D hD _ _ _ _ (ev_obj_zero h) (ev_obj_last h) hX hY]
  rw [E_dir (Ds L v e'' (ev_memL h'')) θ 0 (Fin.last _) (Fin.zero_le _) _
    (fun w h₁ h₂ => crd (e''.toOrderHom w) (ev_inner h'' w (hθ0 ▸ h₁) (hθl ▸ h₂))) hX hY c c'']
  · rw [E_congr (Ds L v e'' (ev_memL h'')) hθ0 hθl _ (Fin.zero_le _) _
      (fun w h₁ h₂ => crd (e''.toOrderHom w) (ev_inner h'' w h₁ h₂)) (fun _ _ _ _ _ => rfl) hX hY
      ((ev_obj_zero h'').trans (ob_pullF hF v a h.va).symm) ((ev_obj_last h'').trans (ob_pullF hF v b h.vb).symm)]
    rw [Iv_app, E_app, E_app]
    exact (eqToHom_app_trans _ _ _).symm
  · intro w h₁ h₂ t
    rw [hc]
    constructor
    · rintro ⟨s, hs, hsw, h1⟩
      obtain ⟨k, hk₁, hk₂, hk⟩ := Fv_mem_inner h hs
      refine ⟨k, hk₁, hk₂, ?_, ?_⟩
      · apply (ev_strictMono _ _ _).injective
        change e''.toOrderHom (sf k) = _
        rw [hsf]
        change φ.toOrderHom (e.toOrderHom k) = _
        rw [hk, hsw]
      · change iv (cv c (crd _ (ev_inner h k hk₁ hk₂))) t = 1
        rw [← h1]
        exact congrArg (fun x => iv x t) (cv_crd_congr c hk _ _)
    · rintro ⟨k, hk₁, hk₂, hkw, h1⟩
      refine ⟨e.toOrderHom k, ev_inner h k hk₁ hk₂, ?_, h1⟩
      change (e ≫ φ).toOrderHom k = _
      rw [← hsf]
      exact congrArg _ hkw

end Pull

end SufComma

end StableAdams.SectionedFibrationClassification
