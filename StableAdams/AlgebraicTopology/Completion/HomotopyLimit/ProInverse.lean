module

public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProKernel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.AugmentationKernelHomology
import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pro-inverses on homology, and the reduced free functor on weak equivalences

* `Hm_comp`, `Hm_naturality`: functoriality of Moore homology maps.
* `ProInverseAt β n j j' f h`: `h : H_n(E j') → H_n(D j)` is an inverse of `H_n(β)` up to the
  transition maps along `f : j' ⟶ j`.
* **`exists_proInverse`**: `ProKerZero β n` and `ProCokerZero β n` give such an `h` over a
  refinement of every `j` (built linearly from `quotKerEquivRange`, without choice of preimages);
  `ProInverseAt.refine`: stability under further refinement.
* **`exists_proInverse_upTo`**: over a thin cofiltered index, one refinement serves finitely many
  degrees `≤ m` at once.
* **`Hm_KMap_bijective_of_HH`**: if `H_n(f; k)` is bijective, so is the Moore homology map of
  `KMap f : KMod k X ⟶ KMod k Y` (through the representatives `clsOf_eq_iff_hcls`,
  `clsOf₀_eq_iff_hcls`).
* **`Hm_KMap_Umap_bijective`**: the reduced free functor `M ↦ KMod k (U M)` sends a map of
  simplicial `k`-vector spaces whose normalized Moore complex map is a quasi-isomorphism to a Moore
  homology isomorphism in every degree.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology

section proInverse

variable {R : Type u} [Ring R]

lemma Hm_comp {A B C : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    Hm (f ≫ g) n = Hm g n ∘ₗ Hm f n := by
  rw [Hm, Functor.map_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]

variable {I : Type u₁} [Category.{v₁} I] {D E : I ⥤ SimplicialObject (ModuleCat.{w} R)} (β : D ⟶ E)

lemma Hm_naturality (n : ℕ) {j j' : I} (g : j' ⟶ j) :
    Hm (β.app j) n ∘ₗ Hm (D.map g) n = Hm (E.map g) n ∘ₗ Hm (β.app j') n := by
  rw [← Hm_comp, ← Hm_comp, β.naturality]

lemma Hm_naturality_apply (n : ℕ) {j j' : I} (g : j' ⟶ j) (c : (moore (D.obj j')).homology n) :
    Hm (β.app j) n (Hm (D.map g) n c) = Hm (E.map g) n (Hm (β.app j') n c) :=
  LinearMap.congr_fun (Hm_naturality β n g) c

/-- **`h` inverts `H_n(β)` up to the transition maps along `f`.** -/
def ProInverseAt (n : ℕ) (j j' : I) (f : j' ⟶ j)
    (h : (moore (E.obj j')).homology n →ₗ[R] (moore (D.obj j)).homology n) : Prop :=
  h ∘ₗ Hm (β.app j') n = Hm (D.map f) n ∧ Hm (β.app j) n ∘ₗ h = Hm (E.map f) n

/-- **A pro-inverse on homology from pro-vanishing kernel and cokernel.** -/
theorem exists_proInverse (n : ℕ) (hk : ProKerZero β n) (hc : ProCokerZero β n) (j : I) :
    ∃ (j' : I) (f : j' ⟶ j) (h : (moore (E.obj j')).homology n →ₗ[R] (moore (D.obj j)).homology n),
      ProInverseAt β n j j' f h := by
  obtain ⟨j₂, f₂, hk₂⟩ := hk j
  obtain ⟨j₃, f₃, hc₃⟩ := hc j₂
  let φ := Hm (β.app j₂) n
  have hle : LinearMap.ker φ ≤ LinearMap.ker (Hm (D.map f₂) n) := fun c hc => hk₂ c hc
  let ρb := (LinearMap.ker φ).liftQ (Hm (D.map f₂) n) hle
  let σ : (moore (E.obj j₃)).homology n →ₗ[R] LinearMap.range φ :=
    (Hm (E.map f₃) n).codRestrict (LinearMap.range φ) fun d => by
      obtain ⟨c, hc⟩ := hc₃ d
      exact ⟨c, hc⟩
  let e := φ.quotKerEquivRange
  refine ⟨j₃, f₃ ≫ f₂, ρb ∘ₗ e.symm.toLinearMap ∘ₗ σ, ?_, ?_⟩
  · refine LinearMap.ext fun c => ?_
    have h1 : σ (Hm (β.app j₃) n c) = e (Submodule.Quotient.mk (Hm (D.map f₃) n c)) := by
      apply Subtype.ext
      change Hm (E.map f₃) n (Hm (β.app j₃) n c) = φ (Hm (D.map f₃) n c)
      exact (Hm_naturality_apply β n f₃ c).symm
    change ρb (e.symm (σ (Hm (β.app j₃) n c))) = _
    rw [h1, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply, Functor.map_comp, Hm_comp]
    rfl
  · refine LinearMap.ext fun d => ?_
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e.symm (σ d))
    have hφ : φ x = Hm (E.map f₃) n d := by
      have := congrArg Subtype.val (congrArg e hx)
      rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivRange_apply_mk] at this
      exact this
    change Hm (β.app j) n (ρb (e.symm (σ d))) = _
    rw [← hx, Submodule.liftQ_apply, Hm_naturality_apply, hφ, Functor.map_comp, Hm_comp]
    rfl

/-- Pro-inverses persist under refinement. -/
lemma ProInverseAt.refine {n : ℕ} {j j' j'' : I} {f : j' ⟶ j}
    {h : (moore (E.obj j')).homology n →ₗ[R] (moore (D.obj j)).homology n}
    (hh : ProInverseAt β n j j' f h) (g : j'' ⟶ j') :
    ProInverseAt β n j j'' (g ≫ f) (h ∘ₗ Hm (E.map g) n) := by
  refine ⟨?_, ?_⟩
  · rw [LinearMap.comp_assoc, ← Hm_naturality, ← LinearMap.comp_assoc, hh.1, ← Hm_comp,
      ← Functor.map_comp]
  · rw [← LinearMap.comp_assoc, hh.2, ← Hm_comp, ← Functor.map_comp]

variable [Quiver.IsThin I] [IsCofiltered I]

/-- **One refinement inverts `H_i(β)` for all `i ≤ m`.** -/
theorem exists_proInverse_upTo (m : ℕ) (hβ : ∀ i ≤ m, ProKerZero β i ∧ ProCokerZero β i) (j : I) :
    ∃ (j' : I) (f : j' ⟶ j) (h : ∀ i : Fin (m + 1),
      (moore (E.obj j')).homology i →ₗ[R] (moore (D.obj j)).homology i),
      ∀ i : Fin (m + 1), ProInverseAt β i j j' f (h i) := by
  have hex := fun i : Fin (m + 1) =>
    exists_proInverse β i (hβ i (Nat.lt_succ_iff.1 i.2)).1 (hβ i (Nat.lt_succ_iff.1 i.2)).2 j
  choose j' f h hh using hex
  obtain ⟨j'', f'', hj''⟩ := exists_common j j'
  refine ⟨j'', f'', fun i => h i ∘ₗ Hm (E.map (hj'' i).some) i, fun i => ?_⟩
  have hf : f'' = (hj'' i).some ≫ f i := Subsingleton.elim _ _
  rw [hf]
  exact (hh i).refine β _

end proInverse

section reducedFree

open StableAdams.ArithmeticFractureSquare.FieldDuality StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.ReducedFree
  StableAdams.ArithmeticFractureSquare.Affine AffineFree

variable {k : Type u} [Field k]

/-- **A homology isomorphism of simplicial sets gives a Moore homology isomorphism of the
augmentation kernels.** -/
theorem Hm_KMap_bijective_of_HH {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (hf : Function.Bijective (HHmap k f n)) : Function.Bijective (Hm (KMap (R := k) f) n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun d => ?_⟩
  · cases n with
    | zero =>
      obtain ⟨y, rfl⟩ := clsOf₀_surjective c
      rw [homologyMap_clsOf₀, ← clsOf₀_zero, clsOf₀_eq_iff_hcls] at hc
      rw [← clsOf₀_zero, clsOf₀_eq_iff_hcls]
      have h1 : HHmap k f 0 (hcls X 0 (kv y) (mem_Z_zero _ _)) = 0 := by
        rw [hcls_natural f 0 (kv y) _ (mem_Z_zero _ _)]
        exact hc.trans (hcls_zero _ 0)
      exact (hf.1 (h1.trans (map_zero _).symm)).trans (hcls_zero _ 0).symm
    | succ q =>
      obtain ⟨y, hy, rfl⟩ := clsOf_surjective c
      rw [homologyMap_clsOf _ y hy (cyc_map _ hy), ← clsOf_zero, clsOf_eq_iff_hcls] at hc
      rw [← clsOf_zero, clsOf_eq_iff_hcls]
      have h1 : HHmap k f (q + 1) (hcls X (q + 1) (kv y) (kv_mem_Z _ q y hy)) = 0 := by
        rw [hcls_natural f (q + 1) (kv y) _ (Fmap_mem_Z _ _ _ (kv_mem_Z _ q y hy))]
        exact hc.trans (hcls_zero _ _)
      exact (hf.1 (h1.trans (map_zero _).symm)).trans (hcls_zero _ _).symm
  · cases n with
    | zero =>
      obtain ⟨y, rfl⟩ := clsOf₀_surjective d
      obtain ⟨c', hc'⟩ := hf.2 (hcls Y 0 (kv y) (mem_Z_zero _ _))
      obtain ⟨z, hz, rfl⟩ := hcls_surjective X 0 c'
      rw [hcls_natural f 0 z hz (mem_Z_zero _ _), hcls_eq_iff] at hc'
      obtain ⟨w, hw⟩ := hc'
      have hzK : aug k z = 0 := by
        have h1 := aug_altD_one Y w
        rw [hw, aug_sub', aug_Fmap, kv_aug, sub_zero] at h1
        exact h1
      refine ⟨clsOf₀ (KMod k X) (mkK z hzK), ?_⟩
      rw [homologyMap_clsOf₀, clsOf₀_eq_iff_hcls, hcls_eq_iff]
      exact ⟨w, hw⟩
    | succ q =>
      obtain ⟨y, hy, rfl⟩ := clsOf_surjective d
      obtain ⟨c', hc'⟩ := hf.2 (hcls Y (q + 1) (kv y) (kv_mem_Z _ q y hy))
      obtain ⟨x, hx, rfl⟩ := exists_moore_rep X q c'
      refine ⟨clsOf (KMod k X) x hx, ?_⟩
      rw [homologyMap_clsOf _ x hx (cyc_map _ hx), clsOf_eq_iff_hcls]
      rw [hcls_natural f (q + 1) (kv x) _ (Fmap_mem_Z _ _ _ (kv_mem_Z _ q x hx))] at hc'
      exact hc'

/-- **The reduced free functor on simplicial vector spaces preserves Moore homology
isomorphisms.** -/
theorem Hm_KMap_Umap_bijective {M M' : SimplicialObject (ModuleCat.{u} k)} (g : M ⟶ M')
    (hg : QuasiIso ((normalizedMooreComplex (ModuleCat.{u} k)).map g)) (n : ℕ) :
    Function.Bijective (Hm (KMap (R := k) (Umap g)) n) := by
  have hW : SSetW.IsWeakEquivalence (Umap g) := isWeakEquivalence_of_quasiIso g
  have hq := quasiIso_chainComplexMap_of_weakEquivalence (Umap g) hW k
  have hH : Function.Bijective (HHmap k (Umap g) n) :=
    (StableAdams.ArithmeticFractureSquare.BKModP.isIso_homologyMap_iff_bijective_Hmap _ n).1
      ((quasiIsoAt_iff_isIso_homologyMap _ n).1 (hq.quasiIsoAt n))
  exact Hm_KMap_bijective_of_HH _ n hH

end reducedFree

end HolimTot

end StableAdams.EtaleHomotopyType
