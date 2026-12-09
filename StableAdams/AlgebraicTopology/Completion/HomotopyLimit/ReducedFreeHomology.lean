module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.AcyclicCone
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProKernel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.NullHomotopy
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProInverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps with equal homology have equal homology after the reduced free functor

Let `Φ M = KMod k (U M)` for simplicial `k`-vector spaces. For `u v : M ⟶ M'` inducing the same
Moore homology maps in every degree, `Φ u` and `Φ v` do as well:

* the difference `w = N u - N v` is null-homotopic (`exists_nullHomotopy`), and the homotopy is a
  chain map `coneΘ : cone(N M) ⟶ N M'` with `coneι ≫ coneΘ = w`;
* the cylinder `B = N M ⊞ cone(N M)` has `biprod.fst` a quasi-isomorphism (the cone is acyclic),
  and two sections `inl`, `inl + coneι ≫ inr`; the map `fst ≫ N v + snd ≫ coneΘ` restricts to
  `N v` and `N u`;
* through the Dold–Kan equivalence these become simplicial maps, and `Φ` of the projection is a
  homology isomorphism (`Hm_KMap_Umap_bijective`), so `Φ` of the two sections agree on homology.

* `ΦH`, `ΦH_comp`, `ΦH_id`: the homology of `Φ`, functorially;
* `coneΘ`, `coneι_coneΘ`; `isIso_homologyMap_fst`;
* **`ΦH_eq_of_Hm_eq`**.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology Limits

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution

variable {k : Type u} [Field k]

section cone

variable {C D : ChainComplex (ModuleCat.{u} k) ℕ} (w : C ⟶ D) (H : ∀ i, C.X i →ₗ[k] D.X (i + 1))
  (h0 : ∀ x, (w.f 0).hom x = (D.d 1 0).hom (H 0 x))
  (hs : ∀ i x, (w.f (i + 1)).hom x =
    (D.d (i + 2) (i + 1)).hom (H (i + 1) x) + H i ((C.d (i + 1) i).hom x))

/-- The components of the chain map out of the cone. -/
def coneΘf (n : ℕ) : (coneC C).X n ⟶ D.X n :=
  match n with
  | 0 => w.f 0
  | n + 1 => ModuleCat.ofHom (LinearMap.coprod (w.f (n + 1)).hom (H n))

include h0 hs in
/-- **The null-homotopy as a chain map out of the cone.** -/
def coneΘ : coneC C ⟶ D :=
  ChainComplex.ofHom (coneΘf w H) fun i => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (D.d (i + 1) i).hom ((coneΘf w H (i + 1)).hom x) =
      (coneΘf w H i).hom (((coneC C).d (i + 1) i).hom x)
    rw [coneC_d]
    obtain ⟨a, b⟩ := x
    cases i with
    | zero =>
      change (D.d 1 0).hom ((w.f 1).hom a + H 0 b) = (w.f 0).hom ((C.d 1 0).hom a + b)
      rw [map_add, map_add, comm_apply, h0 b]
    | succ i =>
      change (D.d (i + 2) (i + 1)).hom ((w.f (i + 2)).hom a + H (i + 1) b) =
        (w.f (i + 1)).hom ((C.d (i + 2) (i + 1)).hom a + b) + H i (-(C.d (i + 1) i).hom b)
      rw [map_add, map_add, comm_apply, hs i b, map_neg]
      abel

include h0 hs in
lemma coneι_coneΘ : coneι C ≫ coneΘ w H h0 hs = w := by
  ext n x : 3
  cases n with
  | zero => rfl
  | succ n =>
    change (w.f (n + 1)).hom x + H n 0 = (w.f (n + 1)).hom x
    rw [map_zero, add_zero]

end cone

section cylinder

variable (C : ChainComplex (ModuleCat.{u} k) ℕ)

/-- **The projection of the cylinder `C ⊞ cone C` is a homology isomorphism.** -/
lemma isIso_homologyMap_fst (i : ℕ) :
    IsIso (HomologicalComplex.homologyMap (biprod.fst : C ⊞ coneC C ⟶ C) i) := by
  refine ⟨⟨HomologicalComplex.homologyMap (biprod.inl : C ⟶ C ⊞ coneC C) i, ?_, ?_⟩⟩
  · have h1 : HomologicalComplex.homologyMap (biprod.snd : C ⊞ coneC C ⟶ coneC C) i ≫
        HomologicalComplex.homologyMap (biprod.inr : coneC C ⟶ C ⊞ coneC C) i = 0 := by
      have := coneC_homology_subsingleton C i
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change (HomologicalComplex.homologyMap (biprod.inr : coneC C ⟶ C ⊞ coneC C) i).hom
        ((HomologicalComplex.homologyMap (biprod.snd : C ⊞ coneC C ⟶ coneC C) i).hom x) = 0
      rw [Subsingleton.elim ((HomologicalComplex.homologyMap
        (biprod.snd : C ⊞ coneC C ⟶ coneC C) i).hom x) 0, map_zero]
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_id]
    rw [← biprod.total, HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp, h1, add_zero]
  · rw [← HomologicalComplex.homologyMap_comp, biprod.inl_fst, HomologicalComplex.homologyMap_id]

end cylinder

/-- The homology of the reduced free functor `Φ M = KMod k (U M)` on a map. -/
abbrev ΦH {M M' : SimplicialObject (ModuleCat.{u} k)} (f : M ⟶ M') (i : ℕ) :=
  Hm (KMap (R := k) (Umap f)) i

lemma ΦH_comp {M M' M'' : SimplicialObject (ModuleCat.{u} k)} (f : M ⟶ M') (g : M' ⟶ M'')
    (i : ℕ) : ΦH (f ≫ g) i = ΦH g i ∘ₗ ΦH f i := by
  rw [ΦH, ΦH, ΦH, ← Hm_comp, ← KMap_comp]
  rfl

lemma ΦH_id (M : SimplicialObject (ModuleCat.{u} k)) (i : ℕ) : ΦH (𝟙 M) i = LinearMap.id := by
  have : Umap (𝟙 M) = 𝟙 _ := rfl
  rw [ΦH, this, KMap_id, Hm, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  rfl

/-- **Maps of simplicial vector spaces with equal Moore homology maps have equal homology after
the reduced free functor.** -/
theorem ΦH_eq_of_Hm_eq {M M' : SimplicialObject (ModuleCat.{u} k)} (u v : M ⟶ M')
    (h : ∀ i, Hm u i = Hm v i) (i : ℕ) : ΦH u i = ΦH v i := by
  let N := (dkE (R := k)).functor
  let C := N.obj M
  let w : C ⟶ N.obj M' := N.map u - N.map v
  have hw : ∀ i, (HomologicalComplex.homologyMap w i).hom = 0 := fun i => by
    rw [HomologicalComplex.homologyMap_sub, ModuleCat.hom_sub]
    change Hm u i - Hm v i = 0
    rw [h i, sub_self]
  obtain ⟨H, h0, hs⟩ := exists_nullHomotopy w hw
  let Θ := coneΘ w H h0 hs
  let Bc := C ⊞ coneC C
  let ε := (dkE (R := k)).counitIso.app Bc
  let p : (dkE (R := k)).inverse.obj Bc ⟶ M := N.preimage (ε.hom ≫ biprod.fst)
  let i₀ : M ⟶ (dkE (R := k)).inverse.obj Bc := N.preimage (biprod.inl ≫ ε.inv)
  let i₁ : M ⟶ (dkE (R := k)).inverse.obj Bc :=
    N.preimage ((biprod.inl + coneι C ≫ biprod.inr) ≫ ε.inv)
  let K : (dkE (R := k)).inverse.obj Bc ⟶ M' :=
    N.preimage (ε.hom ≫ (biprod.fst ≫ N.map v + biprod.snd ≫ Θ))
  have hp0 : i₀ ≫ p = 𝟙 M := N.map_injective (by
    rw [N.map_comp, N.map_preimage, N.map_preimage, N.map_id, Category.assoc,
      ε.inv_hom_id_assoc, biprod.inl_fst])
  have hp1 : i₁ ≫ p = 𝟙 M := N.map_injective (by
    rw [N.map_comp, N.map_preimage, N.map_preimage, N.map_id, Category.assoc,
      ε.inv_hom_id_assoc, Preadditive.add_comp, biprod.inl_fst, Category.assoc, biprod.inr_fst,
      Limits.comp_zero, add_zero])
  have hK0 : i₀ ≫ K = v := N.map_injective (by
    rw [N.map_comp, N.map_preimage, N.map_preimage, Category.assoc, ε.inv_hom_id_assoc,
      Preadditive.comp_add, biprod.inl_fst_assoc, biprod.inl_snd_assoc, Limits.zero_comp,
      add_zero])
  have hK1 : i₁ ≫ K = u := N.map_injective (by
    rw [N.map_comp, N.map_preimage, N.map_preimage, Category.assoc, ε.inv_hom_id_assoc,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, biprod.inl_fst_assoc,
      biprod.inl_snd_assoc, Limits.zero_comp, add_zero, Category.assoc, biprod.inr_fst_assoc,
      Limits.zero_comp, Limits.comp_zero, zero_add, Category.assoc, biprod.inr_snd_assoc,
      coneι_coneΘ]
    change N.map v + (N.map u - N.map v) = N.map u
    abel)
  have hpq : QuasiIso (N.map p) := by
    rw [N.map_preimage]
    have : QuasiIso (biprod.fst : Bc ⟶ C) :=
      ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2 (isIso_homologyMap_fst C i)⟩
    infer_instance
  have hpb := Hm_KMap_Umap_bijective p hpq i
  have e0 := ΦH_comp i₀ p i
  have e1 := ΦH_comp i₁ p i
  rw [hp0, ΦH_id] at e0
  rw [hp1, ΦH_id] at e1
  have hi : ΦH i₀ i = ΦH i₁ i := LinearMap.ext fun x => hpb.1 (by
    change (ΦH p i ∘ₗ ΦH i₀ i) x = (ΦH p i ∘ₗ ΦH i₁ i) x
    rw [← e0, ← e1])
  rw [← hK0, ← hK1, ΦH_comp, ΦH_comp, hi]

end HolimTot

end StableAdams.EtaleHomotopyType
