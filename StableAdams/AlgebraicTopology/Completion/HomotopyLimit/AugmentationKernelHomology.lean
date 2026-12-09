module

public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
public import Mathlib.AlgebraicTopology.DoldKan.PInfty
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProKernel
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unnormalized chains versus Moore homology of augmentation kernels

For a simplicial set `X` and a field `k`, the homology `HH k X n` of `C_*(X; k)` and the Moore
homology of the augmentation-kernel simplicial module `KMod k X` (the stage `0` of the affine
resolution) agree in positive degrees, and in degree `0` the latter is the augmentation kernel.
The comparison is made on representatives:

* `faces_PInfty`, `PInfty_apply_of_faces`, `altD_apply_of_faces`: the normalizing projection
  `P∞` of the Dold–Kan correspondence, elementwise;
* `mooreBoundary_of_altBoundary_succ`/`_zero`: an alternating boundary of a normalized element is a
  Moore boundary; `normalize_cycle`: every alternating cycle is homologous to one all of whose faces
  vanish (through `homotopyPInftyToId`);
* `clsOf_eq_iff_hcls`, `clsOf₀_eq_iff_hcls`: equality of Moore classes in `KMod k X` is equality
  of the classes in `HH k X n`;
* **`proKerZero_kStage_zero`**, **`proCokerZero_kStage_zero`**: uniform pro-isomorphisms on `HH`
  give the premises `ProKerZero`/`ProCokerZero` of the stage `0` map `kStageMap α 0`.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology AlgebraicGeometry Finsupp HomotopicalAlgebra
  StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology HoLim

section normalize

open AlgebraicTopology.DoldKan

variable {R : Type u} [Ring R] (G : SimplicialObject (ModuleCat.{u} R))

lemma altD_apply (q : ℕ) (u : G _⦋q + 1⦌) :
    ((AlternatingFaceMapComplex.obj G).d (q + 1) q).hom u =
      ∑ i : Fin (q + 2), ((-1 : ℤ) ^ (i : ℕ)) • (G.δ i).hom u := by
  rw [AlternatingFaceMapComplex.obj_d_eq, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]

lemma altD_apply_of_faces (q : ℕ) (u : G _⦋q + 1⦌) (hu : ∀ j : Fin (q + 1), (G.δ j.succ).hom u = 0) :
    ((AlternatingFaceMapComplex.obj G).d (q + 1) q).hom u = (G.δ 0).hom u := by
  rw [altD_apply, Fin.sum_univ_succ]
  simp only [hu, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_smul]

lemma faces_PInfty (q : ℕ) (w : G _⦋q + 1⦌) (j : Fin (q + 1)) :
    (G.δ j.succ).hom (((PInfty (X := G)).f (q + 1)).hom w) = 0 := by
  have h := HigherFacesVanish.of_P (X := G) (q + 1) q j (by omega)
  have h' := congrArg (fun ψ => ψ.hom w) h
  rw [PInfty_f]
  simpa using h'

lemma PInfty_apply_of_faces (q : ℕ) (y : G _⦋q + 1⦌) (hy : ∀ j : Fin (q + 1), (G.δ j.succ).hom y = 0) :
    (((PInfty (X := G)).f (q + 1)).hom y) = y := by
  let φ : ModuleCat.of R R ⟶ G _⦋q + 1⦌ := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)
  have v : HigherFacesVanish (q + 1) φ := fun j _ => by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (G.δ j.succ).hom (φ.hom 1) = 0
    simp only [φ, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]
    exact hy j
  have h := congrArg (fun ψ => ψ.hom 1) v.comp_P_eq_self
  simp only [φ, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.toSpanSingleton_apply, one_smul] at h
  rw [PInfty_f]
  exact h

lemma PInfty_comm_apply (q : ℕ) (w : G _⦋q + 1⦌) :
    ((AlternatingFaceMapComplex.obj G).d (q + 1) q).hom (((PInfty (X := G)).f (q + 1)).hom w) =
      ((PInfty (X := G)).f q).hom (((AlternatingFaceMapComplex.obj G).d (q + 1) q).hom w) := by
  have h := congrArg (fun ψ => ψ.hom w) ((PInfty (X := G)).comm (q + 1) q)
  simpa using h

/-- **An alternating boundary of a normalized element is a Moore boundary** (positive degree). -/
lemma mooreBoundary_of_altBoundary_succ (q : ℕ) (y : G _⦋q + 1⦌)
    (hy : ∀ j : Fin (q + 1), (G.δ j.succ).hom y = 0) (w : G _⦋q + 2⦌)
    (hw : ((AlternatingFaceMapComplex.obj G).d (q + 2) (q + 1)).hom w = y) :
    ∃ u : G _⦋q + 2⦌, (∀ j : Fin (q + 2), (G.δ j.succ).hom u = 0) ∧ (G.δ 0).hom u = y := by
  refine ⟨((PInfty (X := G)).f (q + 2)).hom w, faces_PInfty G (q + 1) w, ?_⟩
  rw [← altD_apply_of_faces G (q + 1) _ (faces_PInfty G (q + 1) w), PInfty_comm_apply, hw,
    PInfty_apply_of_faces G q y hy]

/-- **An alternating boundary is a Moore boundary** (degree `0`). -/
lemma mooreBoundary_of_altBoundary_zero (y : G _⦋0⦌) (w : G _⦋1⦌)
    (hw : ((AlternatingFaceMapComplex.obj G).d 1 0).hom w = y) :
    ∃ u : G _⦋1⦌, (G.δ 1).hom u = 0 ∧ (G.δ 0).hom u = y := by
  refine ⟨((PInfty (X := G)).f 1).hom w, faces_PInfty G 0 w 0, ?_⟩
  rw [← altD_apply_of_faces G 0 _ (fun j => faces_PInfty G 0 w j), PInfty_comm_apply, hw]
  rfl

/-- **Every alternating cycle is homologous to one all of whose faces vanish.** -/
lemma normalize_cycle (q : ℕ) (z : G _⦋q + 1⦌)
    (hz : ((AlternatingFaceMapComplex.obj G).d (q + 1) q).hom z = 0) :
    ∃ (z' : G _⦋q + 1⦌) (w : G _⦋q + 2⦌), (∀ i : Fin (q + 2), (G.δ i).hom z' = 0) ∧
      z' = (show G _⦋q + 1⦌ from ((AlternatingFaceMapComplex.obj G).d (q + 2) (q + 1)).hom w) + z := by
  let h := (homotopyPInftyToId (X := G))
  refine ⟨((PInfty (X := G)).f (q + 1)).hom z, (h.hom (q + 1) (q + 2)).hom z, fun i => ?_, ?_⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rw [← altD_apply_of_faces G q _ (faces_PInfty G q z), PInfty_comm_apply, hz, map_zero]
    · exact faces_PInfty G q z i
  · have hc := congrArg (fun ψ => ψ.hom z) (h.comm (q + 1))
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (q + 2) (q + 1) from rfl)] at hc
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_coe, id_eq] at hc
    rw [hc, hz, map_zero, zero_add]

end normalize

section sset

open StableAdams.ArithmeticFractureSquare.FieldDuality StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.ReducedFree
  StableAdams.ArithmeticFractureSquare.Affine AffineFree

variable {k : Type u} [Field k]

/-- The alternating chain complex of `k[X]`. -/
abbrev AC (k : Type u) [Field k] (X : SSet.{u}) : ChainComplex (ModuleCat.{u} k) ℕ :=
  AlternatingFaceMapComplex.obj (F k X)

lemma fdHmap_id (C : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap (𝟙 C) n = LinearMap.id :=
  LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- `H_n(k[X]) ≃ HH k X n` through `chainIso`. -/
def cI (X : SSet.{u}) (n : ℕ) : H (AC k X) n ≃ₗ[k] HH k X n :=
  LinearEquiv.ofLinearMap (Hmap (chainIso k X).hom n) (Hmap (chainIso k X).inv n)
    (by rw [← fdHmap_comp, Iso.inv_hom_id, fdHmap_id])
    (by rw [← fdHmap_comp, Iso.hom_inv_id, fdHmap_id])

lemma cI_natural {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) (c : H (AC k X) n) :
    HHmap k f n (cI X n c) =
      cI Y n (Hmap ((alternatingFaceMapComplex (ModuleCat.{u} k)).map (Fmap k f)) n c) := by
  change (Hmap (SSet.chainComplexMap f (ModuleCat.of k k)) n ∘ₗ Hmap (chainIso k X).hom n) c =
    (Hmap (chainIso k Y).hom n ∘ₗ Hmap ((alternatingFaceMapComplex (ModuleCat.{u} k)).map
      (Fmap k f)) n) c
  rw [← fdHmap_comp, ← fdHmap_comp, chainIso_comm]

lemma mem_Z_zero (X : SSet.{u}) (z : (AC k X).X 0) : z ∈ Z (AC k X) 0 := by
  change ((AC k X).d 0 (0 - 1)).hom z = 0
  rw [(AC k X).shape 0 (0 - 1) (by simp)]
  rfl

lemma mem_Z_succ (X : SSet.{u}) (q : ℕ) (z : (AC k X).X (q + 1)) :
    z ∈ Z (AC k X) (q + 1) ↔ ((AC k X).d (q + 1) q).hom z = 0 := LinearMap.mem_ker

lemma mem_Z_of_faces (X : SSet.{u}) (q : ℕ) (z : (AC k X).X (q + 1))
    (hz : ∀ i : Fin (q + 2), ((F k X).δ i).hom z = 0) : z ∈ Z (AC k X) (q + 1) := by
  rw [mem_Z_succ]
  change ((AlternatingFaceMapComplex.obj (F k X)).d (q + 1) q).hom z = 0
  rw [altD_apply]
  simp only [hz, smul_zero, Finset.sum_const_zero]

/-- The class in `HH k X n` of an alternating cycle of `k[X]`. -/
def hcls (X : SSet.{u}) (n : ℕ) (z : (AC k X).X n) (hz : z ∈ Z (AC k X) n) : HH k X n :=
  cI X n (Submodule.Quotient.mk ⟨z, hz⟩)

lemma hcls_eq_iff (X : SSet.{u}) (n : ℕ) (z z' : (AC k X).X n) (hz : z ∈ Z (AC k X) n)
    (hz' : z' ∈ Z (AC k X) n) :
    hcls X n z hz = hcls X n z' hz' ↔ ∃ w : (AC k X).X (n + 1), ((AC k X).d (n + 1) n).hom w = z - z' := by
  rw [hcls, hcls, (cI X n).injective.eq_iff, Submodule.Quotient.eq]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hw⟩

lemma hcls_natural {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) (z : (AC k X).X n) (hz : z ∈ Z (AC k X) n)
    (hz' : ((Fmap k f).app _).hom z ∈ Z (AC k Y) n) :
    HHmap k f n (hcls X n z hz) = hcls Y n (((Fmap k f).app _).hom z) hz' := by
  rw [hcls, cI_natural]
  rfl

lemma hcls_surjective (X : SSet.{u}) (n : ℕ) (c : HH k X n) :
    ∃ (z : (AC k X).X n) (hz : z ∈ Z (AC k X) n), hcls X n z hz = c := by
  obtain ⟨x, hx⟩ := (cI X n).surjective c
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨z, hz, hx⟩

/-- The underlying chain of an element of `KMod k X`. -/
abbrev kv {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (y : (KMod k X).obj m) : (F k X).obj m :=
  (show K (R := k) (X.obj m) from y).1

/-- An augmentation-zero chain as an element of `KMod k X`. -/
abbrev mkK {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (v : (F k X).obj m) (hv : aug k v = 0) :
    (KMod k X).obj m :=
  (⟨v, hv⟩ : K (R := k) (X.obj m))

lemma kv_aug {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (y : (KMod k X).obj m) : aug k (kv y) = 0 :=
  (show K (R := k) (X.obj m) from y).2

lemma kv_injective {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} {y y' : (KMod k X).obj m}
    (h : kv y = kv y') : y = y' :=
  Subtype.ext h

lemma kv_sub {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (y y' : (KMod k X).obj m) :
    kv (y - y') = kv y - kv y' := rfl

lemma kv_zero {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} : kv (0 : (KMod k X).obj m) = 0 := rfl

lemma face_val (X : SSet.{u}) {m : ℕ} (i : Fin (m + 2)) (y : (KMod k X) _⦋m + 1⦌) :
    kv (((KMod k X).δ i).hom y) = ((F k X).δ i).hom (kv y) := rfl

lemma KMap_val {X Y : SSet.{u}} (f : X ⟶ Y) {m : SimplexCategoryᵒᵖ} (y : (KMod k X).obj m) :
    kv (((KMap (R := k) f).app m).hom y) = ((Fmap k f).app m).hom (kv y) := rfl

lemma aug_face (X : SSet.{u}) {m : ℕ} (i : Fin (m + 2)) (v : (F k X) _⦋m + 1⦌) :
    aug k (((F k X).δ i).hom v) = aug k v :=
  aug_mapDomain k _ v

lemma aug_Fmap {X Y : SSet.{u}} (f : X ⟶ Y) {m : SimplexCategoryᵒᵖ} (v : (F k X).obj m) :
    aug k (((Fmap k f).app m).hom v) = aug k v :=
  aug_mapDomain k _ v

lemma aug_sub' {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (a b : (F k X).obj m) :
    aug k (a - b) = aug k a - aug k b :=
  map_sub (StableAdams.ArithmeticFractureSquare.ReducedFree.augL (R := k) (X.obj m)) a b

lemma aug_altD_one (X : SSet.{u}) (w : (AC k X).X 1) : aug k (((AC k X).d 1 0).hom w) = 0 := by
  change aug k (((AlternatingFaceMapComplex.obj (F k X)).d (0 + 1) 0).hom w) = 0
  rw [altD_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  rw [← sub_eq_add_neg, aug_sub', aug_face, aug_face, sub_self]

lemma hcls_zero (X : SSet.{u}) (n : ℕ) :
    hcls X n (0 : (AC k X).X n) (Submodule.zero_mem _) = 0 := by
  rw [hcls]
  exact (cI X n).map_zero

lemma kv_mem_Z (X : SSet.{u}) (q : ℕ) (y : (KMod k X) _⦋q + 1⦌)
    (hy : ∀ i : Fin (q + 2), ((KMod k X).δ i).hom y = 0) : kv y ∈ Z (AC k X) (q + 1) :=
  mem_Z_of_faces X q _ fun i => by rw [← face_val, hy i]; rfl

/-- **Equality of Moore classes of `KMod k X` in positive degree is equality in `HH`.** -/
lemma clsOf_eq_iff_hcls (X : SSet.{u}) (q : ℕ) (y y' : (KMod k X) _⦋q + 1⦌)
    (hy : ∀ i : Fin (q + 2), ((KMod k X).δ i).hom y = 0)
    (hy' : ∀ i : Fin (q + 2), ((KMod k X).δ i).hom y' = 0) :
    clsOf (KMod k X) y hy = clsOf (KMod k X) y' hy' ↔
      hcls X (q + 1) (kv y) (kv_mem_Z X q y hy) = hcls X (q + 1) (kv y') (kv_mem_Z X q y' hy') := by
  refine (clsOf_eq_iff _ _ hy hy').trans (Iff.trans ?_ (hcls_eq_iff X (q + 1) _ _ _ _).symm)
  constructor
  · rintro ⟨v, hv, hv0⟩
    refine ⟨kv v, ?_⟩
    change ((AlternatingFaceMapComplex.obj (F k X)).d (q + 1 + 1) (q + 1)).hom (kv v) = _
    rw [altD_apply_of_faces (F k X) (q + 1) (kv v) fun j => by rw [← face_val, hv j]; rfl,
      ← face_val, hv0]
    rfl
  · rintro ⟨w, hw⟩
    have hn : ∀ j : Fin (q + 1), ((F k X).δ j.succ).hom (kv y - kv y') = 0 := fun j => by
      rw [map_sub, ← face_val, ← face_val, hy, hy', sub_self]
    obtain ⟨u, hu, hu0⟩ := mooreBoundary_of_altBoundary_succ (F k X) q (kv y - kv y') hn w hw
    have huK : aug k u = 0 := by
      rw [← aug_face X 0 u, hu0, aug_sub', kv_aug, kv_aug, sub_self]
    exact ⟨mkK u huK, fun j => kv_injective (hu j), kv_injective hu0⟩

/-- **Equality of Moore classes of `KMod k X` in degree `0` is equality in `HH`.** -/
lemma clsOf₀_eq_iff_hcls (X : SSet.{u}) (y y' : (KMod k X) _⦋0⦌) :
    clsOf₀ (KMod k X) y = clsOf₀ (KMod k X) y' ↔
      hcls X 0 (kv y) (mem_Z_zero X _) = hcls X 0 (kv y') (mem_Z_zero X _) := by
  refine (clsOf₀_eq_iff _ _).trans (Iff.trans ?_ (hcls_eq_iff X 0 _ _ _ _).symm)
  constructor
  · rintro ⟨v, hv1, hv0⟩
    refine ⟨kv v, ?_⟩
    change ((AlternatingFaceMapComplex.obj (F k X)).d (0 + 1) 0).hom (kv v) = _
    rw [altD_apply_of_faces (F k X) 0 (kv v) fun j => by
      rw [Fin.fin_one_eq_zero j]
      exact congrArg kv hv1, ← face_val, hv0]
    rfl
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu1, hu0⟩ := mooreBoundary_of_altBoundary_zero (F k X) (kv y - kv y') w hw
    have huK : aug k u = 0 := by
      rw [← aug_face X 0 u, hu0, aug_sub', kv_aug, kv_aug, sub_self]
    exact ⟨mkK u huK, kv_injective hu1, kv_injective hu0⟩

/-- Every positive-degree class of `HH k X` is the class of a Moore cycle of `KMod k X`. -/
lemma exists_moore_rep (X : SSet.{u}) (q : ℕ) (c : HH k X (q + 1)) :
    ∃ (y : (KMod k X) _⦋q + 1⦌) (hy : ∀ i : Fin (q + 2), ((KMod k X).δ i).hom y = 0),
      hcls X (q + 1) (kv y) (kv_mem_Z X q y hy) = c := by
  obtain ⟨z, hz, rfl⟩ := hcls_surjective X (q + 1) c
  obtain ⟨z', w, hz'f, hz'⟩ := normalize_cycle (F k X) q z ((mem_Z_succ X q z).1 hz)
  have hK : aug k z' = 0 := by
    rw [← aug_face X 0 z', hz'f 0]
    exact map_zero (StableAdams.ArithmeticFractureSquare.ReducedFree.augL (R := k) (X _⦋q⦌))
  refine ⟨mkK z' hK, fun i => kv_injective ((hz'f i).trans kv_zero.symm), ?_⟩
  refine (hcls_eq_iff X (q + 1) _ _ _ _).2 ⟨w, ?_⟩
  rw [show kv (mkK z' hK) = z' from rfl, hz']
  exact (add_sub_cancel_right _ _).symm

variable {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SSet.{u}} (α : F ⟶ G)

lemma Fmap_mem_Z {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) (z : (AC k X).X n) (hz : z ∈ Z (AC k X) n) :
    ((Fmap k f).app _).hom z ∈ Z (AC k Y) n :=
  ((Zmap ((alternatingFaceMapComplex (ModuleCat.{u} k)).map (Fmap k f)) n) ⟨z, hz⟩).2

/-- **Uniform pro-vanishing of the kernel on `HH` gives it on Moore homology of stage `0`.** -/
theorem proKerZero_kStage_zero (n : ℕ) (h : HProKerZero (k := k) α n) :
    ProKerZero (kStageMap (R := k) α 0) n := by
  intro j
  obtain ⟨j', f, hf⟩ := h j
  refine ⟨j', f, fun c hc => ?_⟩
  cases n with
  | zero =>
    obtain ⟨y, rfl⟩ := clsOf₀_surjective (G := KMod k (F.obj j')) c
    change Hm (KMap (R := k) (α.app j')) 0 _ = 0 at hc
    change Hm (KMap (R := k) (F.map f)) 0 _ = 0
    rw [homologyMap_clsOf₀, ← clsOf₀_zero, clsOf₀_eq_iff_hcls] at hc
    rw [homologyMap_clsOf₀, ← clsOf₀_zero, clsOf₀_eq_iff_hcls]
    have hc' : HHmap k (α.app j') 0 (hcls (F.obj j') 0 (kv y) (mem_Z_zero _ _)) = 0 := by
      rw [hcls_natural (α.app j') 0 (kv y) _ (mem_Z_zero _ _)]
      exact hc.trans (hcls_zero _ 0)
    have h0 := hf _ hc'
    rw [hcls_natural (F.map f) 0 (kv y) _ (mem_Z_zero _ _)] at h0
    exact h0.trans (hcls_zero _ 0).symm
  | succ q =>
    obtain ⟨y, hy, rfl⟩ := clsOf_surjective (G := KMod k (F.obj j')) c
    change Hm (KMap (R := k) (α.app j')) (q + 1) _ = 0 at hc
    change Hm (KMap (R := k) (F.map f)) (q + 1) _ = 0
    rw [homologyMap_clsOf _ y hy (cyc_map _ hy), ← clsOf_zero, clsOf_eq_iff_hcls] at hc
    rw [homologyMap_clsOf _ y hy (cyc_map _ hy), ← clsOf_zero, clsOf_eq_iff_hcls]
    have hc' : HHmap k (α.app j') (q + 1) (hcls (F.obj j') (q + 1) (kv y) (kv_mem_Z _ q y hy)) = 0 := by
      rw [hcls_natural (α.app j') (q + 1) (kv y) _ (Fmap_mem_Z _ _ _ (kv_mem_Z _ q y hy))]
      exact hc.trans (hcls_zero _ _)
    have h0 := hf _ hc'
    rw [hcls_natural (F.map f) (q + 1) (kv y) _ (Fmap_mem_Z _ _ _ (kv_mem_Z _ q y hy))] at h0
    exact h0.trans (hcls_zero _ _).symm

/-- **Uniform pro-vanishing of the cokernel on `HH` gives it on Moore homology of stage `0`.** -/
theorem proCokerZero_kStage_zero (n : ℕ) (h : HProCokerZero (k := k) α n) :
    ProCokerZero (kStageMap (R := k) α 0) n := by
  intro j
  obtain ⟨j', f, hf⟩ := h j
  refine ⟨j', f, fun d => ?_⟩
  cases n with
  | zero =>
    obtain ⟨y, rfl⟩ := clsOf₀_surjective (G := KMod k (G.obj j')) d
    obtain ⟨c', hc'⟩ := hf (hcls (G.obj j') 0 (kv y) (mem_Z_zero _ _))
    obtain ⟨z, hz, rfl⟩ := hcls_surjective (F.obj j) 0 c'
    rw [hcls_natural (α.app j) 0 z hz (mem_Z_zero _ _),
      hcls_natural (G.map f) 0 (kv y) _ (mem_Z_zero _ _), hcls_eq_iff] at hc'
    obtain ⟨w, hw⟩ := hc'
    have hzK : aug k z = 0 := by
      have h1 := aug_altD_one (G.obj j) w
      rw [hw, aug_sub', aug_Fmap, aug_Fmap, kv_aug, sub_zero] at h1
      exact h1
    refine ⟨clsOf₀ (KMod k (F.obj j)) (mkK z hzK), ?_⟩
    change Hm (KMap (R := k) (α.app j)) 0 _ = Hm (KMap (R := k) (G.map f)) 0 _
    rw [homologyMap_clsOf₀, homologyMap_clsOf₀, clsOf₀_eq_iff_hcls, hcls_eq_iff]
    exact ⟨w, hw⟩
  | succ q =>
    obtain ⟨y, hy, rfl⟩ := clsOf_surjective (G := KMod k (G.obj j')) d
    obtain ⟨c', hc'⟩ := hf (hcls (G.obj j') (q + 1) (kv y) (kv_mem_Z _ q y hy))
    obtain ⟨x, hx, rfl⟩ := exists_moore_rep (F.obj j) q c'
    refine ⟨clsOf (KMod k (F.obj j)) x hx, ?_⟩
    change Hm (KMap (R := k) (α.app j)) (q + 1) _ = Hm (KMap (R := k) (G.map f)) (q + 1) _
    rw [homologyMap_clsOf _ x hx (cyc_map _ hx), homologyMap_clsOf _ y hy (cyc_map _ hy),
      clsOf_eq_iff_hcls]
    rw [hcls_natural (α.app j) (q + 1) (kv x) _ (Fmap_mem_Z _ _ _ (kv_mem_Z _ q x hx)),
      hcls_natural (G.map f) (q + 1) (kv y) _ (Fmap_mem_Z _ _ _ (kv_mem_Z _ q y hy))] at hc'
    exact hc'

end sset

end HolimTot

end StableAdams.EtaleHomotopyType
