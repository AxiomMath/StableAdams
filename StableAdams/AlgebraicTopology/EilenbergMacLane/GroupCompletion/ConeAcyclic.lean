module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Order.PUnit
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.H0Naturality
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Acyclicity over a constant simplicial set from local cones

Let `π : X ⟶ L` be a map from a simplicial set to a constant simplicial set.  Suppose the simplices of
`X` are covered by a directed family of *valid* sets (closed under faces), and for each index `u` there is a
cone operator `h u : X_n → X_{n+1}` with `δ₀ (h u x) = x`, `δ_{i+1} (h u x) = h u (δ_i x)` on valid `x`, and
cone points `c u l`.  Then the integral chains of `π` form a quasi-isomorphism
(**`quasiIso_chainComplexMap_of_cone`**).  The argument is elementwise: a cycle has finite support, all of it
valid for one index `u`, and there `d (h u z) + h u (d z) = z`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology DirectSum

namespace StableAdams.ConnectiveComplexKTheory.HZ.Cone

attribute [local instance] Classical.propDecidable

/-- Integral coefficients. -/
abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The constant simplicial set. -/
abbrev cst (L : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj L

/-- **Local cone data** over a constant simplicial set. -/
structure ConeData {X : SSet.{0}} {L : Type} (π : X ⟶ cst L) (U : Type) [Preorder U] where
  valid : U → ∀ {n : ℕ}, X _⦋n⦌ → Prop
  mono : ∀ {u v : U}, u ≤ v → ∀ {n : ℕ} (x : X _⦋n⦌), valid u x → valid v x
  ex : ∀ {n : ℕ} (x : X _⦋n⦌), ∃ u, valid u x
  face : ∀ (u : U) {n : ℕ} (x : X _⦋n + 1⦌) (i : Fin (n + 2)), valid u x → valid u (X.δ i x)
  h : U → ∀ {n : ℕ}, X _⦋n⦌ → X _⦋n + 1⦌
  c : U → L → X _⦋0⦌
  δ_zero : ∀ (u : U) {n : ℕ} (x : X _⦋n⦌), valid u x → X.δ 0 (h u x) = x
  δ_succ : ∀ (u : U) {n : ℕ} (x : X _⦋n + 1⦌) (i : Fin (n + 2)), valid u x →
    X.δ i.succ (h u x) = h u (X.δ i x)
  δ_one : ∀ (u : U) (x : X _⦋0⦌), valid u x → X.δ 1 (h u x) = c u (π.app (op ⦋0⦌) x)
  π_c : ∀ (u : U) (l : L), π.app (op ⦋0⦌) (c u l) = l
  c_valid : ∀ {u v : U}, u ≤ v → ∀ l, valid v (c u l)

variable {X : SSet.{0}}

/-- Coordinates of chains: `∐_{X_n} ℤ ≅ ⨁_{X_n} ℤ`. -/
def coord (X : SSet.{0}) (n : ℕ) : (X.chainComplex Zc).X n ≅ ModuleCat.of ℤ (⨁ _ : X _⦋n⦌, ℤ) :=
  ModuleCat.coprodIsoDirectSum (fun _ : X _⦋n⦌ => Zc)

/-- The generator of a simplex. -/
abbrev gen {n : ℕ} (x : X _⦋n⦌) : ⨁ _ : X _⦋n⦌, ℤ := DirectSum.lof ℤ (X _⦋n⦌) (fun _ => ℤ) x 1

theorem ι_coord {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex (R := Zc) x ≫ (coord X n).hom = ModuleCat.ofHom (DirectSum.lof ℤ (X _⦋n⦌) (fun _ => ℤ) x) :=
  ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : X _⦋n⦌ => Zc) x

/-- The differential in coordinates. -/
def Dl (X : SSet.{0}) (n : ℕ) : (⨁ _ : X _⦋n + 1⦌, ℤ) →ₗ[ℤ] (⨁ _ : X _⦋n⦌, ℤ) :=
  DirectSum.toModule ℤ (X _⦋n + 1⦌) _ fun x =>
    LinearMap.toSpanSingleton ℤ _ (∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • gen (X.δ i x))

theorem Dl_lof {n : ℕ} (x : X _⦋n + 1⦌) (k : ℤ) :
    Dl X n (DirectSum.lof ℤ _ (fun _ => ℤ) x k) = k • ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • gen (X.δ i x) := by
  simp [Dl, DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply]

theorem lof_eq_smul_gen {n : ℕ} (x : X _⦋n⦌) (k : ℤ) :
    DirectSum.lof ℤ (X _⦋n⦌) (fun _ => ℤ) x k = k • gen x := by
  rw [gen, ← map_smul, smul_eq_mul, mul_one]

theorem d_coord (n : ℕ) :
    (X.chainComplex Zc).d (n + 1) n ≫ (coord X n).hom = (coord X (n + 1)).hom ≫ ModuleCat.ofHom (Dl X n) := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ιChainComplex_d_assoc, ← Category.assoc, ι_coord, Preadditive.sum_comp]
  ext1
  apply LinearMap.ext_ring
  simp only [Preadditive.zsmul_comp, ι_coord, ModuleCat.hom_sum, ModuleCat.hom_zsmul, ModuleCat.hom_comp,
    ModuleCat.hom_ofHom, LinearMap.comp_apply]
  rw [Dl_lof, one_smul, LinearMap.sum_apply]
  rfl

theorem d_coord_apply (n : ℕ) (z : (X.chainComplex Zc).X (n + 1)) :
    (coord X n).hom ((X.chainComplex Zc).d (n + 1) n z) = Dl X n ((coord X (n + 1)).hom z) := by
  have := congrArg (fun φ => φ.hom z) (d_coord (X := X) n)
  simpa using this

theorem d_coord_inv_apply (n : ℕ) (y : ⨁ _ : X _⦋n + 1⦌, ℤ) :
    (X.chainComplex Zc).d (n + 1) n ((coord X (n + 1)).inv y) = (coord X n).inv (Dl X n y) := by
  apply (coord X n).toLinearEquiv.injective
  change (coord X n).hom _ = (coord X n).hom ((coord X n).inv _)
  rw [d_coord_apply]
  simp

/-- The cone operator in coordinates. -/
def Hl {L : Type} {π : X ⟶ cst L} {U : Type} [Preorder U] (C : ConeData π U) (u : U) (n : ℕ) :
    (⨁ _ : X _⦋n⦌, ℤ) →ₗ[ℤ] (⨁ _ : X _⦋n + 1⦌, ℤ) :=
  DirectSum.toModule ℤ (X _⦋n⦌) _ fun x => LinearMap.toSpanSingleton ℤ _ (gen (C.h u x))

variable {L : Type} {π : X ⟶ cst L} {U : Type} [Preorder U] (C : ConeData π U)

theorem Hl_lof (u : U) {n : ℕ} (x : X _⦋n⦌) (k : ℤ) :
    Hl C u n (DirectSum.lof ℤ _ (fun _ => ℤ) x k) = k • gen (C.h u x) := by
  simp [Hl, DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply]

/-- **The cone identity on a valid generator** in positive degree. -/
theorem cone_identity (u : U) {n : ℕ} (x : X _⦋n + 1⦌) (hx : C.valid u x) (k : ℤ) :
    Dl X (n + 1) (Hl C u (n + 1) (DirectSum.lof ℤ _ (fun _ => ℤ) x k)) +
      Hl C u n (Dl X n (DirectSum.lof ℤ _ (fun _ => ℤ) x k)) = DirectSum.lof ℤ _ (fun _ => ℤ) x k := by
  have h2 : Dl X (n + 1) (gen (C.h u x)) =
      gen x - ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • gen (C.h u (X.δ i x)) := by
    rw [gen, Dl_lof, one_smul, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, C.δ_zero u x hx, C.δ_succ u x _ hx]
    abel
  have h3 : Hl C u n (Dl X n (DirectSum.lof ℤ _ (fun _ => ℤ) x k)) =
      k • ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • gen (C.h u (X.δ i x)) := by
    rw [Dl_lof, map_zsmul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, gen, Hl_lof, one_smul]
  rw [Hl_lof, map_zsmul, h2, h3, lof_eq_smul_gen, smul_sub]
  abel

section Directed

variable [IsDirected U (· ≤ ·)] [Nonempty U]

include C

theorem exists_valid_finset {n : ℕ} (s : Finset (X _⦋n⦌)) : ∃ u, ∀ x ∈ s, C.valid u x := by
  choose f hf using fun x : X _⦋n⦌ => C.ex x
  obtain ⟨u, hu⟩ := Finset.exists_le (s.image f)
  exact ⟨u, fun x hx => C.mono (hu _ (Finset.mem_image_of_mem f hx)) x (hf x)⟩

omit C in
theorem decomp_support {n : ℕ} (y : ⨁ _ : X _⦋n⦌, ℤ) :
    y = ∑ x ∈ DFinsupp.support y, DirectSum.lof ℤ _ (fun _ => ℤ) x (y x) := by
  simp only [DirectSum.lof_eq_of]
  exact (DirectSum.sum_support_of y).symm

omit [IsDirected U (· ≤ ·)] [Nonempty U] in
theorem cone_identity_of_support (u : U) {n : ℕ} (y : ⨁ _ : X _⦋n + 1⦌, ℤ)
    (hy : ∀ x ∈ DFinsupp.support y, C.valid u x) :
    Dl X (n + 1) (Hl C u (n + 1) y) + Hl C u n (Dl X n y) = y := by
  conv_rhs => rw [decomp_support y]
  conv_lhs => rw [decomp_support y]
  simp only [map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x hx => cone_identity C u x (hy x hx) _

/-- **Exactness in positive degrees.** -/
theorem exactAt_succ (n : ℕ) : (X.chainComplex Zc).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z0 hz
  let z : (X.chainComplex Zc).X (n + 1) := z0
  have hz' : (X.chainComplex Zc).d (n + 1) n z = 0 := hz
  have hDy : Dl X n ((coord X (n + 1)).hom z) = 0 := by
    rw [← d_coord_apply, hz', map_zero]
  obtain ⟨u, hu⟩ := exists_valid_finset C (DFinsupp.support ((coord X (n + 1)).hom z))
  refine ⟨(coord X (n + 2)).inv (Hl C u (n + 1) ((coord X (n + 1)).hom z)), ?_⟩
  change (X.chainComplex Zc).d (n + 2) (n + 1) _ = z
  have e := cone_identity_of_support C u _ hu
  rw [hDy, map_zero, add_zero] at e
  rw [d_coord_inv_apply, e]
  simp

omit C in
theorem mk_injective_cst {l l' : L} (h : SSet.π₀.mk (X := cst L) l = SSet.π₀.mk l') : l = l' := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y e =>
    obtain ⟨e⟩ := e
    have h1 := e.src_eq
    have h2 := e.tgt_eq
    exact h1.symm.trans h2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit [IsDirected U (· ≤ ·)] [Nonempty U] in
theorem mk_eq_mk_cone (u : U) (x : X _⦋0⦌) (hx : C.valid u x) :
    SSet.π₀.mk x = SSet.π₀.mk (C.c u (π.app (op ⦋0⦌) x)) := by
  have := SSet.π₀.sound (SSet.Edge.mk' (C.h u x))
  rw [C.δ_one u x hx, C.δ_zero u x hx] at this
  exact this.symm

theorem mapπ₀_bijective : Function.Bijective (SSet.mapπ₀ π) := by
  obtain ⟨u₀⟩ := (inferInstance : Nonempty U)
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · induction a using SSet.π₀.rec with | mk x => ?_
    induction b using SSet.π₀.rec with | mk x' => ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hab
    have hl := mk_injective_cst hab
    obtain ⟨u, hu⟩ := exists_valid_finset C {x, x'}
    rw [mk_eq_mk_cone C u x (hu x (by simp)), mk_eq_mk_cone C u x' (hu x' (by simp)), hl]
  · induction b using SSet.π₀.rec with | mk l => ?_
    exact ⟨SSet.π₀.mk (C.c u₀ l), by rw [SSet.mapπ₀_mk, C.π_c]⟩

end Directed

theorem isIso_sigma_map' {J K : Type} (p : J → K) (hp : Function.Bijective p) :
    IsIso (Sigma.map' p (fun _ => 𝟙 Zc) : (∐ fun _ : J => Zc) ⟶ ∐ fun _ : K => Zc) := by
  let e := Equiv.ofBijective p hp
  refine ⟨Sigma.map' e.symm (fun _ => 𝟙 Zc), ?_, ?_⟩
  · ext j
    simp only [Sigma.ι_comp_map'_assoc, Category.id_comp, Category.comp_id, Sigma.ι_comp_map']
    have : e.symm (p j) = j := e.symm_apply_apply j
    rw [this]
  · ext k
    simp only [Sigma.ι_comp_map'_assoc, Category.id_comp, Category.comp_id, Sigma.ι_comp_map']
    have : p (e.symm k) = k := e.apply_symm_apply k
    rw [this]

include C in
theorem isIso_homologyMap_zero [IsDirected U (· ≤ ·)] [Nonempty U] :
    IsIso (SSet.homologyMap π Zc 0) := by
  have hsq := KGeom.homology₀Iso_naturality Zc π
  have := isIso_sigma_map' _ (mapπ₀_bijective C)
  have : IsIso (SSet.homologyMap π Zc 0 ≫ ((cst L).homology₀Iso Zc).hom) := by
    rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((cst L).homology₀Iso Zc).hom

/-- The trivial cone on a constant simplicial set. -/
def cstCone (L : Type) : ConeData (𝟙 (cst L)) Unit where
  valid _ _ _ := True
  mono := fun _ _ _ _ => trivial
  ex := fun _ => ⟨(), trivial⟩
  face := fun _ _ _ _ _ => trivial
  h _ _ x := x
  c _ l := l
  δ_zero _ _ _ _ := rfl
  δ_succ _ _ _ _ _ := rfl
  δ_one _ _ _ := rfl
  π_c _ _ := rfl
  c_valid := fun _ _ => trivial

include C in
/-- **Local cones give a quasi-isomorphism of integral chains** onto the constant simplicial set. -/
theorem quasiIso_chainComplexMap_of_cone [IsDirected U (· ≤ ·)] [Nonempty U] :
    QuasiIso (SSet.chainComplexMap π Zc) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  rcases n with _ | n
  · exact isIso_homologyMap_zero C
  · have h1 := (exactAt_succ C n).isZero_homology
    have h2 := (exactAt_succ (cstCone L) n).isZero_homology
    exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩

end StableAdams.ConnectiveComplexKTheory.HZ.Cone
