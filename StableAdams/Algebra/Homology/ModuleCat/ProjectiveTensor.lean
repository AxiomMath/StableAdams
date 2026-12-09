module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Homology of projective complexes with projective homology commutes with `⊗ M`

For a nonnegative chain complex `C` of projective `A`-modules whose homology modules are all
projective, the canonical map `Hₙ(C) ⊗_A M → Hₙ(C ⊗_A M)` is bijective for every `A`-module `M`
(no flatness of `M`), and it is natural in chain maps. Homology is the concrete `ker d / im d`.

The proof: projectivity of `Hₙ` and of `im dₙ` splits `Zₙ → Hₙ` and `Cₙ → im dₙ`, so each
`im dₙ₊₁` is a retract of `Cₙ`; a section of `dₙ` over its image gives the retraction
`x ↦ x - σ (dₙ x)` of `Cₙ` onto `Zₙ`, which after tensoring inverts the comparison.
-/

open CategoryTheory TensorProduct LinearMap

namespace StableAdams.ArithmeticFractureSquare.ProjectiveTensor

section Generic

variable {R : Type*} [CommRing R]

/-- `p / (p ∩ q)` for submodules `p, q`. -/
abbrev SubQuot {M : Type*} [AddCommGroup M] [Module R M] (p q : Submodule R M) : Type _ :=
  ↥p ⧸ Submodule.comap p.subtype q

variable {X1 X0 Xm : Type*} [AddCommGroup X1] [Module R X1] [AddCommGroup X0] [Module R X0]
  [AddCommGroup Xm] [Module R Xm]

/-- Homology `ker d / range d₁` at the middle of `X₁ → X₀ → Xₘ`. -/
abbrev homology (d1 : X1 →ₗ[R] X0) (d : X0 →ₗ[R] Xm) : Type _ :=
  SubQuot (ker d) (range d1)

variable (d1 : X1 →ₗ[R] X0) (d : X0 →ₗ[R] Xm) (M : Type*) [AddCommGroup M] [Module R M]

/-- `Z ⊗ M → ker (d ⊗ M)`. -/
def cycTensor : ker d ⊗[R] M →ₗ[R] ker (d.rTensor M) :=
  ((ker d).subtype.rTensor M).codRestrict _ fun t => by
    rw [mem_ker, ← LinearMap.comp_apply, ← rTensor_comp, comp_ker_subtype, rTensor_zero, LinearMap.zero_apply]

@[simp] theorem cycTensor_tmul (z : ker d) (m : M) :
    (cycTensor d M (z ⊗ₜ m) : X0 ⊗[R] M) = (z : X0) ⊗ₜ m := rfl

/-- The comparison `H ⊗ M → H(− ⊗ M)`, `[z] ⊗ m ↦ [z ⊗ m]`. -/
def cmp : homology d1 d ⊗[R] M →ₗ[R] homology (d1.rTensor M) (d.rTensor M) :=
  TensorProduct.lift <| Submodule.liftQ _
    ((TensorProduct.mk R (ker d) M).compr₂ ((Submodule.mkQ _) ∘ₗ cycTensor d M)) <| by
      intro z hz
      obtain ⟨w, hw⟩ := hz
      rw [mem_ker]
      ext m
      simp only [compr₂_apply, mk_apply, coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        cycTensor_tmul]
      exact ⟨w ⊗ₜ m, by simp [hw]⟩

theorem cmp_tmul (z : ker d) (m : M) :
    cmp d1 d M (Submodule.Quotient.mk z ⊗ₜ m) = Submodule.Quotient.mk (cycTensor d M (z ⊗ₜ m)) :=
  rfl

theorem cmp_comp_rTensor_mkQ :
    cmp d1 d M ∘ₗ (Submodule.mkQ _).rTensor M = Submodule.mkQ _ ∘ₗ cycTensor d M :=
  TensorProduct.ext' fun _ _ => rfl

variable {d1 d M}

/-- The retraction `x ↦ x - σ (d x)` of `X₀` onto `ker d`, from a section `σ` of `d` over its
range. -/
def cycRetract (σ : range d →ₗ[R] X0) (hσ : d ∘ₗ σ = (range d).subtype) : X0 →ₗ[R] ker d :=
  (LinearMap.id - σ ∘ₗ d.rangeRestrict).codRestrict _ fun x => by
    have h := congrArg (fun f => f (d.rangeRestrict x)) hσ
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h
    rw [mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, LinearMap.comp_apply, h]
    exact sub_self _

theorem subtype_comp_cycRetract (σ : range d →ₗ[R] X0) (hσ : d ∘ₗ σ = (range d).subtype) :
    (ker d).subtype ∘ₗ cycRetract σ hσ = LinearMap.id - σ ∘ₗ d.rangeRestrict := rfl

theorem cycRetract_of_mem (σ : range d →ₗ[R] X0) (hσ : d ∘ₗ σ = (range d).subtype) (z : ker d) :
    cycRetract σ hσ z = z := by
  have h0 : d.rangeRestrict z = 0 := Subtype.ext (by simp [mem_ker.mp z.2])
  apply Subtype.ext
  change (z : X0) - σ (d.rangeRestrict z) = z
  rw [h0, map_zero, sub_zero]

theorem mkQ_comp_cycRetract_comp (hd : d ∘ₗ d1 = 0) (σ : range d →ₗ[R] X0)
    (hσ : d ∘ₗ σ = (range d).subtype) :
    (Submodule.mkQ (Submodule.comap (ker d).subtype (range d1))) ∘ₗ cycRetract σ hσ ∘ₗ d1 = 0 := by
  ext x
  have h0 : d.rangeRestrict (d1 x) = 0 :=
    Subtype.ext (by simp [← LinearMap.comp_apply, hd])
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
  change d1 x - σ (d.rangeRestrict (d1 x)) ∈ range d1
  rw [h0, map_zero, sub_zero]
  exact mem_range_self d1 x

variable (M) in
/-- The inverse `[y] ↦ [π y]` of the comparison, using the retraction `π` onto cycles. -/
def cmpInv (hd : d ∘ₗ d1 = 0) (σ : range d →ₗ[R] X0) (hσ : d ∘ₗ σ = (range d).subtype) :
    homology (d1.rTensor M) (d.rTensor M) →ₗ[R] homology d1 d ⊗[R] M :=
  Submodule.liftQ _ ((Submodule.mkQ _).rTensor M ∘ₗ (cycRetract σ hσ).rTensor M ∘ₗ
      (ker (d.rTensor M)).subtype) <| by
    intro y hy
    obtain ⟨w, hw⟩ := hy
    have key : (Submodule.mkQ (Submodule.comap (ker d).subtype (range d1))).rTensor M ∘ₗ
        (cycRetract σ hσ).rTensor M ∘ₗ d1.rTensor M = 0 := by
      rw [← rTensor_comp, ← rTensor_comp, mkQ_comp_cycRetract_comp hd, rTensor_zero]
    rw [mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, ← hw]
    exact congrArg (fun f => f w) key

theorem cmpInv_comp_cmp (hd : d ∘ₗ d1 = 0) (σ : range d →ₗ[R] X0)
    (hσ : d ∘ₗ σ = (range d).subtype) :
    cmpInv M hd σ hσ ∘ₗ cmp d1 d M = LinearMap.id := by
  refine TensorProduct.ext' fun h m => ?_
  induction h using Submodule.Quotient.induction_on with
  | H z =>
    change (Submodule.mkQ _).rTensor M ((cycRetract σ hσ).rTensor M ((z : X0) ⊗ₜ m)) = _
    rw [rTensor_tmul, rTensor_tmul, cycRetract_of_mem]
    rfl

theorem cmp_comp_cmpInv (hd : d ∘ₗ d1 = 0) (σ : range d →ₗ[R] X0)
    (hσ : d ∘ₗ σ = (range d).subtype) (r : Xm →ₗ[R] range d)
    (hr : r ∘ₗ (range d).subtype = LinearMap.id) :
    cmp d1 d M ∘ₗ cmpInv M hd σ hσ = LinearMap.id := by
  have hinj : Function.Injective ((range d).subtype.rTensor M) := by
    refine Function.LeftInverse.injective (g := r.rTensor M) fun t => ?_
    rw [← LinearMap.comp_apply, ← rTensor_comp, hr, rTensor_id, LinearMap.id_apply]
  apply Submodule.linearMap_qext
  ext y
  change cmp d1 d M ((Submodule.mkQ _).rTensor M ((cycRetract σ hσ).rTensor M (y : X0 ⊗[R] M))) =
    Submodule.mkQ _ y
  rw [← LinearMap.comp_apply (cmp d1 d M), cmp_comp_rTensor_mkQ, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  have h0 : d.rangeRestrict.rTensor M (y : X0 ⊗[R] M) = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← rTensor_comp, subtype_comp_rangeRestrict]
    exact y.2
  change ((ker d).subtype.rTensor M ∘ₗ (cycRetract σ hσ).rTensor M) (y : X0 ⊗[R] M) = y
  rw [← rTensor_comp, subtype_comp_cycRetract, rTensor_sub, rTensor_id, rTensor_comp,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, h0, map_zero, sub_zero]

/-- Bijectivity of the comparison given a section of `d` over its range and a retraction onto
that range. -/
theorem cmp_bijective (hd : d ∘ₗ d1 = 0) (σ : range d →ₗ[R] X0)
    (hσ : d ∘ₗ σ = (range d).subtype) (r : Xm →ₗ[R] range d)
    (hr : r ∘ₗ (range d).subtype = LinearMap.id) : Function.Bijective (cmp d1 d M) :=
  (LinearEquiv.ofLinearMap (cmp d1 d M) _ (cmp_comp_cmpInv hd σ hσ r hr)
    (cmpInv_comp_cmp hd σ hσ) : _ ≃ₗ[R] _).bijective

/-- If `H = ker d / range d₁` is projective and `d` has a section over its range, then `range d₁`
is a retract of `X₀`. -/
theorem exists_retraction_range (hd : d ∘ₗ d1 = 0) (σ : range d →ₗ[R] X0)
    (hσ : d ∘ₗ σ = (range d).subtype) [Module.Projective R (homology d1 d)] :
    ∃ r : X0 →ₗ[R] range d1, r ∘ₗ (range d1).subtype = LinearMap.id := by
  set q := Submodule.mkQ (Submodule.comap (ker d).subtype (range d1))
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id
    (Submodule.mkQ_surjective _)
  have hmem : ∀ z : ker d, ((z - s (q z) : ker d) : X0) ∈ range d1 := by
    intro z
    have h : q (z - s (q z)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply q s, hs, LinearMap.id_apply, sub_self]
    exact (Submodule.Quotient.mk_eq_zero (Submodule.comap (ker d).subtype (range d1))).mp h
  let r' : ker d →ₗ[R] range d1 :=
    ((ker d).subtype ∘ₗ (LinearMap.id - s ∘ₗ q)).codRestrict _ hmem
  refine ⟨r' ∘ₗ cycRetract σ hσ, ?_⟩
  ext b
  have hb : (b : X0) ∈ ker d := by
    obtain ⟨w, hw⟩ := b.2
    rw [mem_ker, ← hw, ← LinearMap.comp_apply, hd, LinearMap.zero_apply]
  have hq : q ⟨b, hb⟩ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr b.2
  have h1 := cycRetract_of_mem σ hσ ⟨b, hb⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.id_apply]
  rw [h1]
  change ((⟨b, hb⟩ - s (q ⟨b, hb⟩) : ker d) : X0) = b
  rw [hq, map_zero, sub_zero]

section Naturality

variable {Y1 Y0 Ym : Type*} [AddCommGroup Y1] [Module R Y1] [AddCommGroup Y0] [Module R Y0]
  [AddCommGroup Ym] [Module R Ym] {e1 : Y1 →ₗ[R] Y0} {e : Y0 →ₗ[R] Ym}

/-- The map on homology induced by a morphism of three-term sequences. -/
def hmap (g1 : X1 →ₗ[R] Y1) (g0 : X0 →ₗ[R] Y0) (gm : Xm →ₗ[R] Ym)
    (sq1 : g0 ∘ₗ d1 = e1 ∘ₗ g1) (sq0 : gm ∘ₗ d = e ∘ₗ g0) :
    homology d1 d →ₗ[R] homology e1 e :=
  Submodule.mapQ _ _ (g0.restrict (p := ker d) (q := ker e) fun x hx => by
      rw [mem_ker, ← LinearMap.comp_apply, ← sq0, LinearMap.comp_apply, mem_ker.mp hx, map_zero])
    fun z hz => by
      obtain ⟨w, hw⟩ := hz
      refine ⟨g1 w, ?_⟩
      rw [← LinearMap.comp_apply, ← sq1, LinearMap.comp_apply]
      simp only [Submodule.coe_subtype] at hw
      rw [hw]
      rfl

theorem hmap_mk (g1 : X1 →ₗ[R] Y1) (g0 : X0 →ₗ[R] Y0) (gm : Xm →ₗ[R] Ym)
    (sq1 : g0 ∘ₗ d1 = e1 ∘ₗ g1) (sq0 : gm ∘ₗ d = e ∘ₗ g0) (z : ker d) :
    hmap g1 g0 gm sq1 sq0 (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨g0 z, by
        rw [mem_ker, ← LinearMap.comp_apply, ← sq0, LinearMap.comp_apply, mem_ker.mp z.2,
          map_zero]⟩ :=
  rfl

variable (M) in
theorem rTensor_square {X Y X' Y' : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
    {a : X →ₗ[R] Y} {b : X' →ₗ[R] Y'} {u : X →ₗ[R] X'} {v : Y →ₗ[R] Y'}
    (h : v ∘ₗ a = b ∘ₗ u) : v.rTensor M ∘ₗ a.rTensor M = b.rTensor M ∘ₗ u.rTensor M := by
  rw [← rTensor_comp, h, rTensor_comp]

/-- Naturality of the comparison map. -/
theorem cmp_natural (g1 : X1 →ₗ[R] Y1) (g0 : X0 →ₗ[R] Y0) (gm : Xm →ₗ[R] Ym)
    (sq1 : g0 ∘ₗ d1 = e1 ∘ₗ g1) (sq0 : gm ∘ₗ d = e ∘ₗ g0) :
    cmp e1 e M ∘ₗ (hmap g1 g0 gm sq1 sq0).rTensor M =
      hmap (g1.rTensor M) (g0.rTensor M) (gm.rTensor M) (rTensor_square M sq1)
        (rTensor_square M sq0) ∘ₗ cmp d1 d M := by
  refine TensorProduct.ext' fun h m => ?_
  induction h using Submodule.Quotient.induction_on with
  | H z => rfl

end Naturality

theorem exists_section_of_eq_zero (hd : d = 0) :
    ∃ σ : range d →ₗ[R] X0, d ∘ₗ σ = (range d).subtype := by
  subst hd
  refine ⟨0, ?_⟩
  ext ⟨y, hy⟩
  rw [range_zero, Submodule.mem_bot] at hy
  simp [hy]

theorem exists_retraction_of_eq_zero (hd : d = 0) :
    ∃ r : Xm →ₗ[R] range d, r ∘ₗ (range d).subtype = LinearMap.id := by
  subst hd
  refine ⟨0, ?_⟩
  ext ⟨y, hy⟩
  rw [range_zero, Submodule.mem_bot] at hy
  simp [hy]

theorem exists_section_of_projective [Module.Projective R (range d)] :
    ∃ σ : range d →ₗ[R] X0, d ∘ₗ σ = (range d).subtype := by
  obtain ⟨g, hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective (range_rangeRestrict d)
  refine ⟨g, ?_⟩
  calc d ∘ₗ g = (range d).subtype ∘ₗ d.rangeRestrict ∘ₗ g := by
        rw [← LinearMap.comp_assoc, subtype_comp_rangeRestrict]
    _ = _ := by rw [hg, LinearMap.comp_id]

end Generic

section Complex

universe u v w

variable {A : Type u} [CommRing A]

/-- Concrete homology `Hₙ(C) = ker dₙ / im dₙ₊₁` (with `d₀ = 0`). -/
abbrev H (C : ChainComplex (ModuleCat.{v} A) ℕ) (n : ℕ) : Type v :=
  homology (C.d (n + 1) n).hom (C.d n (n - 1)).hom

theorem d_comp_d_hom (C : ChainComplex (ModuleCat.{v} A) ℕ) (n : ℕ) :
    (C.d n (n - 1)).hom ∘ₗ (C.d (n + 1) n).hom = 0 := by
  rw [← ModuleCat.hom_comp, C.d_comp_d, ModuleCat.hom_zero]

/-- The complex `C ⊗_A M`: degree `n` is `Cₙ ⊗ M`, differential `d ⊗ 1`. -/
def tensorRight (C : ChainComplex (ModuleCat.{v} A) ℕ) (M : Type w) [AddCommGroup M]
    [Module A M] : ChainComplex (ModuleCat.{max v w} A) ℕ where
  X n := ModuleCat.of A (C.X n ⊗[A] M)
  d i j := ModuleCat.ofHom ((C.d i j).hom.rTensor M)
  shape i j h := by
    ext1
    rw [C.shape i j h, ModuleCat.hom_ofHom, ModuleCat.hom_zero, rTensor_zero, ModuleCat.hom_zero]
  d_comp_d' i j k _ _ := by
    ext1
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ← rTensor_comp,
      ← ModuleCat.hom_comp, C.d_comp_d, ModuleCat.hom_zero, rTensor_zero, ModuleCat.hom_zero]

/-- The chain map `f ⊗ M`. -/
def tensorRightMap {C D : ChainComplex (ModuleCat.{v} A) ℕ} (f : C ⟶ D) (M : Type w)
    [AddCommGroup M] [Module A M] : tensorRight C M ⟶ tensorRight D M where
  f n := ModuleCat.ofHom ((f.f n).hom.rTensor M)
  comm' i j _ := by
    ext1
    change (D.d i j).hom.rTensor M ∘ₗ (f.f i).hom.rTensor M =
      (f.f j).hom.rTensor M ∘ₗ (C.d i j).hom.rTensor M
    rw [← rTensor_comp, ← rTensor_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.comm]

theorem hom_square {C D : ChainComplex (ModuleCat.{v} A) ℕ} (f : C ⟶ D) (i j : ℕ) :
    (f.f j).hom ∘ₗ (C.d i j).hom = (D.d i j).hom ∘ₗ (f.f i).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.comm]

/-- The map `Hₙ(f)` on concrete homology. -/
def Hmap {C D : ChainComplex (ModuleCat.{v} A) ℕ} (f : C ⟶ D) (n : ℕ) : H C n →ₗ[A] H D n :=
  hmap (f.f (n + 1)).hom (f.f n).hom (f.f (n - 1)).hom (hom_square f _ _) (hom_square f _ _)

variable (C : ChainComplex (ModuleCat.{v} A) ℕ) (M : Type w) [AddCommGroup M] [Module A M]

/-- The canonical map `Hₙ(C) ⊗_A M → Hₙ(C ⊗_A M)`, `[z] ⊗ m ↦ [z ⊗ m]`. -/
def comparison (n : ℕ) : H C n ⊗[A] M →ₗ[A] H (tensorRight C M) n :=
  cmp (C.d (n + 1) n).hom (C.d n (n - 1)).hom M

@[simp] theorem comparison_tmul (n : ℕ) (z : LinearMap.ker (C.d n (n - 1)).hom) (m : M) :
    comparison C M n (Submodule.Quotient.mk z ⊗ₜ m) =
      Submodule.Quotient.mk ⟨(z : C.X n) ⊗ₜ m, (cycTensor _ M (z ⊗ₜ m)).2⟩ :=
  rfl

/-- Naturality of the comparison in chain maps. -/
theorem comparison_natural {D : ChainComplex (ModuleCat.{v} A) ℕ} (f : C ⟶ D) (n : ℕ) :
    comparison D M n ∘ₗ (Hmap f n).rTensor M = Hmap (tensorRightMap f M) n ∘ₗ comparison C M n :=
  cmp_natural (M := M) _ _ _ _ _

variable {C}

theorem d_zero_hom : (C.d 0 (0 - 1)).hom = 0 := by
  rw [C.shape 0 (0 - 1) (by simp), ModuleCat.hom_zero]

theorem exists_retraction_boundaries (hC : ∀ n, Module.Projective A (C.X n))
    (hH : ∀ n, Module.Projective A (H C n)) (n : ℕ) :
    ∃ r : C.X n →ₗ[A] range (C.d (n + 1) n).hom,
      r ∘ₗ (range (C.d (n + 1) n).hom).subtype = LinearMap.id := by
  induction n with
  | zero =>
    obtain ⟨σ, hσ⟩ := exists_section_of_eq_zero (d_zero_hom (C := C))
    exact exists_retraction_range (d_comp_d_hom C 0) σ hσ
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    have := Module.Projective.of_split _ r hr
    obtain ⟨σ, hσ⟩ := exists_section_of_projective (d := (C.d (k + 1) k).hom)
    exact exists_retraction_range (d := (C.d (k + 1) (k + 1 - 1)).hom) (d_comp_d_hom C (k + 1))
      σ hσ

theorem exists_section_cycles (hC : ∀ n, Module.Projective A (C.X n))
    (hH : ∀ n, Module.Projective A (H C n)) (n : ℕ) :
    ∃ σ : range (C.d n (n - 1)).hom →ₗ[A] C.X n,
      (C.d n (n - 1)).hom ∘ₗ σ = (range (C.d n (n - 1)).hom).subtype := by
  cases n with
  | zero => exact exists_section_of_eq_zero d_zero_hom
  | succ k =>
    obtain ⟨r, hr⟩ := exists_retraction_boundaries hC hH k
    have := Module.Projective.of_split _ r hr
    exact exists_section_of_projective (d := (C.d (k + 1) k).hom)

/-- For a nonnegative complex of projectives with projective homology, the canonical map
`Hₙ(C) ⊗_A M → Hₙ(C ⊗_A M)` is bijective for every `A`-module `M`. -/
theorem comparison_bijective (hC : ∀ n, Module.Projective A (C.X n))
    (hH : ∀ n, Module.Projective A (H C n)) (n : ℕ) :
    Function.Bijective (comparison C M n) := by
  obtain ⟨σ, hσ⟩ := exists_section_cycles hC hH n
  obtain ⟨r, hr⟩ : ∃ r : C.X (n - 1) →ₗ[A] range (C.d n (n - 1)).hom,
      r ∘ₗ (range (C.d n (n - 1)).hom).subtype = LinearMap.id := by
    cases n with
    | zero => exact exists_retraction_of_eq_zero d_zero_hom
    | succ k => exact exists_retraction_boundaries hC hH k
  exact cmp_bijective (d_comp_d_hom C n) σ hσ r hr

/-- The comparison isomorphism `Hₙ(C) ⊗_A M ≃ Hₙ(C ⊗_A M)`. -/
noncomputable def comparisonEquiv (hC : ∀ n, Module.Projective A (C.X n))
    (hH : ∀ n, Module.Projective A (H C n)) (n : ℕ) :
    H C n ⊗[A] M ≃ₗ[A] H (tensorRight C M) n :=
  LinearEquiv.ofBijective (comparison C M n) (comparison_bijective M hC hH n)

@[simp] theorem comparisonEquiv_apply (hC : ∀ n, Module.Projective A (C.X n))
    (hH : ∀ n, Module.Projective A (H C n)) (n : ℕ) (x : H C n ⊗[A] M) :
    comparisonEquiv M hC hH n x = comparison C M n x :=
  rfl

end Complex

end StableAdams.ArithmeticFractureSquare.ProjectiveTensor
