module

public import StableAdams.CategoryTheory.Pro.ContravariantColimit
public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.CoskeletalTowerInvariance
public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.ArbitraryCoefficients
public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomotopyCategory
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.AugmentationKernelHomology
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.RhoKernel
import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# ♮-isomorphisms give the arbitrary-coefficient comparison

The argument of `ConstCoh.bijective_clMap_of_isIso_natMap` uses only that the cohomology functor
inverts weak equivalences and the coskeletal section maps above a fixed level. Here it is run for
an arbitrary `Φ : SSet ⥤ (ModuleCat k)ᵒᵖ` with these two properties (`GenNat`), and instantiated at
`Φ_M = Hom_k(H_n(-; k), M)` for every `k`-vector space `M`:

* **`hProCohAll_of_isIso_natMap`**: a strict map of cofiltered diagrams whose ♮-tower map is an
  isomorphism in `Pro(Ho)` satisfies `HProCohSurjAll` and `HProCohInjAll` in every degree.

Uniform pro-isomorphisms compose (`hPro_comp`) and cancel along objectwise homology isomorphisms
(`hPro_cancel_left`).
-/

noncomputable section

universe u w₁ w₂ v₁ u₁

open CategoryTheory Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory AlgebraicGeometry HomotopicalAlgebra

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

namespace GenNat

open ProCl Pro CoskTest

variable {k : Type u} [Field k] (Φ : SSet.{u} ⥤ (ModuleCat.{u} k)ᵒᵖ)
  (hΦ : SSetW.weakEquivalences.{u}.IsInvertedBy Φ)

/-- `Φ` on the homotopy category. -/
def ΦHo : Ho.{u} ⥤ (ModuleCat.{u} k)ᵒᵖ := Localization.Construction.lift Φ hΦ

lemma ΦHo_map_toHo {K L : SSet.{u}} (f : K ⟶ L) : (ΦHo Φ hΦ).map (toHo.map f) = Φ.map f := by
  have := Functor.congr_hom (Localization.Construction.fac Φ hΦ) f
  simp only [Functor.comp_map] at this
  exact this

variable (N₀ : ℕ) (hc : ∀ {N : ℕ}, N₀ ≤ N → ∀ K : SSet.{u},
  IsIso (Φ.map (iR.app K ≫ unitC (fibR.obj K) N)))

include hc in
lemma isIso_ΦHo_coskEta {N : ℕ} (h : N₀ ≤ N) (K : SSet.{u}) :
    IsIso ((ΦHo Φ hΦ).map ((coskEta N).app K)) := by
  change IsIso ((ΦHo Φ hΦ).map (toHo.map (iR.app K ≫ unitC (fibR.obj K) N)))
  rw [ΦHo_map_toHo]
  exact hc h K

/-- Pullback along `coskEta N`. -/
def etaPb (N : ℕ) (K : SSet.{u}) (d : ((ΦHo Φ hΦ).obj ((coskSection N).obj K)).unop) :
    (Φ.obj K).unop :=
  pb (ΦHo Φ hΦ) ((coskEta N).app K) d

include hc in
lemma bijective_etaPb {N : ℕ} (h : N₀ ≤ N) (K : SSet.{u}) : Function.Bijective (etaPb Φ hΦ N K) := by
  have := isIso_ΦHo_coskEta Φ hΦ N₀ hc h K
  exact ConcreteCategory.bijective_of_isIso ((ΦHo Φ hΦ).map ((coskEta N).app K)).unop

lemma etaPb_cosk {N : ℕ} {K L : SSet.{u}} (a : K ⟶ L)
    (d : ((ΦHo Φ hΦ).obj ((coskSection N).obj L)).unop) :
    etaPb Φ hΦ N K (pb (ΦHo Φ hΦ) ((coskSection N).map a) d) = pb Φ a (etaPb Φ hΦ N L d) := by
  unfold etaPb
  rw [← pb_comp, ← (coskEta N).naturality, pb_comp]
  change ((ΦHo Φ hΦ).map (toHo.map a)).unop.hom _ = _
  rw [ΦHo_map_toHo]
  rfl

lemma etaPb_tau {N M : ℕ} (h : N ≤ M) (K : SSet.{u})
    (d : ((ΦHo Φ hΦ).obj ((coskSection N).obj K)).unop) :
    etaPb Φ hΦ M K (pb (ΦHo Φ hΦ) (tau K h) d) = etaPb Φ hΦ N K d := by
  unfold etaPb
  rw [← pb_comp, coskEta_comp_tau]

section tower

variable (P : Obj.{w₁, w₂} SSet.{u})

lemma etaPb_natF {x y : P.I × ℕᵒᵖ} (a : x ⟶ y) (d : ((ΦHo Φ hΦ).obj ((natF P).obj y)).unop) :
    etaPb Φ hΦ x.2.unop (P.F.obj x.1) (pb (ΦHo Φ hΦ) ((natF P).map a) d) =
      pb Φ (P.F.map a.1) (etaPb Φ hΦ y.2.unop (P.F.obj y.1) d) := by
  change etaPb Φ hΦ x.2.unop (P.F.obj x.1)
    (pb (ΦHo Φ hΦ) ((coskSection x.2.unop).map (P.F.map a.1) ≫ tau _ (leOfHom a.2.unop)) d) = _
  rw [pb_comp, etaPb_cosk, etaPb_tau]

/-- The pullback of a class at level `x` of the ♮-tower. -/
def backVal (x : P.I × ℕᵒᵖ) (d : ((ΦHo Φ hΦ).obj ((natF P).obj x)).unop) : Cl Φ P :=
  cl (Φ := Φ) x.1 (etaPb Φ hΦ x.2.unop (P.F.obj x.1) d)

lemma backVal_restrict {y x : P.I × ℕᵒᵖ} (a : y ⟶ x) (d : ((ΦHo Φ hΦ).obj ((natF P).obj x)).unop) :
    backVal Φ hΦ P x d = backVal Φ hΦ P y (pb (ΦHo Φ hΦ) ((natF P).map a) d) := by
  unfold backVal
  rw [etaPb_natF]
  exact cl_restrict (Φ := Φ) (X := P) a.1 _

/-- Pulling back the ♮-tower colimit to the colimit of `P`. -/
def natBack : Cl (ΦHo Φ hΦ) (natObj P) → Cl Φ P :=
  Cl.lift (fun x d => backVal Φ hΦ P x d) fun a d => backVal_restrict Φ hΦ P a d

lemma natBack_cl (x : P.I × ℕᵒᵖ) (d : ((ΦHo Φ hΦ).obj ((natF P).obj x)).unop) :
    natBack Φ hΦ P (cl (Φ := ΦHo Φ hΦ) (X := natObj P) x d) =
      cl (Φ := Φ) x.1 (etaPb Φ hΦ x.2.unop (P.F.obj x.1) d) := rfl

/-- The inverse of `etaPb N₀`. -/
def etaInvH (K : SSet.{u}) : (Φ.obj K).unop → ((ΦHo Φ hΦ).obj ((coskSection N₀).obj K)).unop :=
  (Equiv.ofBijective _ (bijective_etaPb Φ hΦ N₀ hc le_rfl K)).symm

lemma etaPb_etaInvH (K : SSet.{u}) (c : (Φ.obj K).unop) :
    etaPb Φ hΦ N₀ K (etaInvH Φ hΦ N₀ hc K c) = c :=
  (Equiv.ofBijective _ (bijective_etaPb Φ hΦ N₀ hc le_rfl K)).apply_symm_apply c

include hc in
lemma cl_eq_of_etaPb {x y z : P.I × ℕᵒᵖ} (a : z ⟶ x) (b : z ⟶ y) (hz : N₀ ≤ z.2.unop)
    (d : ((ΦHo Φ hΦ).obj ((natF P).obj x)).unop) (e : ((ΦHo Φ hΦ).obj ((natF P).obj y)).unop)
    (h : pb Φ (P.F.map a.1) (etaPb Φ hΦ x.2.unop (P.F.obj x.1) d) =
      pb Φ (P.F.map b.1) (etaPb Φ hΦ y.2.unop (P.F.obj y.1) e)) :
    cl (Φ := ΦHo Φ hΦ) (X := natObj P) x d = cl (Φ := ΦHo Φ hΦ) (X := natObj P) y e := by
  rw [cl_restrict (Φ := ΦHo Φ hΦ) (X := natObj P) a, cl_restrict (Φ := ΦHo Φ hΦ) (X := natObj P) b]
  congr 1
  apply (bijective_etaPb Φ hΦ N₀ hc hz _).1
  exact (etaPb_natF Φ hΦ P a d).trans (h.trans (etaPb_natF Φ hΦ P b e).symm)

/-- The level-`N₀` representative. -/
def fwdVal (i : P.I) (c : (Φ.obj (P.F.obj i)).unop) : Cl (ΦHo Φ hΦ) (natObj P) :=
  cl (Φ := ΦHo Φ hΦ) (X := natObj P) (i, op N₀) (etaInvH Φ hΦ N₀ hc (P.F.obj i) c)

lemma fwdVal_restrict {l i : P.I} (a : l ⟶ i) (c : (Φ.obj (P.F.obj i)).unop) :
    fwdVal Φ hΦ N₀ hc P i c = fwdVal Φ hΦ N₀ hc P l (pb Φ (P.F.map a) c) := by
  unfold fwdVal
  refine cl_eq_of_etaPb Φ hΦ N₀ hc P (z := (l, op N₀))
    ((a, 𝟙 _) : ((l, op N₀) : P.I × ℕᵒᵖ) ⟶ (i, op N₀)) (𝟙 _) le_rfl _ _ ?_
  erw [etaPb_etaInvH, etaPb_etaInvH]
  change pb Φ (P.F.map a) c = pb Φ (P.F.map (𝟙 l)) (pb Φ (P.F.map a) c)
  rw [P.F.map_id, pb_id]

/-- The level-`N₀` representative of a class of `P`. -/
def natFwd : Cl Φ P → Cl (ΦHo Φ hΦ) (natObj P) :=
  Cl.lift (fwdVal Φ hΦ N₀ hc P) fun a c => fwdVal_restrict Φ hΦ N₀ hc P a c

lemma natBack_natFwd (x : Cl Φ P) : natBack Φ hΦ P (natFwd Φ hΦ N₀ hc P x) = x := by
  obtain ⟨i, c, rfl⟩ := cl_surjective x
  exact congrArg (cl (Φ := Φ) (X := P) i) (etaPb_etaInvH Φ hΦ N₀ hc (P.F.obj i) c)

lemma natFwd_natBack (x : Cl (ΦHo Φ hΦ) (natObj P)) :
    natFwd Φ hΦ N₀ hc P (natBack Φ hΦ P x) = x := by
  obtain ⟨⟨i, N⟩, d, rfl⟩ := cl_surjective x
  rw [natBack_cl]
  refine cl_eq_of_etaPb Φ hΦ N₀ hc P (z := (i, op (max N.unop N₀)))
    ((𝟙 i, (homOfLE (le_max_right N.unop N₀)).op) :
      ((i, op (max N.unop N₀)) : P.I × ℕᵒᵖ) ⟶ (i, op N₀))
    ((𝟙 i, (homOfLE (le_max_left N.unop N₀)).op) :
      ((i, op (max N.unop N₀)) : P.I × ℕᵒᵖ) ⟶ (i, N))
    (le_max_right _ _) _ _ ?_
  erw [etaPb_etaInvH]

include hc in
theorem natBack_bijective : Function.Bijective (natBack Φ hΦ P) :=
  Function.bijective_iff_has_inverse.2
    ⟨natFwd Φ hΦ N₀ hc P, natFwd_natBack Φ hΦ N₀ hc P, natBack_natFwd Φ hΦ N₀ hc P⟩

end tower

theorem natBack_natural {P Q : Obj.{w₁, w₂} SSet.{u}} (φ : P ⟶ Q) (x : Cl (ΦHo Φ hΦ) (natObj Q)) :
    natBack Φ hΦ P (clMap (ΦHo Φ hΦ) (natMap φ) x) = clMap Φ φ (natBack Φ hΦ Q x) := by
  obtain ⟨⟨j, N⟩, d, rfl⟩ := cl_surjective x
  obtain ⟨i, a, ha⟩ := Germ.mk_surjective (Hom.app φ j)
  have hN : Hom.app (natMap φ) (j, N) =
      Germ.mk (X := natObj P) (i, N) ((coskSection N.unop).map a) := by
    change natGermOf (Hom.app φ j) = _
    rw [ha, natGermOf_mk]
  rw [clMap_cl_of_app _ hN, natBack_cl, natBack_cl, clMap_cl_of_app φ ha]
  exact congrArg (cl (Φ := Φ) (X := P) i) (etaPb_cosk Φ hΦ a d)

include hΦ hc in
/-- **A ♮-isomorphism in `Pro(Ho)` induces bijections of `Φ`-colimits.** -/
theorem bijective_clMap_of_isIso_natMap {P Q : Obj.{w₁, w₂} SSet.{u}} (φ : P ⟶ Q)
    [IsIso (natMap φ)] : Function.Bijective (clMap Φ φ) := by
  have h : clMap Φ φ ∘ natBack Φ hΦ Q = natBack Φ hΦ P ∘ clMap (ΦHo Φ hΦ) (natMap φ) :=
    funext fun x => (natBack_natural Φ hΦ φ x).symm
  have hb : Function.Bijective (clMap Φ φ ∘ natBack Φ hΦ Q) := by
    rw [h]
    exact (natBack_bijective Φ hΦ N₀ hc P).comp (bijective_clMap_of_isIso _)
  exact (Function.Bijective.of_comp_iff _ (natBack_bijective Φ hΦ N₀ hc Q)).1 hb

section strict

variable {J : Type w₁} [Category.{w₂} J] {F G : J ⥤ SSet.{u}} (α : F ⟶ G)

lemma clMap_strictP (j : J) (d : (Φ.obj (G.obj j)).unop) :
    clMap Φ (ConstCoh.strictP α) (cl (Φ := Φ) (X := ⟨J, G⟩) j d) =
      cl (Φ := Φ) (X := ⟨J, F⟩) j (pb Φ (α.app j) d) := rfl

lemma pb_app_map {j j' : J} (f : j' ⟶ j) (d : (Φ.obj (G.obj j)).unop) :
    pb Φ (α.app j') (pb Φ (G.map f) d) = pb Φ (F.map f) (pb Φ (α.app j) d) := by
  rw [← pb_comp, ← pb_comp, α.naturality]

/-- **A bijection of `Φ`-colimits is classwise pro-surjectivity and pro-injectivity.** -/
theorem classwise_of_bijective [IsCofiltered J] (h : Function.Bijective (clMap Φ (ConstCoh.strictP α))) :
    (∀ (j : J) (c : (Φ.obj (F.obj j)).unop), ∃ (j' : J) (f : j' ⟶ j) (d : (Φ.obj (G.obj j')).unop),
        pb Φ (α.app j') d = pb Φ (F.map f) c) ∧
      ∀ (j : J) (d : (Φ.obj (G.obj j)).unop), pb Φ (α.app j) d = 0 →
        ∃ (j' : J) (f : j' ⟶ j), pb Φ (G.map f) d = 0 := by
  have : IsCofiltered (⟨J, F⟩ : Obj.{w₁, w₂} SSet.{u}).I := ‹IsCofiltered J›
  have : IsCofiltered (⟨J, G⟩ : Obj.{w₁, w₂} SSet.{u}).I := ‹IsCofiltered J›
  refine ⟨fun j c => ?_, fun j d hd => ?_⟩
  · obtain ⟨y, hy⟩ := h.2 (cl (Φ := Φ) (X := ⟨J, F⟩) j c)
    obtain ⟨j', d, rfl⟩ := cl_surjective y
    rw [clMap_strictP, cl_eq_iff (Φ := Φ) (X := ⟨J, F⟩)] at hy
    obtain ⟨l, a, b, hab⟩ := hy
    change pb Φ (F.map a) (pb Φ (α.app j') d) = pb Φ (F.map b) c at hab
    rw [← pb_app_map] at hab
    exact ⟨l, b, pb Φ (G.map a) d, hab⟩
  · have h0 : clMap Φ (ConstCoh.strictP α) (cl (Φ := Φ) (X := ⟨J, G⟩) j d) =
        clMap Φ (ConstCoh.strictP α) (cl (Φ := Φ) (X := ⟨J, G⟩) j 0) := by
      rw [clMap_strictP, clMap_strictP, hd, map_zero]
    have := h.1 h0
    rw [cl_eq_iff (Φ := Φ) (X := ⟨J, G⟩)] at this
    obtain ⟨l, a, b, hab⟩ := this
    change pb Φ (G.map a) d = pb Φ (G.map b) 0 at hab
    exact ⟨l, a, by rw [hab, map_zero]⟩

end strict

end GenNat

section coeff

open ProCl Pro CoskTest

variable {k : Type u} [Field k]

lemma HHmap_bijective_iff_Hmap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    Function.Bijective (HHmap k f n) ↔ Function.Bijective (ConstCoh.Hmap k f n) := by
  rw [← StableAdams.ArithmeticFractureSquare.BKModP.isIso_homologyMap_iff_bijective_Hmap,
    ConstCoh.Hmap_bijective_iff_isIso_homologyMap]

variable (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ)

/-- **Cohomology with coefficients `M`**, `K ↦ Hom_k(H_n(K; k), M)`. -/
def ΦM : SSet.{u} ⥤ (ModuleCat.{u} k)ᵒᵖ where
  obj K := op (ModuleCat.of k (HH k K n →ₗ[k] M))
  map f := (ModuleCat.ofHom (LinearMap.lcomp k M (HHmap k f n))).op
  map_id K := by
    refine Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun x => ?_))
    change φ (HHmap k (𝟙 K) n x) = φ x
    rw [HHmap, SSet.chainComplexMap, CategoryTheory.Functor.map_id, fdHmap_id]
    rfl
  map_comp f g := by
    refine Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun x => ?_))
    change φ (HHmap k (f ≫ g) n x) = φ (HHmap k g n (HHmap k f n x))
    rw [HHmap_comp_apply]

lemma ΦM_pb {K L : SSet.{u}} (f : K ⟶ L) (φ : HH k L n →ₗ[k] M) :
    pb (ΦM M n) f φ = φ ∘ₗ HHmap k f n := rfl

lemma isIso_ΦM_map {K L : SSet.{u}} (f : K ⟶ L) (hf : Function.Bijective (HHmap k f n)) :
    IsIso ((ΦM (k := k) M n).map f) := by
  let e := LinearEquiv.ofBijective _ hf
  have hb : Function.Bijective (LinearMap.lcomp k M (HHmap k f n)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨LinearMap.lcomp k M e.symm.toLinearMap,
      fun φ => LinearMap.ext fun x => ?_, fun φ => LinearMap.ext fun x => ?_⟩
    · change φ (e (e.symm x)) = φ x
      rw [LinearEquiv.apply_symm_apply]
    · change φ (e.symm (e x)) = φ x
      rw [LinearEquiv.symm_apply_apply]
  have : IsIso (ModuleCat.ofHom (LinearMap.lcomp k M (HHmap k f n))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  exact (inferInstance : IsIso (ModuleCat.ofHom (LinearMap.lcomp k M (HHmap k f n))).op)

theorem ΦM_inverts : SSetW.weakEquivalences.{u}.IsInvertedBy (ΦM (k := k) M n) :=
  fun _ _ f hf => isIso_ΦM_map M n f (HHmap_bijective_of_weq f hf n)

theorem ΦM_cosk {N : ℕ} (h : n + 1 ≤ N) (K : SSet.{u}) :
    IsIso ((ΦM (k := k) M n).map (iR.app K ≫ unitC (fibR.obj K) N)) := by
  refine isIso_ΦM_map M n _ ((HHmap_bijective_iff_Hmap _ n).2 ?_)
  rw [ConstCoh.Hmap_comp]
  exact (ConstCoh.Hmap_bijective_of_isWeakEquivalence k _ (iR_weq K) n).comp
    (ConstCoh.Hmap_bijective_of_bijective_app k _ n fun i hi =>
      bijective_unit_app (fibR.obj K) (hi.trans h))

variable {J : Type w₁} [Category.{w₂} J] [IsCofiltered J] {F G : J ⥤ SSet.{u}}

/-- **A ♮-isomorphism gives the arbitrary-coefficient classwise comparison.** -/
theorem hProCohAll_of_isIso_natMap (α : F ⟶ G) (h : IsIso (natMap (ConstCoh.strictP α))) (n : ℕ) :
    HProCohSurjAll (k := k) α n ∧ HProCohInjAll (k := k) α n := by
  constructor
  · intro M _ _ j c
    have hb := GenNat.bijective_clMap_of_isIso_natMap (ΦM (k := k) M n) (ΦM_inverts M n) (n + 1)
      (fun hN K => ΦM_cosk M n hN K) (ConstCoh.strictP α)
    exact (GenNat.classwise_of_bijective (ΦM (k := k) M n) α hb).1 j c
  · intro M _ _ j d hd
    have hb := GenNat.bijective_clMap_of_isIso_natMap (ΦM (k := k) M n) (ΦM_inverts M n) (n + 1)
      (fun hN K => ΦM_cosk M n hN K) (ConstCoh.strictP α)
    exact (GenNat.classwise_of_bijective (ΦM (k := k) M n) α hb).2 j d hd

end coeff

section compose

variable {k : Type u} [Field k] {J : Type u₁} [Category.{v₁} J] {F G K : J ⥤ SSet.{u}}

/-- **Uniform pro-isomorphisms compose.** -/
theorem hPro_comp (α : F ⟶ G) (β : G ⟶ K) (n : ℕ)
    (hα : HProKerZero (k := k) α n ∧ HProCokerZero (k := k) α n)
    (hβ : HProKerZero (k := k) β n ∧ HProCokerZero (k := k) β n) :
    HProKerZero (k := k) (α ≫ β) n ∧ HProCokerZero (k := k) (α ≫ β) n := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨j₁, f₁, h₁⟩ := hα.1 j
    obtain ⟨j₂, f₂, h₂⟩ := hβ.1 j₁
    refine ⟨j₂, f₂ ≫ f₁, fun c hc => ?_⟩
    rw [NatTrans.comp_app, HHmap_comp_apply] at hc
    have := h₂ _ hc
    rw [← HHmap_naturality] at this
    rw [F.map_comp, HHmap_comp_apply]
    exact h₁ _ this
  · obtain ⟨j₁, f₁, h₁⟩ := hα.2 j
    obtain ⟨j₂, f₂, h₂⟩ := hβ.2 j₁
    refine ⟨j₂, f₂ ≫ f₁, fun d => ?_⟩
    obtain ⟨g, hg⟩ := h₂ d
    obtain ⟨c, hc⟩ := h₁ g
    refine ⟨c, ?_⟩
    rw [NatTrans.comp_app, HHmap_comp_apply, hc, HHmap_naturality, hg, K.map_comp,
      HHmap_comp_apply]

/-- **Uniform pro-isomorphisms cancel along objectwise homology isomorphisms on the left.** -/
theorem hPro_cancel_left (α : F ⟶ G) (β : G ⟶ K) (n : ℕ)
    (hα : ∀ j, Function.Bijective (HHmap k (α.app j) n))
    (h : HProKerZero (k := k) (α ≫ β) n ∧ HProCokerZero (k := k) (α ≫ β) n) :
    HProKerZero (k := k) β n ∧ HProCokerZero (k := k) β n := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨j', f, hf⟩ := h.1 j
    refine ⟨j', f, fun c hc => ?_⟩
    obtain ⟨c₀, rfl⟩ := (hα j').2 c
    have h0 := hf c₀ (by rw [NatTrans.comp_app, HHmap_comp_apply, hc])
    rw [← HHmap_naturality, h0, map_zero]
  · obtain ⟨j', f, hf⟩ := h.2 j
    refine ⟨j', f, fun d => ?_⟩
    obtain ⟨c, hc⟩ := hf d
    exact ⟨HHmap k (α.app j) n c, by rw [← HHmap_comp_apply, ← NatTrans.comp_app, hc]⟩

end compose

end HolimTot

end StableAdams.EtaleHomotopyType
