module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpace.WedgeGenerators
public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.CWRelativeHomology
public import StableAdams.Topology.CWComplex.Abstract.SequentialAttachment
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.Isomorphism
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.ExtremallyDisconnected
public import Std.Internal.Order.Automation
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.Disk
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative homology of disk attachments, and the homotopy of a wedge of spheres

* `daPair a`: the actual pair `(X ∪_a ⊔ D^{n_i}, X)`, and `dcell a i : (D^{n_i}, S^{n_i-1}) ⟶
  daPair a` the characteristic pair maps; `isColimit_dcell`: the relative singular homology of the
  pair is the coproduct of the `H_m(D^{n_i}, S^{n_i-1})` along the `dcell`
  (`AttachRelHom.isColimit_attach`, transported along `catDiskAttachHomeo`);
* `iSup_range_eq_top_of_isColimit`: the legs of a coproduct cofan of modules jointly span;
* `freeToWedge A m : FreeAddCommGroup A →+ π_{m+2}(⋁_A S^{m+2})`, `[a] ↦ gen a`, and
  `freeToWedge_bijective`: it is an isomorphism (`π_n(⋁ Sⁿ) ≅ F(A)` with the generator spheres as
  basis).

Coefficients: `ULift ℤ` in `ModuleCat.{u}`, so that every universe is covered.
-/

open CategoryTheory Limits Topology Set Metric TauCeti
open StableAdams.ArithmeticFractureSquare.AttachRelHom StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.CWHEP
open scoped Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.AbelianPresentation

/-- The coefficient object `ULift ℤ`. -/
abbrev KR : ModuleCat.{u} KZ.{u} := ModuleCat.of KZ.{u} KZ.{u}

/-- Singular homology with `ULift ℤ` coefficients. -/
abbrev HH (X : Type u) [TopologicalSpace X] (m : ℕ) : ModuleCat.{u} KZ.{u} :=
  ((singularChains KZ.{u}).obj (TopCat.of X)).homology m

/-- The map induced on singular homology. -/
abbrev hmap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (m : ℕ) :
    HH X m ⟶ HH Y m :=
  HomologicalComplex.homologyMap ((singularChains KZ.{u}).map (TopCat.ofHom f)) m

/-- The disk pair `(D^d, S^{d-1})`. -/
abbrev DPair (d : ℕ) : TopPair.{u} :=
  TopPair.of (TopCat.diskBoundaryInclusion.{u} d)
    (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion d).isEmbedding

section Pairs

variable {ι : Type u} (n : ι → ℕ) {X : Type u} [TopologicalSpace X]
  (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, X))

/-- The pair `(X ∪_a ⊔ D^{n_i}, X)` of an actual disk attachment. -/
abbrev daPair : TopPair.{u} :=
  TopPair.of (TopCat.ofHom (diskBase a)) (diskAttach_props.{u, u, 0} n a).1.isEmbedding

/-- The pair map from the categorical attachment pair to the concrete one. -/
def fromCat : attachPair (diskPairs n) (catDiskMaps n a) ⟶ daPair n a :=
  TopPair.ofHom (TopCat.ofHom (catToDisk n a)) (𝟙 _) (by ext z; rfl)

/-- The pair map from the concrete attachment pair to the categorical one. -/
def toCat : daPair n a ⟶ attachPair (diskPairs n) (catDiskMaps n a) :=
  TopPair.ofHom (TopCat.ofHom (diskToCat n a)) (𝟙 _) (by ext z; rfl)

instance isIso_fromCat : IsIso (fromCat n a) :=
  ⟨⟨toCat n a, TopPair.hom_ext_of_fst _ (by ext q; exact diskToCat_catToDisk n a q),
    TopPair.hom_ext_of_fst _ (by ext p; exact catToDisk_diskToCat n a p)⟩⟩

/-- The characteristic pair map `(D^{n_i}, S^{n_i - 1}) ⟶ (X ∪_a ⊔ D, X)` of the disk `i`. -/
def dcell (i : ι) : DPair.{u} (n i) ⟶ daPair n a :=
  cellMap (diskPairs n) (catDiskMaps n a) i ≫ fromCat n a

theorem dcell_fst_apply (i : ι) (z : TopCat.disk.{u} (n i)) :
    TopPair.Hom.fst (dcell n a i) z = diskCell a i ((diskHomeo.{u} (n i)).symm z) := rfl

theorem dcell_snd_apply (i : ι) (z : TopCat.diskBoundary.{u} (n i)) :
    TopPair.Hom.snd (dcell n a i) z = a i ((sphereHomeo.{u} (n i)).symm z) := rfl

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete ι) C]

/-- **The relative homology of a disk attachment is the coproduct of the disk pairs'**, along the
characteristic pair maps. -/
def isColimit_dcell (R : C) (m : ℕ) :
    IsColimit (Cofan.mk ((daPair n a).singularHomology R m)
      fun i => TopPair.singularHomologyMap (dcell n a i) R m) :=
  have := isIso_singularHomologyMap_of_isIso (fromCat n a) R m
  IsColimit.ofIsoColimit (isColimit_attach (diskPairs n) (catDiskMaps n a) R m)
    (Cofan.ext (asIso (TopPair.singularHomologyMap (fromCat n a) R m)) fun i => by
      change TopPair.singularHomologyMap _ R m ≫ TopPair.singularHomologyMap _ R m =
        TopPair.singularHomologyMap (cellMap (diskPairs n) (catDiskMaps n a) i ≫ fromCat n a) R m
      rw [TopPair.singularHomologyMap_comp])

end Pairs

/-! ### Coproduct cofans of modules -/

section Cofans

variable {R : Type u} [Ring R] {β : Type u} {M : β → ModuleCat.{u} R} {N : ModuleCat.{u} R}
  {f : ∀ i, M i ⟶ N}

/-- **The legs of a coproduct cofan of modules jointly span.** -/
theorem iSup_range_eq_top_of_isColimit (hc : IsColimit (Cofan.mk N f)) :
    ⨆ i, LinearMap.range (f i).hom = ⊤ := by
  set S := ⨆ i, LinearMap.range (f i).hom
  let q : N ⟶ ModuleCat.of R (N ⧸ S) := ModuleCat.ofHom S.mkQ
  have hq : q = 0 := Cofan.IsColimit.hom_ext hc _ _ fun i => by
    ext x
    change S.mkQ (f i x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact le_iSup (fun i => LinearMap.range (f i).hom) i ⟨x, rfl⟩
  refine eq_top_iff.2 fun y _ => ?_
  have : S.mkQ y = 0 := congrArg (fun g => g.hom y) hq
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

/-- An additive subgroup containing the ranges of all legs of a coproduct cofan of modules is
everything. -/
theorem addSubgroup_eq_top_of_isColimit (hc : IsColimit (Cofan.mk N f)) (S : AddSubgroup N)
    (hS : ∀ r : R, ∀ y ∈ S, r • y ∈ S) (h : ∀ i x, f i x ∈ S) : S = ⊤ := by
  let S' : Submodule R N := { S with smul_mem' := fun r y hy => hS r y hy }
  have : S' = ⊤ := eq_top_iff.2 ((iSup_range_eq_top_of_isColimit hc).symm.le.trans
    (iSup_le fun i => by rintro _ ⟨x, rfl⟩; exact h i x))
  refine eq_top_iff.2 fun y _ => ?_
  have hy : y ∈ S' := this ▸ Submodule.mem_top
  exact hy

/-- The leg of a coproduct cofan over a one-element index is an isomorphism. -/
theorem isIso_leg_of_isColimit_punit {M : PUnit.{u + 1} → ModuleCat.{u} R}
    {f : ∀ i, M i ⟶ N} (hc : IsColimit (Cofan.mk N f)) : IsIso (f PUnit.unit) :=
  ⟨⟨Cofan.IsColimit.desc hc fun _ => 𝟙 _, Cofan.IsColimit.fac hc _ PUnit.unit,
    Cofan.IsColimit.hom_ext hc _ _ fun i => by
      rw [← Category.assoc, Cofan.IsColimit.fac hc _ i, Category.id_comp]
      exact (Category.comp_id _).symm⟩⟩

end Cofans

/-! ### The pair `(⋁ S^d, pt)` -/

section WedgePair

theorem isZero_homology_pt (m : ℕ) (hm : m ≠ 0) :
    IsZero ((TopCat.toSSet.obj (TopCat.of Pt.{u})).homology KR.{u} m) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{u} KZ.{u}) m KR.{u} (TopCat.of Pt.{u}) hm

variable (A : Type u) (m : ℕ)

/-- The pair `(⋁_A S^{m+2}, pt)`. -/
abbrev wedgePair : TopPair.{u} := daPair (fun _ : A => m + 2) (ptMaps A (m + 2))

/-- The map `H_{m+2}(⋁ S^{m+2}) → H_{m+2}(⋁ S^{m+2}, pt)`. -/
abbrev wedgePi : HH (Wedge A (m + 2)) (m + 2) ⟶ (wedgePair A m).singularHomology KR.{u} (m + 2) :=
  (wedgePair A m).singularHomologyπ KR.{u} (m + 2)

/-- **`H_{m+2}(⋁ S^{m+2}) ≅ H_{m+2}(⋁ S^{m+2}, pt)`** (the point has no homology in positive
degrees). -/
theorem wedgePi_bijective : Function.Bijective (wedgePi A m).hom := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((wedgePair A m).singularHomology_exact_space KR.{u} (m + 2)) x hx
    rw [@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
      (isZero_homology_pt.{u} (m + 2) (by omega))) y 0]
    exact map_zero _
  · intro y
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((wedgePair A m).singularHomology_exact_relative KR.{u} (m + 2) (m + 1)) y
      (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
        (isZero_homology_pt.{u} (m + 1) (by omega))) _ _)
    exact ⟨x, hx⟩

/-- The Hurewicz map of the wedge. -/
abbrev hW : Additive (HomotopyGroup (Fin (m + 2)) (Wedge A (m + 2)) (wedgePt A (m + 2))) →+
    HH (Wedge A (m + 2)) (m + 2) :=
  hurewiczHomU (wedgePt A (m + 2)) (m + 1)

theorem hW_bijective : Function.Bijective (hW A m) :=
  hurewiczHomU_bijective (subsingleton_homotopyGroup_wedge (A := A) (d := m + 2))

/-- The composite `π_{m+2}(⋁ S^{m+2}) → H_{m+2}(⋁ S^{m+2}, pt)`. -/
abbrev piToRel : Additive (HomotopyGroup (Fin (m + 2)) (Wedge A (m + 2)) (wedgePt A (m + 2))) →+
    ((wedgePair A m).singularHomology KR.{u} (m + 2) : ModuleCat.{u} KZ.{u}) :=
  (wedgePi A m).hom.toAddMonoidHom.comp (hW A m)

theorem piToRel_bijective : Function.Bijective (piToRel A m) :=
  (wedgePi_bijective A m).comp (hW_bijective A m)

/-- The pair map of the wedge inclusion of the summand `a`. -/
def wedgeInclPair (a : A) : wedgePair Pt.{u} m ⟶ wedgePair A m :=
  TopPair.ofHom (TopCat.ofHom (wedgeIncl (d := m + 2) a)) (𝟙 _) (by ext z; rfl)

theorem dcell_wedgeInclPair (a : A) :
    dcell _ (ptMaps Pt.{u} (m + 2)) PUnit.unit ≫ wedgeInclPair A m a =
      dcell _ (ptMaps A (m + 2)) a :=
  TopPair.hom_ext_of_fst _ (by
    ext z
    exact wedgeIncl_cell (d := m + 2) a _)

theorem piToRel_wedgeIncl (a : A)
    (x : Additive (HomotopyGroup (Fin (m + 2)) (Wedge Pt.{u} (m + 2)) (wedgePt Pt.{u} (m + 2)))) :
    piToRel A m (Additive.ofMul (HomotopyGroup.map (wedgeIncl (d := m + 2) a) (bar_pt _) x.toMul))
      = TopPair.singularHomologyMap (wedgeInclPair A m a) KR.{u} (m + 2) (piToRel Pt.{u} m x) := by
  change (wedgePi A m).hom (hurewiczHomU _ (m + 1) _) =
    TopPair.singularHomologyMap (wedgeInclPair A m a) KR.{u} (m + 2)
      ((wedgePi Pt.{u} m).hom (hurewiczHomU _ (m + 1) x))
  rw [← hurewiczHomU_naturality]
  have h := TopPair.singularHomologyπ_naturality (wedgeInclPair A m a) KR.{u} (m + 2)
  exact congrArg (fun g => g.hom (hurewiczHomU (wedgePt Pt.{u} (m + 2)) (m + 1) x)) h

end WedgePair

/-! ### The generator of `H_{m+2}(D^{m+2}, S^{m+1})` and `π_{m+2}(⋁ S^{m+2}) ≅ F(A)` -/

section Free

variable (m : ℕ)

/-- The leg of the one-disk wedge: `H_{m+2}(D, S) → H_{m+2}(S^{m+2}, pt)`. -/
abbrev c1 : (DPair.{u} (m + 2)).singularHomology KR.{u} (m + 2) ⟶
    (wedgePair Pt.{u} m).singularHomology KR.{u} (m + 2) :=
  TopPair.singularHomologyMap (dcell (fun _ : Pt.{u} => m + 2) (ptMaps Pt.{u} (m + 2)) PUnit.unit)
    KR.{u} (m + 2)

instance isIso_c1 : IsIso (c1.{u} m) :=
  isIso_leg_of_isColimit_punit (isColimit_dcell _ (ptMaps Pt.{u} (m + 2)) KR.{u} (m + 2))

/-- **The disk generator** `ξ ∈ H_{m+2}(D^{m+2}, S^{m+1})`: the class whose image in
`H_{m+2}(S^{m+2}, pt)` is the Hurewicz image of the generator sphere. -/
def xi : ((DPair.{u} (m + 2)).singularHomology KR.{u} (m + 2) : ModuleCat.{u} KZ.{u}) :=
  (inv (c1.{u} m)).hom (piToRel Pt.{u} m (Additive.ofMul (gen Pt.{u} (m + 2) PUnit.unit)))

theorem c1_xi : (c1.{u} m).hom (xi m) =
    piToRel Pt.{u} m (Additive.ofMul (gen Pt.{u} (m + 2) PUnit.unit)) := by
  change ((inv (c1.{u} m)) ≫ c1 m).hom _ = _
  rw [IsIso.inv_hom_id]
  rfl

variable (A : Type u)

/-- **The generator spheres go to the disk generator**: the Hurewicz image of `gen a` in
`H_{m+2}(⋁ S^{m+2}, pt)` is the image of `ξ` under the characteristic pair map of `a`. -/
theorem piToRel_gen (a : A) :
    piToRel A m (Additive.ofMul (gen A (m + 2) a)) =
      (TopPair.singularHomologyMap (dcell _ (ptMaps A (m + 2)) a) KR.{u} (m + 2)).hom (xi m) := by
  have h := piToRel_wedgeIncl A m a (Additive.ofMul (gen Pt.{u} (m + 2) PUnit.unit))
  rw [toMul_ofMul, map_wedgeIncl_gen] at h
  rw [h, ← c1_xi, ← dcell_wedgeInclPair A m a, TopPair.singularHomologyMap_comp]
  rfl

theorem xi_free : Function.Bijective fun r : KZ.{u} => r • xi.{u} m := by
  obtain ⟨θ, hθ⟩ := exists_addEquiv_int_gen.{u} m
  set g := Additive.ofMul (gen Pt.{u} (m + 2) PUnit.unit)
  have h1 : Function.Bijective fun r : KZ.{u} => kzEquiv r • g := by
    have hθg : ∀ r : KZ.{u}, θ (kzEquiv r • g) = kzEquiv r := fun r => by
      rw [map_zsmul, hθ, smul_eq_mul, mul_one]
    have : (θ ∘ fun r : KZ.{u} => kzEquiv r • g) = kzEquiv := funext hθg
    have hb : Function.Bijective (θ ∘ fun r : KZ.{u} => kzEquiv r • g) := by
      rw [this]; exact kzEquiv.bijective
    exact (θ.bijective.of_comp_iff' _).1 hb
  have h2 : Function.Bijective ((c1.{u} m).hom ∘ fun r : KZ.{u} => r • xi.{u} m) := by
    have : ((c1.{u} m).hom ∘ fun r : KZ.{u} => r • xi.{u} m) =
        (piToRel Pt.{u} m) ∘ fun r : KZ.{u} => kzEquiv r • g := by
      funext r
      simp only [Function.comp_apply, c1_xi, kz_smul_eq_zsmul, map_zsmul, g]
    rw [this]
    exact (piToRel_bijective Pt.{u} m).comp h1
  have hc : Function.Bijective (c1.{u} m).hom :=
    (ConcreteCategory.bijective_of_isIso (c1.{u} m))
  exact (hc.of_comp_iff' _).1 h2

/-- The map `F(A) → π_{m+2}(⋁_A S^{m+2})` sending `[a]` to the generator sphere `a`. -/
def freeToWedge : FreeAddCommGroup A →+
    Additive (HomotopyGroup (Fin (m + 2)) (Wedge A (m + 2)) (wedgePt A (m + 2))) :=
  FreeAddCommGroup.lift fun a => Additive.ofMul (gen A (m + 2) a)

@[simp] theorem freeToWedge_of (a : A) :
    freeToWedge m A (FreeAddCommGroup.of a) = Additive.ofMul (gen A (m + 2) a) :=
  FreeAddCommGroup.lift_apply_of _ a

/-- The coordinate functional `H_{m+2}(D, S) ≃ ULift ℤ` of the disk generator. -/
def xiCoord : ((DPair.{u} (m + 2)).singularHomology KR.{u} (m + 2) : ModuleCat.{u} KZ.{u}) ≃ₗ[KZ.{u}]
    KZ.{u} :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton KZ.{u} _ (xi.{u} m))
    (by
      have h : ⇑(LinearMap.toSpanSingleton KZ.{u} _ (xi.{u} m)) = fun r : KZ.{u} => r • xi.{u} m :=
        funext fun r => rfl
      rw [h]
      exact xi_free m)).symm

theorem xiCoord_xi : xiCoord m (xi.{u} m) = 1 := by
  rw [xiCoord, LinearEquiv.symm_apply_eq]
  simp

/-- **`π_{m+2}(⋁_A S^{m+2}) ≅ F(A)`**: the map `[a] ↦ gen a` is bijective. -/
theorem freeToWedge_bijective : Function.Bijective (freeToWedge m A) := by
  let Ψ := (piToRel A m).comp (freeToWedge m A)
  have hΨ : ∀ a, Ψ (FreeAddCommGroup.of a) =
      (TopPair.singularHomologyMap (dcell _ (ptMaps A (m + 2)) a) KR.{u} (m + 2)).hom (xi m) :=
    fun a => by rw [AddMonoidHom.comp_apply, freeToWedge_of]; exact piToRel_gen m A a
  have hc := isColimit_dcell (fun _ : A => m + 2) (ptMaps A (m + 2)) KR.{u} (m + 2)
  -- injectivity, by the coordinate map of the coproduct
  let L : (wedgePair A m).singularHomology KR.{u} (m + 2) ⟶ ModuleCat.of KZ.{u} (A →₀ KZ.{u}) :=
    Cofan.IsColimit.desc hc fun a => ModuleCat.ofHom ((Finsupp.lsingle a) ∘ₗ (xiCoord m).toLinearMap)
  have hL : ∀ a, L.hom (Ψ (FreeAddCommGroup.of a)) = Finsupp.single a 1 := fun a => by
    rw [hΨ]
    have := congrArg (fun g => g.hom (xi m)) (Cofan.IsColimit.fac hc
      (fun a => ModuleCat.ofHom ((Finsupp.lsingle a) ∘ₗ (xiCoord m).toLinearMap)) a)
    refine this.trans ?_
    change Finsupp.lsingle (R := KZ.{u}) (M := KZ.{u}) a (xiCoord m (xi m)) = _
    rw [xiCoord_xi, Finsupp.lsingle_apply]
  have hLΨ : L.hom.toAddMonoidHom.comp Ψ =
      (Finsupp.mapRange.addMonoidHom kzEquiv.{u}.symm.toAddMonoidHom).comp
        (FreeAddCommGroup.equivFinsupp A).toAddMonoidHom := by
    refine FreeAddCommGroup.lift_ext _ _ fun a => ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hL]
    simp [FreeAddCommGroup.equivFinsupp, FreeAddCommGroup.toFinsupp_of]
  have hΨi : Function.Injective Ψ := by
    have hi : Function.Injective ((Finsupp.mapRange.addMonoidHom kzEquiv.{u}.symm.toAddMonoidHom).comp
        (FreeAddCommGroup.equivFinsupp A).toAddMonoidHom) :=
      (Finsupp.mapRange_injective _ (map_zero _) kzEquiv.{u}.symm.injective).comp
        (FreeAddCommGroup.equivFinsupp A).injective
    rw [← hLΨ] at hi
    exact fun x y hxy => hi (by simp only [AddMonoidHom.comp_apply, hxy])
  -- surjectivity, by the joint spanning of the legs
  have hΨs : Function.Surjective Ψ := by
    have hS : ∀ r : KZ.{u}, ∀ y ∈ Ψ.range, r • y ∈ Ψ.range := by
      rintro r _ ⟨f, rfl⟩
      exact ⟨kzEquiv r • f, by rw [map_zsmul, kz_smul_eq_zsmul]⟩
    have htop := addSubgroup_eq_top_of_isColimit hc Ψ.range hS fun a x => by
      obtain ⟨r, rfl⟩ := (xi_free m).2 x
      change (TopPair.singularHomologyMap _ KR.{u} (m + 2)).hom (r • xi m) ∈ Ψ.range
      rw [map_smul, ← hΨ]
      exact hS r _ ⟨_, rfl⟩
    intro y
    have : y ∈ Ψ.range := htop ▸ AddSubgroup.mem_top y
    exact this
  refine ⟨fun x y hxy => hΨi (by simp only [Ψ, AddMonoidHom.comp_apply, hxy]), fun x => ?_⟩
  obtain ⟨f, hf⟩ := hΨs (piToRel A m x)
  exact ⟨f, (piToRel_bijective A m).1 hf⟩

/-- **`F(A) ≃+ π_{m+2}(⋁_A S^{m+2})`**, `[a] ↦ gen a`. -/
def freeWedgeEquiv : FreeAddCommGroup A ≃+
    Additive (HomotopyGroup (Fin (m + 2)) (Wedge A (m + 2)) (wedgePt A (m + 2))) :=
  AddEquiv.ofBijective (freeToWedge m A) (freeToWedge_bijective m A)

end Free

end StableAdams.ArithmeticFractureSquare.AbelianPresentation
