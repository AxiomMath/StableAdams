module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Collapse
import all Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import all Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated
import all Mathlib.Basic.Real.Basic
import all Mathlib.Order.InitialSeg
import all TauCeti.AlgebraicTopology.Cellular.Chains
import all TauCeti.AlgebraicTopology.Disk
import all TauCeti.AlgebraicTopology.Singular.DiskSphere
import all TauCeti.Topology.CWComplex.Abstract.Classical
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.PathSpace.Moore
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all Mathlib.Topology.Defs.Filter
import all TauCeti.AlgebraicTopology.Cellular.CharacteristicMap
import all TauCeti.AlgebraicTopology.Cellular.Coproduct
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CharacteristicMaps
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.DegreeMapHomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cellular differential of `j_{s,n,k}` after the collapse to `S^{n+k}`

Supporting API for the degree computation of the cellular differential of `j_{s,n,k}`.

* `cellClass_comp_differential`: for any relative CW complex, the cellular differential applied to
  the class of an `(n+1)`-cell and followed by a map of pairs out of the `n`-th skeletal pair is the
  disk generator, the connecting morphism of the disk pair, the map induced by the attaching map
  composed with the pair map, and the quotient to relative homology;
* `collapsePair s n k`: the collapse as a map from the skeletal pair `(Xⁿ⁺ᵏ, Xⁿ⁺ᵏ⁻¹)` of `jCW` to
  the skeletal pair `(S^{n+k}, *)` of `sphereCW (n + k)`;
* `cellClass₁_comp_collapsePair`: the collapse sends the class of the `(n+k)`-cell to the class of
  the top cell of `S^{n+k}`;
* `cellClass₂_comp_differential_comp_collapsePair`: after the collapse, the cellular differential
  of `j_{s,n,k}` on the class of the `(n+k+1)`-cell is `s` times the corresponding class `Γ` for
  `j_{1,n+k,0}`.
-/

open CategoryTheory Limits Topology Set Metric TauCeti StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section Generic

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {A : Type v} [Category.{u} A] [HasCoproducts.{u} A] [Abelian A]

/-- **The cellular differential on a cell class, followed by a map of pairs.** -/
theorem cellClass_comp_differential (M : A) (n : ℕ) (j : RelCWComplex.cell C (n + 1))
    {Q : TopPair.{u}} (Φ : skeletonPair C n ⟶ Q) :
    cellClass C M (n + 1) j ≫ cellularDifferential C M n ≫ TopPair.singularHomologyMap Φ M n =
      (singularHomologyDiskBoundaryPairIso M (n + 1)).inv ≫
        (diskBoundaryPair.{u} (n + 1)).singularHomologyδ M (n + 1) n ≫
          SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd (charPair C (n + 1) j))) M n ≫
            SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst Φ)) M n ≫
              Q.singularHomologyπ M n := by
  have h1 := TopPair.singularHomologyδ_naturality M (charPair C (n + 1) j) (n + 1) n
  have h2 := TopPair.singularHomologyπ_naturality Φ M n
  simp only [cellClass, cellularDifferential, Category.assoc]
  congr 1
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h1.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  congr 1
  refine (congrArg (_ ≫ ·) h2.symm).trans ?_
  rfl

/-- `cellClass_comp_differential`, with the composite of the attaching map and the pair map
named. -/
theorem cellClass_comp_differential_eq (M : A) (n : ℕ) (j : RelCWComplex.cell C (n + 1))
    {Q : TopPair.{u}} (Φ : skeletonPair C n ⟶ Q) (g : TopCat.diskBoundary.{u} (n + 1) ⟶ Q.fst)
    (hg : TopPair.Hom.snd (charPair C (n + 1) j) ≫ TopPair.Hom.fst Φ = g) :
    cellClass C M (n + 1) j ≫ cellularDifferential C M n ≫ TopPair.singularHomologyMap Φ M n =
      (singularHomologyDiskBoundaryPairIso M (n + 1)).inv ≫
        (diskBoundaryPair.{u} (n + 1)).singularHomologyδ M (n + 1) n ≫
          SSet.homologyMap (TopCat.toSSet.map g) M n ≫ Q.singularHomologyπ M n := by
  have e : SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd (charPair C (n + 1) j))) M n ≫
      SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst Φ)) M n =
        SSet.homologyMap (TopCat.toSSet.map g) M n :=
    (SSet.homologyMap_comp (f := TopCat.toSSet.map (TopPair.Hom.snd (charPair C (n + 1) j)))
      (g := TopCat.toSSet.map (TopPair.Hom.fst Φ)) (R := M) (n := n)).symm.trans
      (congrArg (fun f => SSet.homologyMap f M n)
        ((TopCat.toSSet.map_comp _ _).symm.trans (congrArg TopCat.toSSet.map hg)))
  refine (cellClass_comp_differential C M n j Φ).trans ?_
  congr 2
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Q.singularHomologyπ M n) e)

end Generic

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

attribute [local instance] jCW sphereCW

section Collapse

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

theorem mem_S₁_of_mem_skeleton {x : SphereDegree.jTarget.{u} s n k}
    (hx : x ∈ (RelCWComplex.skeletonLT (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
      ((n + k + 1 : ℕ) : ℕ∞) : Set (SphereDegree.jTarget.{u} s n k))) : x ∈ S₁.{u} s n k := by
  rwa [jCW_skeletonLT₂] at hx

/-- The collapse on the skeleta: `Xⁿ⁺ᵏ = S₁ → S^{n+k}`. -/
def collapseSkel : C((RelCWComplex.skeletonLT (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
      ((n + k + 1 : ℕ) : ℕ∞) : Set (SphereDegree.jTarget.{u} s n k)),
    (RelCWComplex.skeletonLT (univ : Set (TopCat.of (CubeSphere (n + k))))
      ((n + k + 1 : ℕ) : ℕ∞) : Set (CubeSphere (n + k)))) where
  toFun x := ⟨collapse.{u} s n k ⟨x.1, mem_S₁_of_mem_skeleton.{u} s n k x.2⟩,
    mem_sphereCW_skeletonLT_succ (n + k) _⟩
  continuous_toFun := ((collapse.{u} s n k).continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

theorem coe_collapseSkel_apply (x) :
    (collapseSkel.{u} s n k x : CubeSphere (n + k)) =
      collapse.{u} s n k ⟨x.1, mem_S₁_of_mem_skeleton.{u} s n k x.2⟩ := rfl

/-- **The collapse as a map of skeletal pairs** `(Xⁿ⁺ᵏ, Xⁿ⁺ᵏ⁻¹) ⟶ (S^{n+k}, *)`. -/
def collapsePair : skeletonPair (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (n + k) ⟶
    skeletonPair (univ : Set (TopCat.of (CubeSphere (n + k)))) (n + k) :=
  TopPair.ofInclusionMap _ _ (collapseSkel.{u} s n k) fun x hx => by
    rw [coe_collapseSkel_apply, collapse_of_mem_range]
    · exact base_mem_sphereCW_skeletonLT_self (n + k)
    · rwa [jCW_skeletonLT₁] at hx

end Collapse

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

attribute [local instance] jCW sphereCW

section Cells

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

@[no_expose] instance uniqueJCWCell₁ :
    Unique (RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (n + k)) :=
  (jRelCWCells₁.{u} s n k).unique

@[no_expose] instance uniqueJCWCell₂ :
    Unique (RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
      (n + k + 1)) :=
  (jRelCWCells₂.{u} s n k).unique

theorem norm_diskHomeo_symm_incl (m : ℕ) (z : TopCat.diskBoundary.{0} m) :
    ‖((CWCat.diskHomeo.{0} m).symm (TopCat.diskBoundaryInclusion m z) : Fin m → ℝ)‖ = 1 := by
  set w := (CWCat.sphereHomeo.{0} m).symm z
  have hz : TopCat.diskBoundaryInclusion m z = CWCat.diskHomeo.{0} m
      ⟨w.1, sphere_subset_closedBall w.2⟩ := by
    rw [CWCat.diskHomeo_incl, Homeomorph.apply_symm_apply]
  rw [hz, Homeomorph.symm_apply_apply]
  exact mem_sphere_zero_iff_norm.1 w.2

/-- The collapse sends the class of the `(n+k)`-cell to the class of the top cell of `S^{n+k}`. -/
theorem charPair₁_comp_collapsePair
    (j : RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (n + k))
    (j' : RelCWComplex.cell (univ : Set (TopCat.of (CubeSphere (n + k)))) (n + k)) :
    charPair _ (n + k) j ≫ collapsePair.{u} s n k = charPair _ (n + k) j' := by
  apply TopPair.hom_ext_of_fst
  ext z
  apply Subtype.ext
  change collapse.{u} s n k ⟨RelCWComplex.map (n + k) j (diskHomeomorphClosedBall (n + k) z), _⟩ =
    RelCWComplex.map (n + k) j' (diskHomeomorphClosedBall (n + k) z)
  have h₁ : (⟨RelCWComplex.map (n + k) j (diskHomeomorphClosedBall (n + k) z :
      Fin (n + k) → ℝ), mem_S₁_of_mem_skeleton.{u} s n k (by
        exact (TopPair.Hom.fst (charPair _ (n + k) j) z).2)⟩ : S₁.{u} s n k) =
      χ₁'.{u} s n k ((CWCat.diskHomeo.{0} (n + k)).symm z) := by
    apply Subtype.ext
    change RelCWComplex.map (n + k) j _ = _
    rw [jCW_map₁]
    erw [Homeomorph.symm_apply_apply]
    rfl
  rw [h₁, collapse_χ₁, sphereCW_map]
  erw [Homeomorph.symm_apply_apply (diskHomeomorphClosedBall (n + k))]

theorem cellClass₁_comp_collapsePair {A : Type*} [Category.{0} A] [HasCoproducts.{0} A] [Abelian A]
    (M : A)
    (j : RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (n + k))
    (j' : RelCWComplex.cell (univ : Set (TopCat.of (CubeSphere (n + k)))) (n + k)) :
    cellClass _ M (n + k) j ≫ TopPair.singularHomologyMap (collapsePair.{u} s n k) M (n + k) =
      cellClass _ M (n + k) j' := by
  rw [cellClass, Category.assoc, ← TopPair.singularHomologyMap_comp,
    charPair₁_comp_collapsePair.{u} s n k j j', cellClass]

end Cells

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

attribute [local instance] jCW sphereCW

section Degree

variable (m : ℕ) [NeZero m]

/-- The degree map on the top skeleton `univ` of `sphereCW m`. -/
def degSkel (s : ℤ) : C((RelCWComplex.skeletonLT (univ : Set (TopCat.of (CubeSphere m)))
      ((m + 1 : ℕ) : ℕ∞) : Set (CubeSphere m)),
    (RelCWComplex.skeletonLT (univ : Set (TopCat.of (CubeSphere m)))
      ((m + 1 : ℕ) : ℕ∞) : Set (CubeSphere m))) where
  toFun x := ⟨SphereDegree.degreeMap s m x.1, mem_sphereCW_skeletonLT_succ m _⟩
  continuous_toFun := ((SphereDegree.degreeMap s m).continuous.comp
    continuous_subtype_val).subtype_mk _

/-- `H_m(d_{s,m}) = s` on the top skeleton. -/
theorem homologyMap_degSkel (hm : 2 ≤ m) (R : Type) [CommRing R] (s : ℤ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (degSkel m s))) (ModuleCat.of R R) m =
      s • 𝟙 _ := by
  let ι : TopCat.of (RelCWComplex.skeletonLT (univ : Set (TopCat.of (CubeSphere m)))
      ((m + 1 : ℕ) : ℕ∞) : Set (CubeSphere m)) ⟶ TopCat.of (CubeSphere m) :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let ρ : TopCat.of (CubeSphere m) ⟶ TopCat.of (RelCWComplex.skeletonLT
      (univ : Set (TopCat.of (CubeSphere m))) ((m + 1 : ℕ) : ℕ∞) : Set (CubeSphere m)) :=
    TopCat.ofHom ⟨fun x => ⟨x, mem_sphereCW_skeletonLT_succ m x⟩,
      continuous_id.subtype_mk _⟩
  have h : TopCat.ofHom (degSkel m s) = ι ≫ TopCat.ofHom (SphereDegree.degreeMap s m) ≫ ρ := rfl
  have hιρ : ι ≫ ρ = 𝟙 _ := rfl
  rw [h, Functor.map_comp, Functor.map_comp, SSet.homologyMap_comp, SSet.homologyMap_comp,
    homologyMap_degreeMap' m hm, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    ← SSet.homologyMap_comp, ← Functor.map_comp, hιρ, CategoryTheory.Functor.map_id,
    SSet.homologyMap_id]

end Degree

section Second

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

/-- The collapse of the attaching map of the `(n+k+1)`-cell. -/
def attachCollapse : TopCat.diskBoundary.{0} (n + k + 1) ⟶
    TopCat.of (RelCWComplex.skeletonLT (univ : Set (TopCat.of (CubeSphere (n + k))))
      ((n + k + 1 : ℕ) : ℕ∞) : Set (CubeSphere (n + k))) :=
  TopPair.Hom.snd (charPair (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
    (n + k + 1) default) ≫ TopPair.Hom.fst (collapsePair.{u} s n k)

/-- **The collapse of the attaching map of the second cell is the degree map** applied to the
collapse of the attaching map for `j_{1,n+k,0}`. -/
theorem attachCollapse_eq : attachCollapse.{u} s n k =
    attachCollapse.{u} 1 (n + k) 0 ≫ TopCat.ofHom (degSkel (n + k) s) := by
  ext z
  change collapse.{u} s n k ⟨RelCWComplex.map (n + k + 1)
      (default : RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
        (n + k + 1)) (diskHomeomorphClosedBall
      (n + k + 1) (TopCat.diskBoundaryInclusion (n + k + 1) z)), _⟩ =
    SphereDegree.degreeMap s (n + k) (collapse.{u} 1 (n + k) 0 ⟨RelCWComplex.map (n + k + 0 + 1)
      (default : RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 (n + k) 0)))
        (n + k + 0 + 1)) (diskHomeomorphClosedBall (n + k + 1)
          (TopCat.diskBoundaryInclusion (n + k + 1) z)), _⟩)
  set b := (CWCat.diskHomeo.{0} (n + k + 1)).symm (TopCat.diskBoundaryInclusion (n + k + 1) z)
  have hb : ‖(b : Fin (n + k + 1) → ℝ)‖ = 1 := norm_diskHomeo_symm_incl (n + k + 1) z
  have e₁ : RelCWComplex.map (n + k + 1)
      (default : RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
        (n + k + 1)) (diskHomeomorphClosedBall (n + k + 1)
      (TopCat.diskBoundaryInclusion (n + k + 1) z) : Fin (n + k + 1) → ℝ) = χ₂.{u} s n k b := by
    rw [jCW_map₂, Homeomorph.symm_apply_apply]
  have e₂ : RelCWComplex.map (n + k + 0 + 1)
      (default : RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 (n + k) 0)))
        (n + k + 0 + 1)) (diskHomeomorphClosedBall (n + k + 1)
      (TopCat.diskBoundaryInclusion (n + k + 1) z) : Fin (n + k + 1) → ℝ) =
        χ₂.{u} 1 (n + k) 0 b :=
    (jCW_map₂.{u} 1 (n + k) 0 default (diskHomeomorphClosedBall (n + k + 1)
      (TopCat.diskBoundaryInclusion (n + k + 1) z))).trans
      (congrArg (fun y => χ₂.{u} 1 (n + k) 0 ((CWCat.diskHomeo.{0} (n + k + 1)).symm y))
        (Homeomorph.symm_apply_apply _ _))
  have hS : χ₂.{u} s n k b ∈ S₁.{u} s n k := χ₂_mem_S₁_of_bd.{u} s n k b hb
  have hS' : χ₂.{u} 1 (n + k) 0 b ∈ S₁.{u} 1 (n + k) 0 := χ₂_mem_S₁_of_bd.{u} 1 (n + k) 0 b hb
  have h₁ : (⟨RelCWComplex.map (n + k + 1)
      (default : RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
        (n + k + 1)) (diskHomeomorphClosedBall (n + k + 1)
      (TopCat.diskBoundaryInclusion (n + k + 1) z)), mem_S₁_of_mem_skeleton.{u} s n k (by
        exact (TopPair.Hom.snd (charPair _ (n + k + 1) default) z).2)⟩ : S₁.{u} s n k) =
      ⟨χ₂.{u} s n k b, hS⟩ := Subtype.ext e₁
  have h₂ : (⟨RelCWComplex.map (n + k + 0 + 1)
      (default : RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 (n + k) 0)))
        (n + k + 0 + 1)) (diskHomeomorphClosedBall (n + k + 1)
      (TopCat.diskBoundaryInclusion (n + k + 1) z)), mem_S₁_of_mem_skeleton.{u} 1 (n + k) 0 (by
        exact (TopPair.Hom.snd (charPair _ (n + k + 0 + 1) default) z).2)⟩ :
        S₁.{u} 1 (n + k) 0) = ⟨χ₂.{u} 1 (n + k) 0 b, hS'⟩ := Subtype.ext e₂
  rw [h₁, h₂]
  exact collapse_χ₂.{u} s n k b hb hS hS'

end Second

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

attribute [local instance] jCW sphereCW

section Gamma

theorem comp_comp_smul_comp {C : Type*} [Category C] [Preadditive C] {A₁ A₂ A₃ A₄ A₅ : C}
    (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃) (z : ℤ) (c : A₃ ⟶ A₄) (d : A₄ ⟶ A₅) :
    a ≫ b ≫ (z • c) ≫ d = z • (a ≫ b ≫ c ≫ d) := by
  simp

variable (R : Type) [CommRing R]

/-- The class `Γ_m`: the cellular differential of `j_{1,m,0}` on the class of its
`(m + 1)`-cell, followed by the collapse to `S^m`. -/
def gammaClass (m : ℕ) [NeZero m] :
    ModuleCat.of R R ⟶ cellularChainGroup (univ : Set (TopCat.of (CubeSphere m)))
      (ModuleCat.of R R) m :=
  cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) (ModuleCat.of R R)
      (m + 0 + 1) default ≫
    cellularDifferential (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0)))
      (ModuleCat.of R R) (m + 0) ≫
    TopPair.singularHomologyMap (collapsePair.{u} 1 m 0) (ModuleCat.of R R) (m + 0)

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

theorem gammaClass_eq (m : ℕ) [NeZero m] :
    gammaClass.{u} R m = (singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) (m + 1)).inv ≫
      (diskBoundaryPair.{0} (m + 1)).singularHomologyδ (ModuleCat.of R R) (m + 1) m ≫
        SSet.homologyMap (TopCat.toSSet.map (attachCollapse.{u} 1 m 0)) (ModuleCat.of R R) m ≫
          (skeletonPair (univ : Set (TopCat.of (CubeSphere m))) m).singularHomologyπ
            (ModuleCat.of R R) m :=
  cellClass_comp_differential_eq (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0)))
    (ModuleCat.of R R) (m + 0) default (collapsePair.{u} 1 m 0) (attachCollapse.{u} 1 m 0) rfl

/-- **After the collapse, the cellular differential of `j_{s,n,k}` is `s` times `Γ_{n+k}`.** -/
theorem cellClass₂_comp_differential_comp_collapsePair (hnk : 2 ≤ n + k) :
    cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (ModuleCat.of R R)
        (n + k + 1) default ≫
      cellularDifferential (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
        (ModuleCat.of R R) (n + k) ≫
      TopPair.singularHomologyMap (collapsePair.{u} s n k) (ModuleCat.of R R) (n + k) =
    s • gammaClass.{u} R (n + k) := by
  have e : SSet.homologyMap (TopCat.toSSet.map (attachCollapse.{u} s n k)) (ModuleCat.of R R)
      (n + k) = s • SSet.homologyMap (TopCat.toSSet.map (attachCollapse.{u} 1 (n + k) 0))
        (ModuleCat.of R R) (n + k) := by
    rw [attachCollapse_eq, Functor.map_comp, SSet.homologyMap_comp, homologyMap_degSkel _ hnk,
      Linear.comp_smul, Category.comp_id]
  rw [cellClass_comp_differential_eq _ _ _ _ _ (attachCollapse.{u} s n k) rfl, gammaClass_eq]
  refine (congrArg (fun t => (singularHomologyDiskBoundaryPairIso (ModuleCat.of R R)
      (n + k + 1)).inv ≫ (diskBoundaryPair.{0} (n + k + 1)).singularHomologyδ
        (ModuleCat.of R R) (n + k + 1) (n + k) ≫ t ≫
          (skeletonPair (univ : Set (TopCat.of (CubeSphere (n + k)))) (n + k)).singularHomologyπ
            (ModuleCat.of R R) (n + k)) e).trans ?_
  exact comp_comp_smul_comp _ _ _ _ _

end Gamma

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
