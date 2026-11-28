module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpace.WedgeHomotopyGroup
public import StableAdams.Topology.CWComplex.CellularApproximation.SphereMap
import all Mathlib.Basic.Real.Basic
import all Mathlib.Tactic.Inclusion.Core.Elab
import all TauCeti.AlgebraicTopology.SimplicialComplex.Maps
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import Mathlib.Topology.Connected.Separation
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The presentation complex `M(A, n)`

For each `r ∈ ker ε`, choose a based sphere representative of the corresponding element of `πₙW`
and attach an `(n+1)`-disk along it. The lower skeleta remain the point, so the result `M` remains
`(n-1)`-connected, and `HₙM = F(A)/ker ε ≅ A`. Hurewicz for `M` and naturality for the
inclusion `W → M` give the generator-compatible isomorphism on `πₙ`.

Throughout `n = m + 2` (so `n ≥ 2` is built in).

* `PresentationComplex A m`: the actual quotient `M = W ∪_r ⊔_{r ∈ ker ε} D^{n+1}` where
  `W = ⋁_{a ∈ A} Sⁿ` and the relation disk `r` is attached along `relMap r : S^n → W`, a based
  sphere representative of `freeToWedge r ∈ πₙW` (`mk_relLoop`);
* `presCW`: its CW structure (one `0`-cell, one `n`-cell for every `a ∈ A`, one `(n+1)`-cell for
  every `r ∈ ker ε`: `presCell_def`, `presCellZeroEquiv`, `isEmpty_presCell`);
* `subsingleton_homotopyGroup_pres`: `π_j(M, *)` is trivial for `j < n` (and `M` is path
  connected);
* `ker_inclHom`: the kernel of `πₙW → πₙM` is the image of `ker ε`, by the long exact sequence of
  `(M, W)`, the coproduct decomposition of `H_{n+1}(M, W)` along the relation cells, naturality of
  the connecting morphism, and the Hurewicz isomorphism of `W`; and `πₙW → πₙM` is onto
  (Hatcher 4.12 for the `n`-skeleton `W`);
* `presEquiv : πₙ(M, *) ≃+ A` with `presEquiv (presGen a) = a` for the generator sphere classes
  `presGen a` (the images under `W → M` of the generator spheres of `W`).

No vanishing of `H_{n+1}(M)` is asserted.
-/

open CategoryTheory Limits Topology Set Metric TauCeti RelCWComplex
open StableAdams.ArithmeticFractureSquare.AttachRelHom StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.CWHEP
open scoped Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.AbelianPresentation

variable (A : Type u) [AddCommGroup A] (m : ℕ)

/-- The evaluation `ε : F(A) → A`, `[a] ↦ a`. -/
def evalHom : FreeAddCommGroup A →+ A := FreeAddCommGroup.lift id

@[simp] theorem evalHom_of (a : A) : evalHom A (FreeAddCommGroup.of a) = a :=
  FreeAddCommGroup.lift_apply_of _ a

theorem evalHom_surjective : Function.Surjective (evalHom A) :=
  fun a => ⟨FreeAddCommGroup.of a, evalHom_of A a⟩

/-- The relations: the kernel of `ε : F(A) → A`. -/
abbrev Rel : Type u := (evalHom A).ker

/-- The based sphere `S^{m+2}` (sup-norm unit sphere of `ℝ^{m+3}`) identified with the one-sphere
wedge. -/
def sphereToWedgeOne : sphere (0 : Fin (m + 3) → ℝ) 1 ≃ₜ Wedge Pt.{u} (m + 2) :=
  (supSphereHomeo (m + 3)).trans (wedgeOneHomeo.{u} m).symm

/-- The base point of the relation spheres. -/
abbrev spherePt : sphere (0 : Fin (m + 3) → ℝ) 1 := (sphereToWedgeOne.{u} m).symm (wedgePt _ _)

/-- A based generalized loop representing `freeToWedge r`. -/
def relLoop (r : Rel A) : Ω^ (Fin (m + 2)) (Wedge A (m + 2)) (wedgePt A (m + 2)) :=
  (Additive.toMul (freeToWedge m A r)).out

theorem mk_relLoop (r : Rel A) :
    (⟦relLoop A m r⟧ : HomotopyGroup (Fin (m + 2)) (Wedge A (m + 2)) (wedgePt A (m + 2))) =
      Additive.toMul (freeToWedge m A r) :=
  Quotient.out_eq _

/-- **The attaching map of the relation cell `r`**: a based sphere `S^{m+2} → W` representing
`freeToWedge r ∈ π_{m+2} W`. -/
def relMap (r : Rel A) : C(sphere (0 : Fin (m + 3) → ℝ) 1, Wedge A (m + 2)) :=
  (bar (relLoop A m r)).comp (sphereToWedgeOne.{u} m : C(_, _))

theorem range_relMap_subset (r : Rel A) :
    range (relMap A m r) ⊆
      (skeletonLT (univ : Set (Wedge A (m + 2))) ((m + 3 : ℕ) : ℕ∞) : Set (Wedge A (m + 2))) := by
  rintro _ ⟨z, rfl⟩
  have h := mem_skeletonLT_wedge_succ (A := A) (d := m + 2) (relMap A m r z)
  rwa [show ((m + 2 : ℕ) : ℕ∞) + 1 = ((m + 3 : ℕ) : ℕ∞) by push_cast; ring] at h

/-- **The presentation complex `M(A, m + 2)`**: the wedge `⋁_{a ∈ A} S^{m+2}` with one
`(m + 3)`-disk attached along `relMap r` for every `r ∈ ker ε`. -/
abbrev PresentationComplex : Type u := DiskAttach (fun _ : Rel A => m + 3) (relMap A m)

/-- **The CW structure of `M(A, n)`**. -/
instance presCW : CWComplex (univ : Set (PresentationComplex A m)) :=
  diskAttachCW (relMap A m) (range_relMap_subset A m)

/-- The inclusion `W → M`. -/
abbrev presIncl : C(Wedge A (m + 2), PresentationComplex A m) := diskBase (relMap A m)

/-- The base point of `M(A, n)`, its unique `0`-cell. -/
def presPt : PresentationComplex A m := presIncl A m (wedgePt A (m + 2))

/-! ### The cells -/

theorem presCell_def (k : ℕ) :
    cell (univ : Set (PresentationComplex A m)) k =
      ((cell (univ : Set Pt.{u}) k ⊕ {_a : A // m + 2 = k}) ⊕ {_r : Rel A // m + 3 = k}) := rfl

/-- `M(A, n)` has exactly one `0`-cell. -/
def presCellZeroEquiv : cell (univ : Set (PresentationComplex A m)) 0 ≃ Unit :=
  have : IsEmpty {_r : Rel A // m + 3 = 0} := ⟨fun r => by omega⟩
  have : IsEmpty {_a : A // m + 2 = 0} := ⟨fun a => by omega⟩
  ((Equiv.sumEmpty _ _).trans (Equiv.sumEmpty _ _)).trans
    ⟨fun _ => (), fun _ => ⟨PUnit.unit, trivial⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩

/-- `M(A, n)` has cells only in dimensions `0`, `n` and `n + 1`. -/
theorem isEmpty_presCell (k : ℕ) (h0 : k ≠ 0) (hn : k ≠ m + 2) (hn1 : k ≠ m + 3) :
    IsEmpty (cell (univ : Set (PresentationComplex A m)) k) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : IsEmpty (cell (univ : Set Pt.{u}) (k + 1)) := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty {_a : A // m + 2 = k + 1} := ⟨fun a => hn a.2.symm⟩
  have : IsEmpty {_r : Rel A // m + 3 = k + 1} := ⟨fun r => hn1 r.2.symm⟩
  rw [presCell_def]
  infer_instance

/-- The `0`-cell is the base point. -/
theorem presCW_map_zero (j : cell (univ : Set (PresentationComplex A m)) 0) (y : Fin 0 → ℝ) :
    map 0 j y = presPt A m := by
  rcases j with (j | ⟨a, ha⟩) | ⟨r, hr⟩
  · rfl
  · simp at ha
  · simp at hr

/-! ### Skeleta and connectivity -/

theorem mem_skeletonLT_pres {k : ℕ∞} (hk1 : 1 ≤ k) (hkd : k ≤ ((m + 2 : ℕ) : ℕ∞))
    (p : PresentationComplex A m) :
    p ∈ (skeletonLT (univ : Set (PresentationComplex A m)) k : Set (PresentationComplex A m)) ↔
      p = presPt A m := by
  rw [mem_skeletonLT_diskAttachCW (relMap A m) (range_relMap_subset A m) k p]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨i, hi, -⟩)
    · rw [mem_skeletonLT_wedge hk1 hkd] at hy
      rw [hy]
      rfl
    · exfalso
      have h := lt_of_lt_of_le hi hkd
      norm_cast at h
      omega
  · rintro rfl
    exact Or.inl ⟨wedgePt A (m + 2), (mem_skeletonLT_wedge hk1 hkd _).2 rfl, rfl⟩

/-- **`M(A, n)` is `(n - 1)`-connected**: `π_j(M, *)` is trivial for `j < n`. -/
theorem subsingleton_homotopyGroup_pres (j : ℕ) (hj : j < m + 2) :
    Subsingleton (HomotopyGroup (Fin j) (PresentationComplex A m) (presPt A m)) :=
  subsingleton_homotopyGroup_of_skeletonLT (k := m + 1)
    (fun p => mem_skeletonLT_pres A m (by simp) (by norm_cast) p) j (by omega)

/-- `M(A, n)` is path connected. -/
theorem pathConnectedSpace_pres : PathConnectedSpace (PresentationComplex A m) :=
  (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (presPt A m)).2
    (subsingleton_homotopyGroup_pres A m 0 (by omega))

/-- The `n`-skeleton of `M(A, n)` is the wedge. -/
theorem skeletonLT_pres_succ :
    (skeletonLT (univ : Set (PresentationComplex A m)) (((m + 2 : ℕ) : ℕ∞) + 1) :
      Set (PresentationComplex A m)) = range (presIncl A m) := by
  ext p
  rw [mem_skeletonLT_diskAttachCW (relMap A m) (range_relMap_subset A m) _ p]
  constructor
  · rintro (⟨y, -, rfl⟩ | ⟨i, hi, -⟩)
    · exact ⟨y, rfl⟩
    · exfalso
      norm_cast at hi
      omega
  · rintro ⟨y, rfl⟩
    exact Or.inl ⟨y, mem_skeletonLT_wedge_succ y, rfl⟩

/-- **`π_n W → π_n M` is onto** (Hatcher 4.12 for the `n`-skeleton `W` of `M`). -/
theorem presIncl_surjective :
    Function.Surjective (HomotopyGroup.map (N := Fin (m + 2)) (presIncl A m)
      (rfl : presIncl A m (wedgePt A (m + 2)) = presPt A m)) := by
  have hA := skeletonLT_pres_succ A m
  have hs := TauCeti.surjective_homotopyGroupMap_skeletonLT (C := (univ : Set (PresentationComplex A m)))
    (N := Fin (m + 2)) (n := m + 2) (by simp) hA (subset_univ _)
    ⟨presPt A m, wedgePt A (m + 2), rfl⟩
  let eW : Wedge A (m + 2) ≃ₜ range (presIncl A m) :=
    (diskAttach_props.{u, u, 0} (fun _ : Rel A => m + 3) (relMap A m)).1.isEmbedding.toHomeomorph
  let eM : (univ : Set (PresentationComplex A m)) ≃ₜ PresentationComplex A m :=
    Homeomorph.Set.univ _
  have hW := HomotopyGroup.map_bijective_of_homotopyEquiv (N := Fin (m + 2)) eW.toHomotopyEquiv
    (wedgePt A (m + 2))
  have hM := HomotopyGroup.map_bijective_of_homotopyEquiv (N := Fin (m + 2)) eM.toHomotopyEquiv
    ⟨presPt A m, mem_univ _⟩
  intro x
  obtain ⟨y, rfl⟩ := hM.2 x
  obtain ⟨z, rfl⟩ := hs y
  obtain ⟨w, rfl⟩ := hW.2 z
  refine ⟨w, ?_⟩
  induction w using Quotient.inductionOn
  exact rfl

/-! ### The generator spheres -/

/-- **The class of the generator sphere labelled `a`** in `π_n(M, *)`. -/
def presGen (a : A) : HomotopyGroup (Fin (m + 2)) (PresentationComplex A m) (presPt A m) :=
  HomotopyGroup.map (presIncl A m) rfl (gen A (m + 2) a)

/-! ### The kernel of `πₙ W → πₙ M` -/

theorem hmap_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (k : ℕ) : hmap (g.comp f) k = hmap f k ≫ hmap g k := by
  rw [hmap, hmap, hmap, ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp]
  rfl

/-- The map `πₙ W → πₙ M`, additively. -/
def inclHom : Additive (HomotopyGroup (Fin (m + 2)) (Wedge A (m + 2)) (wedgePt A (m + 2))) →+
    Additive (HomotopyGroup (Fin (m + 2)) (PresentationComplex A m) (presPt A m)) :=
  MonoidHom.toAdditive (HomotopyGroup.mapHom (presIncl A m) rfl)

theorem inclHom_apply (x : Additive (HomotopyGroup (Fin (m + 2)) (Wedge A (m + 2))
    (wedgePt A (m + 2)))) :
    inclHom A m x = Additive.ofMul (HomotopyGroup.map (presIncl A m) rfl x.toMul) := rfl

/-- The relation sphere becomes null-homotopic in `M`: it bounds the relation disk. -/
theorem nullhomotopic_presIncl_relMap (r : Rel A) :
    ((presIncl A m).comp (relMap A m r)).Nullhomotopic := by
  have hc : ContractibleSpace (closedBall (0 : Fin (m + 3) → ℝ) 1) :=
    (convex_closedBall 0 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  let ι : C(sphere (0 : Fin (m + 3) → ℝ) 1, closedBall (0 : Fin (m + 3) → ℝ) 1) :=
    ⟨fun z => ⟨z.1, sphere_subset_closedBall z.2⟩, by fun_prop⟩
  have h : (presIncl A m).comp (relMap A m r) = (diskCell (relMap A m) r).comp ι := by
    ext z
    exact (diskCell_of_norm_eq_one (n := fun _ : Rel A => m + 3) (relMap A m) r (ι z)
      (mem_sphere_zero_iff_norm.1 z.2)).symm
  rw [h]
  exact ((id_nullhomotopic _).comp_left ι).comp_right _

theorem inclHom_freeToWedge_rel (r : Rel A) : inclHom A m (freeToWedge m A r) = 0 := by
  rw [inclHom_apply, ← mk_relLoop, ← map_bar_gen, HomotopyGroup.map_comp_apply]
  have hnull : ((presIncl A m).comp (bar (relLoop A m r))).Nullhomotopic := by
    have h : (presIncl A m).comp (bar (relLoop A m r)) =
        ((presIncl A m).comp (relMap A m r)).comp ((sphereToWedgeOne.{u} m).symm : C(_, _)) := by
      ext p
      change _ = presIncl A m (bar (relLoop A m r)
        ((sphereToWedgeOne.{u} m) ((sphereToWedgeOne.{u} m).symm p)))
      rw [Homeomorph.apply_symm_apply]
      rfl
    rw [h]
    exact (nullhomotopic_presIncl_relMap A m r).comp_left _
  rw [HomotopyGroup.map_eq_one_of_nullhomotopic hnull]
  rfl

/-- The pair `(M, W)`. -/
abbrev presPair : TopPair.{u} := daPair (fun _ : Rel A => m + 3) (relMap A m)

/-- **The kernel of `πₙ W → πₙ M` is the image of `ker ε`.** -/
theorem ker_inclHom : (inclHom A m).ker = (evalHom A).ker.map (freeToWedge m A) := by
  apply le_antisymm
  · intro x hx
    rw [AddMonoidHom.mem_ker] at hx
    -- the Hurewicz image of `x` dies in `H_n(M)`
    have h0 : SSet.homologyMap (TopCat.toSSet.map (presPair A m).map) KR.{u} (m + 2) (hW A m x) = 0 := by
      change hmap (presIncl A m) (m + 2) (hurewiczHomU _ (m + 1) x) = 0
      rw [hurewiczHomU_naturality (presIncl A m) rfl x]
      change hurewiczHomU (presPt A m) (m + 1) (inclHom A m x) = 0
      rw [hx, map_zero]
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((presPair A m).singularHomology_exact_subspace KR.{u} (m + 3) (m + 2)) _ h0
    -- the subgroup of `H_n(W)` generated by the relations
    let T : AddSubgroup (HH (Wedge A (m + 2)) (m + 2)) :=
      ((evalHom A).ker.map (freeToWedge m A)).map (hW A m)
    let δ := (presPair A m).singularHomologyδ KR.{u} (m + 3) (m + 2)
    let δW : ((presPair A m).singularHomology KR.{u} (m + 3) : ModuleCat.{u} KZ.{u}) →+
        HH (Wedge A (m + 2)) (m + 2) := δ.hom.toAddMonoidHom
    let S := T.comap δW
    -- every attaching map sends `H_n(S^n)` into `T`
    have key : ∀ (r : Rel A) (v : HH (Wedge Pt.{u} (m + 2)) (m + 2)),
        hmap (bar (relLoop A m r)) (m + 2) v ∈ T := by
      intro r v
      obtain ⟨t, rfl⟩ := (hW_bijective Pt.{u} m).2 v
      change hmap (bar (relLoop A m r)) (m + 2) (hurewiczHomU _ (m + 1) t) ∈ T
      rw [hurewiczHomU_naturality (bar (relLoop A m r)) (bar_pt _) t]
      obtain ⟨θ, hθ⟩ := exists_addEquiv_int_gen.{u} m
      have htg : t = θ t • Additive.ofMul (gen Pt.{u} (m + 2) PUnit.unit) := by
        apply θ.injective
        rw [map_zsmul, hθ, smul_eq_mul, mul_one]
      let barHom := MonoidHom.toAdditive
        (HomotopyGroup.mapHom (N := Fin (m + 2)) (bar (relLoop A m r)) (bar_pt _))
      change hurewiczHomU _ (m + 1) (barHom t) ∈ T
      have hb : barHom (Additive.ofMul (gen Pt.{u} (m + 2) PUnit.unit)) = freeToWedge m A r := by
        change Additive.ofMul (HomotopyGroup.map (bar (relLoop A m r)) (bar_pt _)
          (gen Pt.{u} (m + 2) PUnit.unit)) = _
        rw [map_bar_gen, mk_relLoop]
        rfl
      rw [htg, map_zsmul, hb, map_zsmul]
      exact T.zsmul_mem ⟨_, ⟨r, r.2, rfl⟩, rfl⟩ _
    have hS : ∀ r : KZ.{u}, ∀ z ∈ S, r • z ∈ S := by
      intro r z hz
      have h1 : δW (r • z) = kzEquiv r • δW z := by
        rw [kz_smul_eq_zsmul, map_zsmul]
      change δW (r • z) ∈ T
      rw [h1]
      exact T.zsmul_mem hz _
    have hcells : ∀ (r : Rel A) z, (TopPair.singularHomologyMap (dcell _ (relMap A m) r) KR.{u}
        (m + 3)).hom z ∈ S := by
      intro r z
      let ρ : C(TopCat.diskBoundary.{u} (m + 3), Wedge Pt.{u} (m + 2)) :=
        ⟨fun p => sphereToWedgeOne.{u} m ((sphereHomeo.{u} (m + 3)).symm p),
          (sphereToWedgeOne.{u} m).continuous.comp (sphereHomeo.{u} (m + 3)).symm.continuous⟩
      have hnat := congrArg (fun g => g.hom z)
        (TopPair.singularHomologyδ_naturality (R := KR.{u}) (f := dcell _ (relMap A m) r)
          (m + 3) (m + 2))
      have h2 := congrArg
        (fun g => g.hom (((DPair.{u} (m + 3)).singularHomologyδ KR.{u} (m + 3) (m + 2)).hom z))
        (hmap_comp ρ (bar (relLoop A m r)) (m + 2))
      have e : δW ((TopPair.singularHomologyMap (dcell _ (relMap A m) r) KR.{u} (m + 3)).hom z) =
          hmap (bar (relLoop A m r)) (m + 2) (hmap ρ (m + 2)
            (((DPair.{u} (m + 3)).singularHomologyδ KR.{u} (m + 3) (m + 2)).hom z)) :=
        hnat.symm.trans h2
      change δW _ ∈ T
      rw [e]
      exact key r _
    have htop := addSubgroup_eq_top_of_isColimit
      (isColimit_dcell (fun _ : Rel A => m + 3) (relMap A m) KR.{u} (m + 3)) S hS hcells
    have hyS : y ∈ S := htop ▸ AddSubgroup.mem_top y
    have hy' : δW y = hW A m x := hy
    change δW y ∈ T at hyS
    rw [hy'] at hyS
    obtain ⟨x', hx', hxx⟩ := hyS
    rwa [← (hW_bijective A m).1 hxx]
  · rintro _ ⟨f, hf, rfl⟩
    exact inclHom_freeToWedge_rel A m ⟨f, hf⟩

/-! ### The isomorphism `πₙ M ≅ A` -/

/-- The composite `F(A) → πₙ W → πₙ M`. -/
def freeToPres : FreeAddCommGroup A →+
    Additive (HomotopyGroup (Fin (m + 2)) (PresentationComplex A m) (presPt A m)) :=
  (inclHom A m).comp (freeToWedge m A)

theorem freeToPres_of (a : A) :
    freeToPres A m (FreeAddCommGroup.of a) = Additive.ofMul (presGen A m a) := by
  rw [freeToPres, AddMonoidHom.comp_apply, freeToWedge_of]
  rfl

theorem freeToPres_surjective : Function.Surjective (freeToPres A m) := by
  intro x
  obtain ⟨y, hy⟩ := presIncl_surjective A m x.toMul
  obtain ⟨f, hf⟩ := (freeToWedge_bijective m A).2 (Additive.ofMul y)
  exact ⟨f, by rw [freeToPres, AddMonoidHom.comp_apply, hf]; exact congrArg Additive.ofMul hy⟩

theorem ker_freeToPres : (freeToPres A m).ker = (evalHom A).ker := by
  ext f
  rw [freeToPres, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ← AddMonoidHom.mem_ker,
    ker_inclHom]
  constructor
  · rintro ⟨g, hg, hgf⟩
    rwa [← (freeToWedge_bijective m A).1 hgf]
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- **The specified additive isomorphism `πₙ(M(A, n), *) ≃+ A`**. -/
def presEquiv : Additive (HomotopyGroup (Fin (m + 2)) (PresentationComplex A m) (presPt A m)) ≃+ A :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (freeToPres A m) (freeToPres_surjective A m)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (ker_freeToPres A m)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (evalHom A) (evalHom_surjective A)))

/-- **The class of the generator sphere labelled `a` maps to `a`.** -/
theorem presEquiv_presGen (a : A) : presEquiv A m (Additive.ofMul (presGen A m a)) = a := by
  rw [presEquiv, AddEquiv.trans_apply, ← freeToPres_of]
  have : (QuotientAddGroup.quotientKerEquivOfSurjective (freeToPres A m)
      (freeToPres_surjective A m)).symm (freeToPres A m (FreeAddCommGroup.of a)) =
      (FreeAddCommGroup.of a : FreeAddCommGroup A ⧸ (freeToPres A m).ker) :=
    (AddEquiv.symm_apply_eq _).2 rfl
  rw [this, AddEquiv.trans_apply]
  exact evalHom_of A a

end StableAdams.ArithmeticFractureSquare.AbelianPresentation
