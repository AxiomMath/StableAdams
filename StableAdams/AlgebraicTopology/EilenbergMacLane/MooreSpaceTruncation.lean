module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpace.PresentationComplex
public import StableAdams.Topology.Homotopy.Telescope.CofibrationSequence
import all Mathlib.Basic.Real.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Whitehead
import all TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import all TauCeti.Topology.Homotopy.GenLoop.Map
import all TauCeti.Topology.PathSpace.Moore
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.Postnikov.ObstructionFreeExtension
import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher Eilenberg–Mac Lane spaces `K(A, n) = T_{n+1} M(A, n)`

The statement:

> For `n ≥ 2` set `K(A,n) = T_{n+1} M(A,n)`. This is a pointed connected Hausdorff CW complex with
> `πₙ ≅ A` and all other positive homotopy groups zero. For every pointed path-connected `Y` with
> `πᵢ Y = 0` for `i > n`, every homomorphism `a : A → πₙ Y` is induced by a based continuous map
> `K(A,n) → Y`. Consequently if `Y` is also `(n-1)`-connected and `a` is an isomorphism, this map
> is a weak homotopy equivalence; if `Y` has pointed CW type, it is a pointed homotopy equivalence.

Model: `M(A, n)` is the presentation complex
`StableAdams.ArithmeticFractureSquare.AbelianPresentation.PresentationComplex A m` (`n = m + 2`), `T_{n+1}` is the Tau Ceti
killing tower `TauCeti.killHomotopyGroups (n + 1)`, homotopy groups are
Mathlib's cubical `HomotopyGroup (Fin j)`, "weak homotopy equivalence" is the Tau Ceti predicate
`ContinuousMap.IsWeakHomotopyEquivalence`, "pointed CW type" is
`StableAdams.ArithmeticFractureSquare.Telescope.HasPointedCWType` and "pointed homotopy equivalence" is
`StableAdams.ArithmeticFractureSquare.Telescope.BasedHomotopyEquiv` with the given map as forward map.

Main declarations (namespace `StableAdams.ArithmeticFractureSquare.HigherEM`):

* `KA A m`, `kPt A m`, `kCW A m`: the space `K(A, m + 2)`, its base point, its CW structure;
* `exists_zero_cell_kPt`, `pathConnectedSpace_KA`, `subsingleton_homotopyGroup_KA`,
  `kTheta`, `kTheta_gen`: the space-level clauses;
* `exists_map_inducing`: the realization of a homomorphism `a : A → πₙ Y` by a based map;
* `isWeakHomotopyEquivalence_of_inducing`,
  `exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence`;
* `higher_eilenberg_maclane_construction` (`n = m + 2`): the package.

Route: the generator spheres of `W` are sent to representatives of
`a(a₀)` (`wedgeMap`, by `wedgeDesc`), relation spheres go to the trivial class because the induced
map `F(A) = πₙ W → πₙ Y` is `a ∘ ε` (`wedgeHom_comp_freeToWedge`); null-homotopies give
extensions over the relation disks (`ContinuousMap.nullhomotopic_iff_exists_extension_closedBall`),
glued by `attachDesc` (`presMap`); the killing-tower extension
`TopCat.Hom.exists_killHomotopyGroupsIncl_comp_eq` extends over `K`. The weak-equivalence clause uses the Tau Ceti criterion
`ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective` (one base point of a
path-connected source), which is proved by change of basepoint along paths. The pointed CW-type
clause uses the Tau Ceti Whitehead theorem
(`ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv`) and the well-pointed upgrade
`StableAdams.ArithmeticFractureSquare.CWHEP.exists_basedHomotopyEquiv_of_homotopyEquiv`, with the closed-HEP points of
CW complexes `StableAdams.ArithmeticFractureSquare.CWCat.isClosedHEP_singleton_univ`; no well-pointedness of `Y` is used.
-/

open CategoryTheory Topology Set Metric TauCeti RelCWComplex
open StableAdams.ArithmeticFractureSquare.AbelianPresentation StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.Telescope
open scoped Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.HigherEM

/-! ### The space `K(A, n)` -/

section Space

variable (A : Type u) [AddCommGroup A] (m : ℕ)

/-- `M(A, n)`, `n = m + 2`, as an object of `TopCat`. -/
abbrev MTop : TopCat.{u} := TopCat.of (PresentationComplex A m)

/-- **`K(A, n) = T_{n+1} M(A, n)`** for `n = m + 2`: the Tau Ceti killing tower of the presentation
complex at its base point, killing all homotopy groups from dimension `n + 1 = m + 3` on. -/
abbrev KA : TopCat.{u} := killHomotopyGroups (m + 3) (MTop A m) (presPt A m)

/-- The inclusion `M(A, n) → K(A, n)`. -/
abbrev kIncl : MTop A m ⟶ KA A m := killHomotopyGroupsIncl (m + 3) (MTop A m) (presPt A m)

/-- The base point of `K(A, n)`, the image of the base point of `M(A, n)`. -/
abbrev kPt : KA A m := kIncl A m (presPt A m)

theorem isEmpty_presCell_gt (k : ℕ) (hk : m + 3 < k) :
    IsEmpty (cell (univ : Set (MTop A m)) k) :=
  isEmpty_presCell A m k (by omega) (by omega) (by omega)

/-- **The CW structure of `K(A, n)`** (Tau Ceti `killHomotopyGroupsCWComplex`; its hypothesis that
`M(A, n)` has no cells above dimension `n + 1` is `isEmpty_presCell`). -/
instance kCW : CWComplex (univ : Set (KA A m)) :=
  killHomotopyGroupsCWComplex (m + 3) (MTop A m) (presPt A m) (isEmpty_presCell_gt A m)

instance t2Space_KA : T2Space (KA A m) :=
  instT2SpaceKillHomotopyGroups (m + 3) (MTop A m) (presPt A m)

/-- `K(A, n)` is path connected. -/
theorem pathConnectedSpace_KA : PathConnectedSpace (KA A m) :=
  haveI : PathConnectedSpace (MTop A m) := pathConnectedSpace_pres A m
  instPathConnectedSpaceKillHomotopyGroups (m + 3) (MTop A m) (presPt A m)

/-- The base point of `K(A, n)` is a `0`-cell. -/
theorem exists_zero_cell_kPt : ∃ j : cell (univ : Set (KA A m)) 0, map 0 j 0 = kPt A m := by
  let j₀ : cell (univ : Set (MTop A m)) 0 := (presCellZeroEquiv A m).symm ()
  refine ⟨(killHomotopyGroupsCWComplexCellEquiv (m + 3) (MTop A m) (presPt A m)
    (isEmpty_presCell_gt A m) 0).symm (.inl j₀), ?_⟩
  have h := congrFun (coe_map_killHomotopyGroupsCWComplexCellEquiv_symm_inl (m + 3) (MTop A m)
    (presPt A m) (isEmpty_presCell_gt A m) 0 j₀) 0
  refine h.trans ?_
  change kIncl A m (map 0 j₀ 0) = kIncl A m (presPt A m)
  rw [presCW_map_zero A m j₀ 0]

/-- The inclusion `M(A, n) → K(A, n)` is bijective on `π_j` for `j ≤ n`. -/
theorem bijective_kIncl {j : ℕ} (hj : j < m + 3) :
    Function.Bijective (HomotopyGroup.map (N := Fin j) (x := presPt A m) (kIncl A m).hom rfl) :=
  bijective_homotopyGroupMap_killHomotopyGroupsIncl (m + 3) (MTop A m) (presPt A m)
    (N := Fin j) (by simpa using hj)

/-- The homotopy groups of `K(A, n)` at the base point vanish below `n`. -/
theorem subsingleton_homotopyGroup_KA_lt {j : ℕ} (hj : j < m + 2) :
    Subsingleton (HomotopyGroup (Fin j) (KA A m) (kPt A m)) := by
  have := subsingleton_homotopyGroup_pres A m j hj
  exact (bijective_kIncl A m (by omega : j < m + 3)).2.subsingleton

/-- The homotopy groups of `K(A, n)` at the base point vanish above `n`. -/
theorem subsingleton_homotopyGroup_KA_gt {j : ℕ} (hj : m + 2 < j) :
    Subsingleton (HomotopyGroup (Fin j) (KA A m) (kPt A m)) :=
  subsingleton_homotopyGroup_killHomotopyGroups (m + 3) (MTop A m) (presPt A m) (by omega)

/-- **All homotopy groups of `K(A, n)` other than `πₙ` vanish, at every base point.** -/
theorem subsingleton_homotopyGroup_KA (q : KA A m) {j : ℕ} (hj : j ≠ m + 2) :
    Subsingleton (HomotopyGroup (Fin j) (KA A m) q) := by
  have := pathConnectedSpace_KA A m
  rcases Nat.lt_or_gt_of_ne hj with h | h
  · exact StableAdams.ArithmeticFractureSquare.PostnikovSkeleton.subsingleton_homotopyGroup_of_pathConnected
      (subsingleton_homotopyGroup_KA_lt A m h) q
  · exact StableAdams.ArithmeticFractureSquare.PostnikovSkeleton.subsingleton_homotopyGroup_of_pathConnected
      (subsingleton_homotopyGroup_KA_gt A m h) q

/-- The inclusion `M(A, n) → K(A, n)` on `πₙ`, additively. -/
def kInclHom : Additive (HomotopyGroup (Fin (m + 2)) (PresentationComplex A m) (presPt A m)) →+
    Additive (HomotopyGroup (Fin (m + 2)) (KA A m) (kPt A m)) :=
  MonoidHom.toAdditive (HomotopyGroup.mapHom (kIncl A m).hom rfl)

theorem kInclHom_apply
    (z : Additive (HomotopyGroup (Fin (m + 2)) (PresentationComplex A m) (presPt A m))) :
    kInclHom A m z = Additive.ofMul (HomotopyGroup.map (kIncl A m).hom rfl z.toMul) := rfl

theorem kInclHom_bijective : Function.Bijective (kInclHom A m) :=
  bijective_kIncl A m (by omega)

/-- **The specified isomorphism `Θ : πₙ K(A, n) ≃+ A`**: the inverse of the inclusion
`πₙ M(A, n) ≅ πₙ K(A, n)` followed by `presEquiv : πₙ M(A, n) ≃+ A`. -/
def kTheta : Additive (HomotopyGroup (Fin (m + 2)) (KA A m) (kPt A m)) ≃+ A :=
  (AddEquiv.ofBijective (kInclHom A m) (kInclHom_bijective A m)).symm.trans (presEquiv A m)

theorem kTheta_kInclHom
    (z : Additive (HomotopyGroup (Fin (m + 2)) (PresentationComplex A m) (presPt A m))) :
    kTheta A m (kInclHom A m z) = presEquiv A m z := by
  rw [kTheta, AddEquiv.trans_apply]
  congr 1
  exact (AddEquiv.symm_apply_eq _).2 rfl

/-- **The generator sphere labelled `a` has class `a`** under `Θ`. -/
theorem kTheta_gen (a : A) :
    kTheta A m (Additive.ofMul (HomotopyGroup.map (kIncl A m).hom rfl (presGen A m a))) = a :=
  (kTheta_kInclHom A m (Additive.ofMul (presGen A m a))).trans (presEquiv_presGen A m a)

end Space

/-! ### Generalized loops as maps out of the one-sphere wedge -/

section Bar

variable {k : ℕ} {Y : Type u} [TopologicalSpace Y] {y₀ : Y}

/-- The one-sphere wedge `Wedge pt n` mapped to the Euclidean sphere by the Tau Ceti cube
quotient. -/
def wedgeToSphere : C(Wedge Pt.{u} (k + 2), sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1) :=
  bar.{u} (TauCeti.sphereGenLoop (k + 2))

/-- `bar γ` factors through the Tau Ceti sphere map `GenLoop.toSphere γ`. -/
theorem toSphere_comp_wedgeToSphere (γ : Ω^ (Fin (k + 2)) Y y₀) :
    (GenLoop.toSphere γ).comp wedgeToSphere.{u} = bar.{u} γ := by
  ext p
  rcases disk_cases (ptMaps Pt.{u} (k + 2)) p with ⟨x, rfl⟩ | ⟨i, b, -, rfl⟩
  · change GenLoop.toSphere γ (TauCeti.sphereNorthPole (k + 2)) = y₀
    exact GenLoop.toSphere_sphereNorthPole γ
  · change GenLoop.toSphere γ (TauCeti.cubeToSphere (k + 2) (toCube b)) = γ (toCube b)
    exact GenLoop.toSphere_cubeToSphere γ (toCube b)

/-- **A trivial class gives a null-homotopic sphere**: if `⟦γ⟧ = 1` then `bar γ` is
null-homotopic. -/
theorem nullhomotopic_bar {γ : Ω^ (Fin (k + 2)) Y y₀}
    (hγ : (⟦γ⟧ : HomotopyGroup (Fin (k + 2)) Y y₀) = (1 : HomotopyGroup (Fin (k + 2)) Y y₀)) :
    (bar.{u} γ).Nullhomotopic := by
  rw [← toSphere_comp_wedgeToSphere]
  exact ((HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere γ).1 hγ).comp_left _

end Bar

/-! ### Realizing a homomorphism `A → πₙ Y` on `M(A, n)` -/

section Realize

variable {A : Type u} [AddCommGroup A] {m : ℕ} {Y : Type u} [TopologicalSpace Y] {y₀ : Y}
  (a : A →+ Additive (HomotopyGroup (Fin (m + 2)) Y y₀))

/-- Chosen representatives of the classes `a(a₀)`. -/
def loops (x : A) : Ω^ (Fin (m + 2)) Y y₀ := (Additive.toMul (a x)).out

/-- **The map on the wedge**: the generator sphere `a₀` goes to a representative of `a(a₀)`. -/
def wedgeMap : C(Wedge A (m + 2), Y) := wedgeDesc (loops a)

theorem wedgeMap_pt : wedgeMap a (wedgePt A (m + 2)) = y₀ := rfl

theorem map_wedgeMap_gen (x : A) :
    HomotopyGroup.map (wedgeMap a) (wedgeMap_pt a) (gen A (m + 2) x) = Additive.toMul (a x) := by
  rw [gen, HomotopyGroup.map_mk]
  have : GenLoop.map (wedgeMap a) (wedgeMap_pt a) (genLoop A (m + 2) x) = loops a x :=
    GenLoop.ext _ _ fun t => wedgeDesc_genLoop _ x t
  rw [this, loops]
  exact Quotient.out_eq _

/-- The induced map `πₙ W → πₙ Y`, additively. -/
def wedgeHom : Additive (HomotopyGroup (Fin (m + 2)) (Wedge A (m + 2)) (wedgePt A (m + 2))) →+
    Additive (HomotopyGroup (Fin (m + 2)) Y y₀) :=
  MonoidHom.toAdditive (HomotopyGroup.mapHom (wedgeMap a) (wedgeMap_pt a))

/-- **`F(A) = πₙ W → πₙ Y` is `a ∘ ε`.** -/
theorem wedgeHom_comp_freeToWedge : (wedgeHom a).comp (freeToWedge m A) = a.comp (evalHom A) := by
  refine FreeAddCommGroup.lift_ext _ _ fun x => ?_
  rw [AddMonoidHom.comp_apply, freeToWedge_of, AddMonoidHom.comp_apply, evalHom_of]
  exact congrArg Additive.ofMul (map_wedgeMap_gen a x)

/-- **Every relation sphere goes to the trivial class.** -/
theorem map_wedgeMap_relLoop (r : Rel A) :
    HomotopyGroup.map (wedgeMap a) (wedgeMap_pt a) ⟦relLoop A m r⟧ = 1 := by
  rw [mk_relLoop]
  have h := congrArg Additive.toMul (DFunLike.congr_fun (wedgeHom_comp_freeToWedge a)
    (r : FreeAddCommGroup A))
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    (AddMonoidHom.mem_ker).1 r.2, map_zero] at h
  exact h

/-- The relation sphere `r` composed with `wedgeMap a` is null-homotopic. -/
theorem nullhomotopic_wedgeMap_relMap (r : Rel A) :
    ((wedgeMap a).comp (relMap A m r)).Nullhomotopic := by
  have h1 : (wedgeMap a).comp (bar (relLoop A m r)) =
      bar (GenLoop.map (wedgeMap a) (wedgeMap_pt a) (relLoop A m r)) := by
    rw [← toSphere_comp_wedgeToSphere, ← toSphere_comp_wedgeToSphere, GenLoop.toSphere_map,
      ContinuousMap.comp_assoc]
  have h2 : (wedgeMap a).comp (relMap A m r) =
      ((wedgeMap a).comp (bar (relLoop A m r))).comp (sphereToWedgeOne.{u} m : C(_, _)) := rfl
  rw [h2, h1]
  refine (nullhomotopic_bar ?_).comp_left _
  rw [← HomotopyGroup.map_mk]
  exact map_wedgeMap_relLoop a r

/-- Extensions of the relation spheres over the relation disks. -/
def relExt (r : Rel A) : C(closedBall (0 : Fin (m + 3) → ℝ) 1, Y) :=
  ((ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).1
    (nullhomotopic_wedgeMap_relMap a r)).choose

theorem relExt_spec (r : Rel A) (z : sphere (0 : Fin (m + 3) → ℝ) 1) :
    relExt a r ⟨z, sphere_subset_closedBall z.2⟩ = wedgeMap a (relMap A m r z) :=
  ((ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).1
    (nullhomotopic_wedgeMap_relMap a r)).choose_spec z

/-- **The map `M(A, n) → Y`**: `wedgeMap a` on `W`, extended over every relation disk. -/
def presMap : C(PresentationComplex A m, Y) :=
  attachDesc (Z := fun _ : Rel A => Fin (m + 3) → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) (relMap A m)
    (wedgeMap a) (relExt a) fun r z => relExt_spec a r z

theorem presMap_comp_presIncl : (presMap a).comp (presIncl A m) = wedgeMap a := rfl

theorem presMap_presPt : presMap a (presPt A m) = y₀ := rfl

theorem map_presMap_presGen (x : A) :
    HomotopyGroup.map (presMap a) (presMap_presPt a) (presGen A m x) = Additive.toMul (a x) := by
  rw [← map_wedgeMap_gen a x]
  exact rfl

/-- The induced map `πₙ M → πₙ Y`, additively. -/
def presHom : Additive (HomotopyGroup (Fin (m + 2)) (PresentationComplex A m) (presPt A m)) →+
    Additive (HomotopyGroup (Fin (m + 2)) Y y₀) :=
  MonoidHom.toAdditive (HomotopyGroup.mapHom (presMap a) (presMap_presPt a))

theorem presHom_freeToPres : (presHom a).comp (freeToPres A m) = a.comp (evalHom A) := by
  refine FreeAddCommGroup.lift_ext _ _ fun x => ?_
  rw [AddMonoidHom.comp_apply, freeToPres_of, AddMonoidHom.comp_apply, evalHom_of]
  exact congrArg Additive.ofMul (map_presMap_presGen a x)

theorem presEquiv_freeToPres :
    (presEquiv A m).toAddMonoidHom.comp (freeToPres A m) = evalHom A := by
  refine FreeAddCommGroup.lift_ext _ _ fun x => ?_
  rw [AddMonoidHom.comp_apply, freeToPres_of, evalHom_of]
  exact presEquiv_presGen A m x

/-- **`M(A, n) → Y` induces `a` on `πₙ`** under `presEquiv`. -/
theorem presHom_eq : presHom a = a.comp (presEquiv A m).toAddMonoidHom := by
  refine AddMonoidHom.ext fun y => ?_
  obtain ⟨w, rfl⟩ := freeToPres_surjective A m y
  have h1 := DFunLike.congr_fun (presHom_freeToPres a) w
  have h2 := DFunLike.congr_fun (presEquiv_freeToPres (A := A) (m := m)) w
  rw [AddMonoidHom.comp_apply] at h1 h2
  rw [h1, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h2]

end Realize

/-! ### Extension over `K(A, n)` -/

section Extend

variable {A : Type u} [AddCommGroup A] {m : ℕ} {Y : Type u} [TopologicalSpace Y] {y₀ : Y}

/-- **`higher-eilenberg-maclane-construction`, realization.** If `πᵢ(Y, y₀) = 0` for `i > n`, every
homomorphism `a : A → πₙ(Y, y₀)` is induced by a based map `F : K(A, n) → Y`:
`F_* = a ∘ Θ` on `πₙ`. (Path-connectedness of `Y` is not needed for this clause.) -/
theorem exists_map_inducing (hY : ∀ i, m + 2 < i → Subsingleton (HomotopyGroup (Fin i) Y y₀))
    (a : A →+ Additive (HomotopyGroup (Fin (m + 2)) Y y₀)) :
    ∃ (F : C(KA A m, Y)) (hF : F (kPt A m) = y₀),
      (F.comp (kIncl A m).hom = presMap a) ∧
      ∀ y : Additive (HomotopyGroup (Fin (m + 2)) (KA A m) (kPt A m)),
        Additive.ofMul (HomotopyGroup.map F hF y.toMul) = a (kTheta A m y) := by
  obtain ⟨F, hF⟩ := (TopCat.ofHom (presMap a) : MTop A m ⟶ TopCat.of Y).exists_killHomotopyGroupsIncl_comp_eq
    (n := m + 3) (X := MTop A m) (x := presPt A m) (fun k hk => hY k (by omega))
  have hcomp : F.hom.comp (kIncl A m).hom = presMap a := congrArg TopCat.Hom.hom hF
  have hb : F.hom (kPt A m) = y₀ := DFunLike.congr_fun hcomp (presPt A m)
  refine ⟨F.hom, hb, hcomp, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := (kInclHom_bijective A m).2 y
  rw [kTheta_kInclHom, kInclHom_apply]
  change Additive.ofMul (HomotopyGroup.map F.hom hb
    (HomotopyGroup.map (kIncl A m).hom rfl z.toMul)) = _
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_congr hcomp _ (presMap_presPt a)]
  exact DFunLike.congr_fun (presHom_eq a) z

end Extend

/-! ### Weak and pointed homotopy equivalences -/

section Equivalence

variable {A : Type u} [AddCommGroup A] {m : ℕ} {Y : Type u} [TopologicalSpace Y] {y₀ : Y}

/-- **Weak equivalence.** If `Y` is `(n - 1)`-connected with `πᵢ Y = 0` for `i > n` at `y₀`, and
`a` is an isomorphism, every based map `F : K(A, n) → Y` inducing `a` is a weak homotopy
equivalence (bijective on every `π_j` at every point and onto on path components). -/
theorem isWeakHomotopyEquivalence_of_inducing
    (hYlt : ∀ i, i < m + 2 → Subsingleton (HomotopyGroup (Fin i) Y y₀))
    (hYgt : ∀ i, m + 2 < i → Subsingleton (HomotopyGroup (Fin i) Y y₀))
    (a : A →+ Additive (HomotopyGroup (Fin (m + 2)) Y y₀)) (ha : Function.Bijective a)
    (F : C(KA A m, Y)) (hF : F (kPt A m) = y₀)
    (hFa : ∀ y : Additive (HomotopyGroup (Fin (m + 2)) (KA A m) (kPt A m)),
      Additive.ofMul (HomotopyGroup.map F hF y.toMul) = a (kTheta A m y)) :
    F.IsWeakHomotopyEquivalence := by
  have := pathConnectedSpace_KA A m
  subst hF
  refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective (kPt A m)).2 fun j => ?_
  rcases lt_trichotomy j (m + 2) with h | rfl | h
  · have := subsingleton_homotopyGroup_KA_lt A m h
    have := hYlt j h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩
  · have hfun : HomotopyGroup.map (N := Fin (m + 2)) F (rfl : F (kPt A m) = F (kPt A m)) =
        Additive.toMul ∘ a ∘ kTheta A m ∘ Additive.ofMul :=
      funext fun y => congrArg Additive.toMul (hFa (Additive.ofMul y))
    rw [hfun]
    exact Additive.toMul.bijective.comp
      (ha.comp ((kTheta A m).bijective.comp Additive.ofMul.bijective))
  · have := subsingleton_homotopyGroup_KA_gt A m h
    have := hYgt j h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩

/-- Replacing the forward map of a based homotopy equivalence by a map homotopic to it relative
to the base point. -/
def basedOfHomotopyRel {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q] {p₀ : P} {q₀ : Q}
    (e : BasedHomotopyEquiv P Q p₀ q₀) (f : C(P, Q)) (hf : f p₀ = q₀)
    (H : f.HomotopyRel e.toFun {p₀}) : BasedHomotopyEquiv P Q p₀ q₀ where
  toFun := f
  invFun := e.invFun
  map_base := hf
  inv_map_base := e.inv_map_base
  left := (H.compContinuousMap e.invFun).trans e.left
  right := (homotopyRelPrecomp H e.invFun (T := {q₀}) (by
    rintro d rfl
    exact e.inv_map_base)).trans e.right

/-- **Pointed homotopy equivalence.** If `Y` has pointed Hausdorff CW homotopy type, a based weak
homotopy equivalence `F : K(A, n) → Y` is a pointed homotopy equivalence with forward map `F`.
No well-pointedness of `Y` is assumed: Whitehead is applied to `E ∘ F : K(A, n) → B` for the
given based homotopy equivalence `E : Y → B` with a CW complex `B`. -/
theorem exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence (F : C(KA A m, Y))
    (hF : F (kPt A m) = y₀) (hw : F.IsWeakHomotopyEquivalence) (hY : HasPointedCWType Y y₀) :
    ∃ e : BasedHomotopyEquiv (KA A m) Y (kPt A m) y₀, e.toFun = F := by
  obtain ⟨B, tB, hB2, cB, b₀, ⟨E⟩⟩ := hY
  let EH : ContinuousMap.HomotopyEquiv Y B :=
    { toFun := E.toFun, invFun := E.invFun, left_inv := ⟨E.left.toHomotopy⟩,
      right_inv := ⟨E.right.toHomotopy⟩ }
  have hφ : (E.toFun.comp F).IsWeakHomotopyEquivalence :=
    (ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence EH).comp hw
  have hφb : E.toFun.comp F (kPt A m) = b₀ := by
    change E.toFun (F (kPt A m)) = b₀
    rw [hF, E.map_base]
  obtain ⟨Φ, hΦ⟩ := exists_basedHomotopyEquiv_of_homotopyEquiv
    (isClosedHEP_singleton_univ (kPt A m)) (isClosedHEP_singleton_univ b₀) (E.toFun.comp F) hφb
    hφ.homotopyEquiv hφ.homotopyEquiv_toFun
  let Ψ := Φ.trans E.symm
  have H : F.HomotopyRel Ψ.toFun {kPt A m} :=
    ((homotopyRelPrecomp E.left F (T := {kPt A m}) (by
      rintro d rfl
      exact hF)).symm).cast (ContinuousMap.id_comp F) (by
        change (E.invFun.comp E.toFun).comp F = E.invFun.comp Φ.toFun
        rw [hΦ]
        rfl)
  exact ⟨basedOfHomotopyRel Ψ F hF H, rfl⟩

end Equivalence

/-! ### The package -/

/-- **`higher-eilenberg-maclane-construction`**, for `n = m + 2`, about the actual space
`K(A, n) = T_{n+1} M(A, n)` (`KA A m`):

1. `K(A, n)` is Hausdorff, carries a CW structure (`kCW`) in which its base point is a `0`-cell,
   and is path connected;
2. `π_j(K(A, n), q) = 0` for every `j ≠ n` and every point `q`, and `Θ = kTheta : πₙ K(A, n) ≃+ A`
   sends the class of the generator sphere labelled `a` to `a`;
3. for every pointed path-connected `Y` with `πᵢ(Y, y₀) = 0` for `i > n`, every homomorphism
   `a : A → πₙ(Y, y₀)` is induced by a based map `F : K(A, n) → Y`, i.e. `F_* = a ∘ Θ`;
4. if moreover `Y` is `(n - 1)`-connected and `a` is bijective, then `F` is a weak homotopy
   equivalence, and if `Y` has pointed CW type then `F` is a pointed homotopy equivalence. -/
theorem higher_eilenberg_maclane_construction (A : Type u) [AddCommGroup A] (m : ℕ) :
    T2Space (KA A m) ∧ Nonempty (CWComplex (univ : Set (KA A m))) ∧
    (∃ j : cell (univ : Set (KA A m)) 0, map 0 j 0 = kPt A m) ∧
    PathConnectedSpace (KA A m) ∧
    (∀ (q : KA A m) (j : ℕ), j ≠ m + 2 → Subsingleton (HomotopyGroup (Fin j) (KA A m) q)) ∧
    (∀ a : A, kTheta A m
      (Additive.ofMul (HomotopyGroup.map (kIncl A m).hom rfl (presGen A m a))) = a) ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [PathConnectedSpace Y] (y₀ : Y),
      (∀ i, m + 2 < i → Subsingleton (HomotopyGroup (Fin i) Y y₀)) →
      ∀ a : A →+ Additive (HomotopyGroup (Fin (m + 2)) Y y₀),
        ∃ (F : C(KA A m, Y)) (hF : F (kPt A m) = y₀),
          (∀ y : Additive (HomotopyGroup (Fin (m + 2)) (KA A m) (kPt A m)),
            Additive.ofMul (HomotopyGroup.map F hF y.toMul) = a (kTheta A m y)) ∧
          ((∀ i, i < m + 2 → Subsingleton (HomotopyGroup (Fin i) Y y₀)) →
            Function.Bijective a →
            F.IsWeakHomotopyEquivalence ∧
              (HasPointedCWType Y y₀ →
                ∃ e : BasedHomotopyEquiv (KA A m) Y (kPt A m) y₀, e.toFun = F)) := by
  refine ⟨inferInstance, ⟨kCW A m⟩, exists_zero_cell_kPt A m, pathConnectedSpace_KA A m,
    fun q j hj => subsingleton_homotopyGroup_KA A m q hj, kTheta_gen A m,
    fun Y _ _ y₀ hY a => ?_⟩
  obtain ⟨F, hF, -, hFa⟩ := exists_map_inducing hY a
  refine ⟨F, hF, hFa, fun hYlt ha => ?_⟩
  have hw := isWeakHomotopyEquivalence_of_inducing hYlt hY a ha F hF hFa
  exact ⟨hw, exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence F hF hw⟩

end StableAdams.ArithmeticFractureSquare.HigherEM
