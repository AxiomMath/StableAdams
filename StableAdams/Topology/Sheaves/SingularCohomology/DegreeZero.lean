module

public import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPoints
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeZero
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree zero of the sheaf/singular comparison

On a space whose opens are paracompact normal and whose points
have arbitrarily small neighbourhoods joined to their centre, a singular `0`-cochain whose coboundary is locally zero
has locally constant point function, hence (simplices being connected) zero coboundary; and locally zero `0`-cochains
vanish. So `Q⁰(U)`-cocycles are exactly singular `0`-cocycles, and
`Ext⁰(ℤ_U, zSheaf0) ≃+ ConstCoh.H k (Sing U) 0`. On the actual point space `AffPt A` this gives
`Ext⁰(ℤ_U, k_X) ≃+ ConstCoh.H k (Sing U) 0` for Mathlib's constant sheaf.

* `eq_zero_of_locZero_zero`, `ptFun`, `isLocallyConstant_ptFun`, `simpD_zero_of_locZero`;
* `qMk0Equiv`, `map_ker_qMk0`, `kerQEquiv`;
* **`singExtConstCohZero`**, **`affPtConstExtEquivZero`**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable (k : Type) [Field k] {X : TopCat.{0}}

/-- **Locally zero `0`-cochains vanish.** -/
lemma eq_zero_of_locZero_zero {U : Opens X} (c : (cochPre (X := X) k 0).obj (op U)) (hc : c ∈ locZero k 0 U) :
    c = 0 := by
  funext σ
  rw [eq_vert σ]
  obtain ⟨W, h, hyW, e⟩ := hc _ (TopCat.toSSetObj₀Equiv σ).2
  have := congrFun e (vert ⟨(TopCat.toSSetObj₀Equiv σ).1, hyW⟩)
  change c ((TopCat.toSSet.map (inclOp h)).app _ _) = 0 at this
  rw [vert_incl] at this
  exact this

/-- The point function of a `0`-cochain. -/
def ptFun {U : Opens X} (f : (TopCat.toSSet.obj (TopCat.of U)) _⦋0⦌ → k) : U → k := fun y => f (vert y)

variable {k}

variable (hpath : ∀ (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
    ∀ y ∈ N, JoinedIn (N : Set X) x y)

include hpath in
/-- **A `0`-cochain with locally zero coboundary has locally constant point function.** -/
theorem isLocallyConstant_ptFun {U : Opens X} (f : (TopCat.toSSet.obj (TopCat.of U)) _⦋0⦌ → k)
    (hf : (simpD k _ 0 f : (cochPre (X := X) k 1).obj (op U)) ∈ locZero k 1 U) : IsLocallyConstant (ptFun k f) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  obtain ⟨W, hW, hyW, e⟩ := hf y.1 y.2
  obtain ⟨N, hyN, hNW, hj⟩ := hpath y.1 W hyW
  let g : (TopCat.toSSet.obj (TopCat.of W)) _⦋0⦌ → k := (cochPre k 0).map hW.op f
  have hg : simpD k _ 0 g = 0 :=
    (simpD_naturality k (TopCat.toSSet.map (inclOp hW)) 0 f).symm.trans e
  refine ⟨Subtype.val ⁻¹' (N : Set X), N.isOpen.preimage continuous_subtype_val, hyN, fun z hz => ?_⟩
  obtain ⟨γ, hγ⟩ := hj z.1 hz
  let γW : Path (⟨y.1, hyW⟩ : W) ⟨z.1, hNW hz⟩ :=
    { toFun := fun t => ⟨γ t, hNW (hγ t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hk := Artin.kerZero_joined k g hg γW
  have e1 : g (vert ⟨y.1, hyW⟩) = f (vert y) := by
    change f ((TopCat.toSSet.map (inclOp hW)).app _ (vert ⟨y.1, hyW⟩)) = _
    rw [vert_incl]
  have e2 : g (vert ⟨z.1, hNW hz⟩) = f (vert z) := by
    change f ((TopCat.toSSet.map (inclOp hW)).app _ (vert ⟨z.1, hNW hz⟩)) = _
    rw [vert_incl]
  change f (vert z) = f (vert y)
  rw [← e1, ← e2]
  exact hk.symm

include hpath in
/-- **A `0`-cochain with locally zero coboundary is a singular `0`-cocycle.** -/
theorem simpD_zero_of_locZero {U : Opens X} (f : (TopCat.toSSet.obj (TopCat.of U)) _⦋0⦌ → k)
    (hf : (simpD k _ 0 f : (cochPre (X := X) k 1).obj (op U)) ∈ locZero k 1 U) : simpD k _ 0 f = 0 := by
  funext σ
  let G : Convexity.StdSimplex ℝ (Fin 2) → k := fun t => ptFun k f ((TopCat.of U).toSSetObjEquiv (op ⦋1⦌) σ t)
  have hG : IsLocallyConstant G :=
    (isLocallyConstant_ptFun hpath f hf).comp_continuous ((TopCat.of U).toSSetObjEquiv (op ⦋1⦌) σ).continuous
  have hface : ∀ i : Fin 2, f ((TopCat.toSSet.obj (TopCat.of U)).δ i σ) =
      G (Convexity.StdSimplex.map (SimplexCategory.δ i).toOrderHom default) := by
    intro i
    rw [eq_vert ((TopCat.toSSet.obj (TopCat.of U)).δ i σ)]
    rfl
  rw [Diag.simpD_apply', Fin.sum_univ_two, hface, hface,
    hG.apply_eq_of_preconnectedSpace (Convexity.StdSimplex.map (SimplexCategory.δ 1).toOrderHom default)
      (Convexity.StdSimplex.map (SimplexCategory.δ 0).toOrderHom default)]
  simp

variable (k)

/-- **`C⁰(U) ≃+ Q⁰(U)`**: no `0`-cochain is locally zero except `0`. -/
def qMk0Equiv (U : Opens X) : (cochPre (X := X) k 0).obj (op U) ≃+ (qPre (X := X) k 0).obj (op U) :=
  AddEquiv.ofBijective ((qMk (X := X) k 0).app (op U)).hom
    ⟨(injective_iff_map_eq_zero _).2 fun c hc =>
      eq_zero_of_locZero_zero k c ((QuotientAddGroup.eq_zero_iff c).1 hc), QuotientAddGroup.mk_surjective⟩

variable (hX : OpensParaNormal X)

include hpath in
lemma map_ker_qMk0 (U : Opens X) :
    (simpD k (TopCat.toSSet.obj (TopCat.of U)) 0).ker.map (qMk0Equiv k U).toAddMonoidHom =
      secCocyc (qCx k hX) U 0 := by
  unfold secCocyc
  rw [qCx_d_app]
  ext q
  constructor
  · intro hq
    obtain ⟨f, hf, rfl⟩ := AddSubgroup.mem_map.1 hq
    have hf' : simpD k _ 0 f = 0 := hf
    apply AddMonoidHom.mem_ker.2
    change (QuotientAddGroup.mk (simpD k _ 0 f) : (cochPre (X := X) k 1).obj (op U) ⧸ locZero k 1 U) = 0
    rw [hf']
    rfl
  · intro hq
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine AddSubgroup.mem_map.2 ⟨f, AddMonoidHom.mem_ker.2 ?_, rfl⟩
    have h0 : (QuotientAddGroup.mk (simpD k _ 0 f) : (cochPre (X := X) k 1).obj (op U) ⧸ locZero k 1 U) = 0 := hq
    have hl := (QuotientAddGroup.eq_zero_iff _).1 h0
    exact simpD_zero_of_locZero hpath f hl

/-- **Singular `0`-cocycles are the `0`-cocycles of `Q^•(U)`.** -/
def kerQEquiv (U : Opens X) :
    (simpD k (TopCat.toSSet.obj (TopCat.of U)) 0).ker ≃+ secCocyc (qCx k hX) U 0 :=
  ((qMk0Equiv k U).addSubgroupMap _).trans (AddEquiv.addSubgroupCongr (map_ker_qMk0 k hpath hX U))

variable (hloc : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)

include hloc hpath in
/-- **Degree zero of the sheaf/singular comparison.** -/
def singExtConstCohZero (U : Opens X) :
    Ext.{0} (freeOpen U) (zSheaf0 k hX) 0 ≃+ ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) 0 :=
  ((singExtSecEquiv U k hX hloc 0).trans (kerQEquiv k hpath hX U).symm).trans
    (concHEquivConstCoh k (TopCat.toSSet.obj (TopCat.of U)) 0)

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- **Degree zero on the actual point space**: `Ext⁰(ℤ_U, k_X) ≃+ ConstCoh.H k (Sing U) 0` for Mathlib's constant
sheaf `k_X`. -/
def affPtConstExtEquivZero [Algebra.FiniteType ℂ A] (U : Opens (TopCat.of (AffPt A))) :
    Ext.{0} (freeOpen U) ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of k)) 0 ≃+ ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) 0 :=
  (extIsoEquiv (freeOpen U) (constantSheafIsoZ0_affPt (A := A) k) 0).trans
    (singExtConstCohZero k (fun x O hx => hpath_affPt x O hx) paraNormal_affPt
      (fun n x O hx => hloc_affPt k n x O hx) U)

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
