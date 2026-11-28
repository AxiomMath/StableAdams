module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transitive
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.CoefficientHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Shapiro's lemma for a transitive action with simplex lifting, arbitrary coefficients

`quasiIso_stabIncl_coeff`: for a continuous right action of `G` on `X`, `x₀` with stabilizer `K` and
simplex lifting through the orbit map, the stabilizer inclusion `B_sing K ⟶ B(G, X)` is an
`A`-homology isomorphism for every coefficient module `A` (in particular integrally). Same rows as
`quasiIso_stabIncl`: the discrete Shapiro lemma `shapiro_isIso_homologyMap` is coefficient-generic.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

open Bar

variable {R : Type} [Ring R] (A : ModuleCat.{0} R)

section HomologyIso

variable {X Y Z : SSet.{0}}

theorem isIso_homologyMap_iso_coeff (e : X ≅ Y) (n : ℕ) : IsIso (SSet.homologyMap e.hom A n) :=
  ⟨SSet.homologyMap e.inv A n, by rw [← SSet.homologyMap_comp, e.hom_inv_id, SSet.homologyMap_id],
    by rw [← SSet.homologyMap_comp, e.inv_hom_id, SSet.homologyMap_id]⟩

theorem isIso_homologyMap_comp_coeff (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (hf : IsIso (SSet.homologyMap f A n)) (hg : IsIso (SSet.homologyMap g A n)) :
    IsIso (SSet.homologyMap (f ≫ g) A n) := by
  rw [SSet.homologyMap_comp]
  infer_instance

theorem isIso_homologyMap_of_comp_coeff (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    [hg : IsIso (SSet.homologyMap g A n)] (h : IsIso (SSet.homologyMap (f ≫ g) A n)) :
    IsIso (SSet.homologyMap f A n) := by
  rw [SSet.homologyMap_comp] at h
  exact IsIso.of_isIso_comp_right _ (SSet.homologyMap g A n)

end HomologyIso

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]
variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2)
  (x₀ : X) (K : Subgroup G) [SequentialSpace K]
  (hstab : ∀ g, α.act x₀ g = x₀ ↔ g ∈ K)

theorem isIso_homologyMap_barSetMapOf_stab_coeff (q : ℕ) (n : ℕ) :
    IsIso (SSet.homologyMap (barSetMapOf (rowAction (pointAction K) (continuous_pointAct K) q)
      (ptAction (stabSub K q)) (fun _ => PUnit.unit) (stabSubEquiv K q) (fun _ _ => rfl)) A n) := by
  have hbij : Function.Bijective (stabSubEquiv K q) := by
    refine ⟨fun a b h => ?_, fun γ => ⟨⟨fun t => ⟨γ.1 t, γ.2 t⟩, ?_⟩, rfl⟩⟩
    · ext t
      exact congrArg (fun c : stabSub K q => (c : C(Simp q, G)) t) h
    · exact (γ.1.continuous.subtype_mk _)
  let e : C(Simp q, K) ≃* stabSub K q := MulEquiv.ofBijective _ hbij
  let inv : barSet (ptAction (stabSub K q)) ⟶
      barSet (rowAction (pointAction K) (continuous_pointAct K) q) :=
    barSetMapOf (ptAction (stabSub K q)) (rowAction (pointAction K) (continuous_pointAct K) q)
      (fun _ => ContinuousMap.const _ PUnit.unit) e.symm.toMonoidHom (fun _ _ => by ext)
  refine ⟨SSet.homologyMap inv A n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp]
    have h : barSetMapOf (rowAction (pointAction K) (continuous_pointAct K) q)
        (ptAction (stabSub K q)) (fun _ => PUnit.unit) (stabSubEquiv K q) (fun _ _ => rfl) ≫ inv =
          𝟙 _ := by
      ext p x
      refine Prod.ext ?_ (funext fun i => ?_)
      · ext t
      · change e.symm (e (x.2 i)) = x.2 i
        exact e.symm_apply_apply _
    rw [h, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp]
    have h : inv ≫ barSetMapOf (rowAction (pointAction K) (continuous_pointAct K) q)
        (ptAction (stabSub K q)) (fun _ => PUnit.unit) (stabSubEquiv K q) (fun _ _ => rfl) =
          𝟙 _ := by
      ext p x
      refine Prod.ext rfl (funext fun i => ?_)
      change e (e.symm (x.2 i)) = x.2 i
      exact e.apply_symm_apply _
    rw [h, SSet.homologyMap_id]

variable (hlift : ∀ (q : ℕ) (τ : C(Simp q, X)), ∃ γ : C(Simp q, G), ∀ t, α.act x₀ (γ t) = τ t)

include hact hlift in
/-- Each row of `B_sing K ⟶ B(G, X)` is an `A`-homology isomorphism. -/
theorem quasiIso_rowSSetMap_stab_coeff (q : ℕ) :
    QuasiIso (SSet.chainComplexMap
      (rowSSetMap (Functor.whiskerRight (stabFunctor α x₀ K hstab).nerveMap TopCat.toSSet) q) A) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (SSet.homologyMap _ A n)
  have hsh := shapiro_isIso_homologyMap (rowAction α hact q) (ContinuousMap.const _ x₀)
    (stabSub K q) (rowAction_stab α hact x₀ K hstab q) (liftSection α x₀ hlift q)
    (liftSection_spec α hact x₀ hlift q) (liftSection_const α x₀ hlift q) A n
  have hb := isIso_homologyMap_barSetMapOf_stab_coeff A K q n
  have h2 := isIso_homologyMap_iso_coeff A (actionRowIso (pointAction K) (continuous_pointAct K) q) n
  have h1 := isIso_homologyMap_iso_coeff A (actionRowIso α hact q) n
  refine isIso_homologyMap_of_comp_coeff A _ (actionRowIso α hact q).hom n ?_
  have e := congrArg (fun f => IsIso (SSet.homologyMap f A n))
    ((rowSSetMap_stab α hact x₀ K hstab q).trans
      (congrArg (fun g => (actionRowIso (pointAction K) (continuous_pointAct K) q).hom ≫ g)
        (barSetMapOf_stab_eq α hact x₀ K hstab q)))
  exact e.mpr (isIso_homologyMap_comp_coeff A (actionRowIso (pointAction K) (continuous_pointAct K) q).hom
    _ n h2 (isIso_homologyMap_comp_coeff A _ _ n hb hsh))

include hact hlift in
/-- **Shapiro for a transitive action with simplex lifting, coefficients `A`.** -/
theorem quasiIso_stabIncl_coeff :
    QuasiIso (SSet.chainComplexMap (stabFunctor α x₀ K hstab).singNerveMap A) :=
  quasiIso_diagSSetMap_of_rows_coeff A _ fun q => quasiIso_rowSSetMap_stab_coeff A α hact x₀ K hstab hlift q

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
