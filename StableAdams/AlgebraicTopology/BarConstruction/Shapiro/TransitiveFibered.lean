module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transitive
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.DiscreteFibered
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Map
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Shapiro's lemma over a transitive space

Let `G` act continuously on `X` and on `O`, let `ψ : X → O` be continuous and equivariant, and let
`G` act transitively on `O` with stabilizer `K` of `o₀`, every singular simplex of `O` lifting
through the orbit map of `o₀`.  Then the map `B(K, ψ⁻¹(o₀)) ⟶ B(G, X)` induced by the inclusions is
a rational homology isomorphism (`quasiIso_fibFunctor`).  Row by row this is
`fibShapiro_isIso_homologyMap`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

open Bar

section Equiv

variable {M M' Γ Γ' : Type} [Group Γ] [Group Γ'] (ρ : RightAction M Γ) (ρ' : RightAction M' Γ')
  (e : M ≃ M') (φ : Γ ≃* Γ') (hf : ∀ m γ, e (ρ.act m γ) = ρ'.act (e m) (φ γ))

/-- A bijective equivariant pair induces homology isomorphisms of bar constructions. -/
theorem isIso_homologyMap_barSetMapOf_of_equiv (n : ℕ) :
    IsIso (SSet.homologyMap (barSetMapOf ρ ρ' e φ.toMonoidHom hf) ratCoeff n) := by
  have hinv : ∀ m' γ', e.symm (ρ'.act m' γ') = ρ.act (e.symm m') (φ.symm.toMonoidHom γ') :=
    fun m' γ' => e.injective (by
      rw [e.apply_symm_apply, hf, e.apply_symm_apply]
      change _ = ρ'.act m' (φ (φ.symm γ'))
      rw [φ.apply_symm_apply])
  refine ⟨SSet.homologyMap (barSetMapOf ρ' ρ e.symm φ.symm.toMonoidHom hinv) ratCoeff n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp]
    have h : barSetMapOf ρ ρ' e φ.toMonoidHom hf ≫ barSetMapOf ρ' ρ e.symm φ.symm.toMonoidHom hinv =
        𝟙 _ := by
      ext p x
      exact Prod.ext (e.symm_apply_apply _) (funext fun i => φ.symm_apply_apply _)
    rw [h, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp]
    have h : barSetMapOf ρ' ρ e.symm φ.symm.toMonoidHom hinv ≫ barSetMapOf ρ ρ' e φ.toMonoidHom hf =
        𝟙 _ := by
      ext p x
      exact Prod.ext (e.apply_symm_apply _) (funext fun i => φ.apply_symm_apply _)
    rw [h, SSet.homologyMap_id]

end Equiv

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]

/-- `C(Δ^q, K) ≃* stabSub K q`. -/
def stabSubMulEquiv (K : Subgroup G) (q : ℕ) : C(Simp q, K) ≃* stabSub K q where
  toFun := stabSubEquiv K q
  invFun γ := ⟨fun t => ⟨γ.1 t, γ.2 t⟩, γ.1.continuous.subtype_mk _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := (stabSubEquiv K q).map_mul

/-- Postcomposition with `ψ` on simplices. -/
def psiStar {X O : Type} [TopologicalSpace X] [TopologicalSpace O] (ψ : X → O) (hψc : Continuous ψ) (q : ℕ) (τ : C(Simp q, X)) :
    C(Simp q, O) := (⟨ψ, hψc⟩ : C(X, O)).comp τ

theorem psiStar_fib {X O : Type} [TopologicalSpace X] [TopologicalSpace O] (ψ : X → O) (hψc : Continuous ψ) (o₀ : O) (q : ℕ)
    (τ : C(Simp q, FibreSet ψ o₀)) :
    psiStar ψ hψc q ⟨fun t => (τ t).1, continuous_subtype_val.comp τ.continuous⟩ =
      ContinuousMap.const (Simp q) o₀ :=
  ContinuousMap.ext fun t => (τ t).2

/-- Simplices of the fibre are the fibre of `ψ_*`. -/
def fibSimplexEquiv {X O : Type} [TopologicalSpace X] [TopologicalSpace O] (ψ : X → O) (hψc : Continuous ψ) (o₀ : O) (q : ℕ) :
    C(Simp q, FibreSet ψ o₀) ≃ FibreSet (psiStar ψ hψc q) (ContinuousMap.const (Simp q) o₀) :=
  Equiv.mk (fun τ => ⟨⟨fun t => (τ t).1, continuous_subtype_val.comp τ.continuous⟩,
      psiStar_fib ψ hψc o₀ q τ⟩)
    (fun τ => ⟨fun t => ⟨τ.1 t, congrArg (fun c => c t) τ.2⟩, τ.1.continuous.subtype_mk _⟩)
    (fun _ => rfl) (fun _ => rfl)

variable {X O : Type} [TopologicalSpace X] [TopologicalSpace O] [T2Space X]
  (α : ContRightAction X G) (hact : Continuous fun p : X × G => α.act p.1 p.2)
  (αO : ContRightAction O G) (hactO : Continuous fun p : O × G => αO.act p.1 p.2)
  (ψ : X → O) (hψc : Continuous ψ) (hψ : ∀ x g, ψ (α.act x g) = αO.act (ψ x) g)
  (o₀ : O) (K : Subgroup G) [SequentialSpace K] (hstab : ∀ g, αO.act o₀ g = o₀ ↔ g ∈ K)

include hψ in
theorem psiStar_act (q : ℕ) (τ : C(Simp q, X)) (γ : C(Simp q, G)) :
    psiStar ψ hψc q ((rowAction α hact q).act τ γ) =
      (rowAction αO hactO q).act (psiStar ψ hψc q τ) γ := by
  ext t
  exact hψ _ _

variable [SequentialSpace (FibreSet ψ o₀)]

include hψ hstab in
theorem act_mem_fibreSet (x : FibreSet ψ o₀) (k : K) : ψ (α.act x.1 k) = o₀ := by
  rw [hψ, x.2, (hstab _).2 k.2]

/-- The fibre action map. -/
def fibreAct (x : FibreSet ψ o₀) (k : K) : FibreSet ψ o₀ :=
  ⟨α.act x.1 k, act_mem_fibreSet α αO ψ hψ o₀ K hstab x k⟩

include hact in
theorem continuous_fibreAct :
    Continuous fun p : FibreSet ψ o₀ × K => fibreAct α αO ψ hψ o₀ K hstab p.1 p.2 :=
  (hact.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The action of the stabilizer `K` on the fibre `ψ⁻¹(o₀)`. -/
def fibreAction : ContRightAction (FibreSet ψ o₀) K where
  act := fibreAct α αO ψ hψ o₀ K hstab
  act_one x := Subtype.ext (α.act_one _)
  act_mul x k k' := Subtype.ext (α.act_mul _ _ _)
  cgX := (StableAdams.PolarDeformationRetraction.cgwhWitness_of_sequential_t2.{0, 0} (FibreSet ψ o₀)).compactly_generated
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction K).continuous_mul
  continuous_act := (continuous_fibreAct α hact αO ψ hψ o₀ K hstab).comp continuous_kspace_val

/-- The internal functor `ψ⁻¹(o₀) ⋊ K ⟶ X ⋊ G` induced by the inclusions. -/
abbrev fibFunctor : ContArrowFunctor (fibreAction α hact αO ψ hψ o₀ K hstab).actionCat α.actionCat :=
  actHomFunctor (fibreAction α hact αO ψ hψ o₀ K hstab) α Subtype.val continuous_subtype_val
    K.subtype continuous_subtype_val (fun _ _ => rfl)

theorem rowSSetMap_fib (q : ℕ) :
    rowSSetMap (Functor.whiskerRight (fibFunctor α hact αO ψ hψ o₀ K hstab).nerveMap
        TopCat.toSSet) q ≫ (actionRowIso α hact q).hom =
      (actionRowIso (fibreAction α hact αO ψ hψ o₀ K hstab)
          (continuous_fibreAct α hact αO ψ hψ o₀ K hstab) q).hom ≫
        barSetMapOf (rowAction (fibreAction α hact αO ψ hψ o₀ K hstab)
            (continuous_fibreAct α hact αO ψ hψ o₀ K hstab) q)
          (fibAction (rowAction α hact q) (rowAction αO hactO q) (psiStar ψ hψc q)
            (psiStar_act α hact αO hactO ψ hψc hψ q) (ContinuousMap.const _ o₀) (stabSub K q)
            (rowAction_stab αO hactO o₀ K hstab q))
          (fibSimplexEquiv ψ hψc o₀ q) (stabSubMulEquiv K q).toMonoidHom (fun _ _ => rfl) ≫
        fsIncl (rowAction α hact q) (rowAction αO hactO q) (psiStar ψ hψc q)
          (psiStar_act α hact αO hactO ψ hψc hψ q) (ContinuousMap.const _ o₀) (stabSub K q)
          (rowAction_stab αO hactO o₀ K hstab q) := by
  ext p e
  induction p using Opposite.rec with | op p =>
  obtain ⟨n⟩ := p
  refine Prod.ext ?_ (funext fun i => ?_)
  · ext t
    rfl
  · ext t
    rfl

variable (hlift : ∀ (q : ℕ) (τ : C(Simp q, O)), ∃ γ : C(Simp q, G), ∀ t, αO.act o₀ (γ t) = τ t)

include hactO hψc hlift in
theorem quasiIso_rowSSetMap_fib (q : ℕ) :
    QuasiIso (SSet.chainComplexMap
      (rowSSetMap (Functor.whiskerRight (fibFunctor α hact αO ψ hψ o₀ K hstab).nerveMap
        TopCat.toSSet) q) ratCoeff) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (SSet.homologyMap _ ratCoeff n)
  have hsh := fibShapiro_isIso_homologyMap (rowAction α hact q) (rowAction αO hactO q)
    (psiStar ψ hψc q) (psiStar_act α hact αO hactO ψ hψc hψ q) (ContinuousMap.const _ o₀)
    (stabSub K q) (rowAction_stab αO hactO o₀ K hstab q) (liftSection αO o₀ hlift q)
    (liftSection_spec αO hactO o₀ hlift q) (liftSection_const αO o₀ hlift q) ratCoeff n
  have hb := isIso_homologyMap_barSetMapOf_of_equiv
    (rowAction (fibreAction α hact αO ψ hψ o₀ K hstab)
      (continuous_fibreAct α hact αO ψ hψ o₀ K hstab) q)
    (fibAction (rowAction α hact q) (rowAction αO hactO q) (psiStar ψ hψc q)
      (psiStar_act α hact αO hactO ψ hψc hψ q) (ContinuousMap.const _ o₀) (stabSub K q)
      (rowAction_stab αO hactO o₀ K hstab q))
    (fibSimplexEquiv ψ hψc o₀ q) (stabSubMulEquiv K q) (fun _ _ => rfl) n
  have h1 := isIso_homologyMap_iso (actionRowIso α hact q) n
  have h2 := isIso_homologyMap_iso (actionRowIso (fibreAction α hact αO ψ hψ o₀ K hstab)
    (continuous_fibreAct α hact αO ψ hψ o₀ K hstab) q) n
  refine isIso_homologyMap_of_comp _ (actionRowIso α hact q).hom n ?_
  have e := congrArg (fun f => IsIso (SSet.homologyMap f ratCoeff n))
    (rowSSetMap_fib α hact αO hactO ψ hψc hψ o₀ K hstab q)
  exact e.mpr (isIso_homologyMap_comp _ _ n h2 (isIso_homologyMap_comp _ _ n hb hsh))

include hactO hψc hlift in
/-- **Shapiro over a transitive space**: `B(K, ψ⁻¹(o₀)) ⟶ B(G, X)` is a rational homology
isomorphism. -/
theorem quasiIso_fibFunctor :
    QuasiIso (SSet.chainComplexMap (fibFunctor α hact αO ψ hψ o₀ K hstab).singNerveMap ratCoeff) :=
  quasiIso_diagSSetMap_of_rows _ fun q =>
    quasiIso_rowSSetMap_fib α hact αO hactO ψ hψc hψ o₀ K hstab hlift q

end StableAdams.ConnectiveComplexKTheory
