module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.SingularLoopComparison
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Sing (Ω W) ≅ Ωₛ (Sing W)`

The loop comparison `ν : Sing (Ω W) → Ωₛ Sing W` is an isomorphism of pointed simplicial sets.
The inverse sends a natural family `φ ∈ M(C, Sing W)_m` to the singular simplex
`Δᵐ → Ω W` adjoint to the composite
`|Δ[m] × Δ[1]| → |Δ[m] × C| → W` built from `φ`, using the realized product homeomorphism
`|Δ[m] × Δ[1]| ≃ₜ Δᵐ × I`.
-/

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace LoopComparison

open RealizationPiZero ProdSimplex PtSSet PtTop Spectrum

variable (W : PtTop.{u})

/-- The level map of `Δ[m] × Δ[1] → Sing W`. -/
noncomputable def famApp {m : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌)
    (K : SimplexCategoryᵒᵖ) (p : (Δ[m] : SSet.{u}).obj K × (Δ[1] : SSet.{u}).obj K) :
    (TopCat.toSSet.obj W.X).obj K :=
  (φ.app K (SSet.stdSimplex.objEquiv p.1)).toFun (CircleQuotient.quot.app K p.2)

lemma famApp_naturality {m : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌)
    {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L)
    (p : (Δ[m] : SSet.{u}).obj K × (Δ[1] : SSet.{u}).obj K) :
    famApp W φ L ((Δ[m] : SSet.{u}).map θ p.1, (Δ[1] : SSet.{u}).map θ p.2) =
      (TopCat.toSSet.obj W.X).map θ (famApp W φ K p) := by
  have hq : CircleQuotient.quot.{u}.app L ((Δ[1] : SSet.{u}).map θ p.2) =
      (ptCircle.{u}.map θ).toFun (CircleQuotient.quot.{u}.app K p.2) := by
    have := ConcreteCategory.congr_hom (CircleQuotient.quot.{u}.naturality θ) p.2
    exact this
  have h := φ.nat θ (SSet.stdSimplex.objEquiv p.1) (CircleQuotient.quot.app K p.2)
  have e1 : SSet.stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map θ p.1) =
      θ.unop ≫ SSet.stdSimplex.objEquiv p.1 := rfl
  unfold famApp
  rw [hq, e1]
  refine h.trans ?_
  rfl

/-- The simplicial map `Δ[m] × Δ[1] → Sing W` attached to `φ ∈ M(C, Sing W)_m`. -/
noncomputable def famMap {m : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌) :
    (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ TopCat.toSSet.obj W.X where
  app K := TypeCat.ofHom (famApp W φ K)
  naturality K L θ := ConcreteCategory.hom_ext _ _ fun p => famApp_naturality W φ θ p

/-- The realized map `|Δ[m] × Δ[1]| → W`. -/
noncomputable def famReal {m : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌) :
    |(Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})| ⟶ W.X :=
  (sSetTopAdj.homEquiv _ _).symm (famMap W φ)

lemma famReal_simplex {m k : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌)
    (p : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋k⦌) (w : stdSimplex ℝ (Fin (k + 1))) :
    famReal W φ (simplex p w) =
      W.X.toSSetObjEquivSet _ ((φ.app _ (SSet.stdSimplex.objEquiv p.1)).toFun
        (CircleQuotient.quot.app _ p.2)) w := by
  have := PtSSet.adjunct_apply (famReal W φ) p w
  rw [famReal, Equiv.apply_symm_apply] at this
  exact this.symm

/-- The function `Δᵐ × I → W`. -/
noncomputable def famFun {m : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌)
    (q : stdSimplex ℝ (Fin (m + 1)) × unitInterval) : W.X :=
  famReal W φ ((productHomeoOfCompact _ _).symm (stdSimplexHomeo m q.1, intervalHomeo q.2))

lemma continuous_famFun {m : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌) :
    Continuous (famFun W φ) :=
  (famReal W φ).hom.continuous.comp ((productHomeoOfCompact _ _).symm.continuous.comp
    (((stdSimplexHomeo m).continuous.comp continuous_fst).prodMk
      (intervalHomeo.continuous.comp continuous_snd)))

/-- Values of `famFun` through any simplex of the prism. -/
lemma famFun_eq {m k : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌)
    (p : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋k⦌) (w : stdSimplex ℝ (Fin (k + 1)))
    (s : stdSimplex ℝ (Fin (m + 1))) (τ : unitInterval)
    (h : (productHomeoOfCompact _ _).symm (stdSimplexHomeo m s, intervalHomeo τ) = simplex p w) :
    famFun W φ (s, τ) = W.X.toSSetObjEquivSet _ ((φ.app _ (SSet.stdSimplex.objEquiv p.1)).toFun
        (CircleQuotient.quot.app _ p.2)) w := by
  unfold famFun
  rw [h, famReal_simplex]

open ChainCoupling in
/-- `famFun` is the basepoint on the boundary of the interval. -/
lemma famFun_endpoint {m : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌)
    (s : stdSimplex ℝ (Fin (m + 1))) (v : Fin 2) :
    famFun W φ (s, stdSimplexHomeomorphUnitInterval (stdSimplex.vertex v)) = W.pt := by
  obtain ⟨k, p, w, hz⟩ := exists_simplex
    ((productHomeoOfCompact (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u})).symm
      (stdSimplexHomeo m s, intervalHomeo (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex v))))
  rw [famFun_eq W φ p w _ _ hz.symm]
  have hc := congrArg (coord _ _) hz
  rw [coord_simplex] at hc
  rw [← coordEquiv_apply, productHomeoOfCompact_symm_apply, Equiv.apply_symm_apply] at hc
  have h2 : simplex p.2 w = intervalHomeo (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex v)) :=
    congrArg Prod.snd hc
  rw [simplex_stdSimplex] at h2
  have hb : stdSimplex.map (SSet.stdSimplex.objEquiv p.2).toOrderHom w = stdSimplex.vertex v := by
    have := (stdSimplexHomeo 1).injective h2
    rw [this]
    exact Homeomorph.symm_apply_apply _ _
  set b := (SSet.stdSimplex.objEquiv p.2).toOrderHom
  -- every point of the support of `w` is sent to `v`
  have hsupp : ∀ i, b (gEnum w i) = v := by
    intro i
    by_contra hne
    have hpos := gEnum_pos w i
    have h0 : stdSimplex.map b w (b (gEnum w i)) = 0 := by
      rw [hb]; simp [Pi.single_apply, hne]
    have := le_map_apply b w (gEnum w i)
    rw [h0] at this
    exact absurd hpos (not_lt.2 this)
  let δ : ⦋gDim w⦌ ⟶ ⦋k⦌ := SimplexCategory.Hom.mk (gEnum w).toOrderHom
  have hw : stdSimplex.map δ.toOrderHom (gWeights w) = w := map_gEnum_gWeights w
  rw [← hw]
  have hnat := φ.nat δ.op (SSet.stdSimplex.objEquiv p.1) (CircleQuotient.quot.app _ p.2)
  refine (TopCat.toSSetObjEquivSet_naturality_apply δ _ (gWeights w)).symm.trans ?_
  change W.X.toSSetObjEquivSet _ (((sing W).map δ.op).toFun
    ((φ.app (op ⦋k⦌) (SSet.stdSimplex.objEquiv p.1)).toFun
      (CircleQuotient.quot.app (op ⦋k⦌) p.2))) (gWeights w) = W.pt
  rw [← hnat]
  have hq : (ptCircle.{u}.map δ.op).toFun (CircleQuotient.quot.{u}.app _ p.2) =
      (ptCircle.{u}.obj (op ⦋gDim w⦌)).point := by
    have := ConcreteCategory.congr_hom (CircleQuotient.quot.{u}.naturality δ.op) p.2
    refine this.symm.trans ?_
    apply CircleQuotient.quot_eq_of_const
    intro t₁ t₂
    change b (gEnum w t₁) = b (gEnum w t₂)
    rw [hsupp, hsupp]
  rw [hq, (φ.app _ _).map_point]
  change W.X.toSSetObjEquivSet _ ((W.X.toSSetObjEquivSet _).symm (ContinuousMap.const _ W.pt)) _ = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The singular simplex `Δᵐ → Ω W` attached to `φ`. -/
noncomputable def nuInvFun {m : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌) :
    C(stdSimplex ℝ (Fin (m + 1)), Path W.pt W.pt) where
  toFun s :=
    { toFun := fun τ => famFun W φ (s, τ)
      continuous_toFun := (continuous_famFun W φ).comp (continuous_const.prodMk continuous_id)
      source' := by
        have := famFun_endpoint W φ s 0
        rwa [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 from
          stdSimplexHomeomorphUnitInterval_zero] at this
      target' := by
        have := famFun_endpoint W φ s 1
        rwa [show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 from
          stdSimplexHomeomorphUnitInterval_one] at this }
  continuous_toFun := Path.continuous_uncurry_iff.1 (continuous_famFun W φ)

lemma intervalHomeo_edgeCoord {k : ℕ} (c : Fin (k + 1)) (t : stdSimplex ℝ (Fin (k + 1))) :
    intervalHomeo.{u} (edgeCoord c t) =
      simplex (CircleQuotient.ofMono (K := op ⦋k⦌) (Circle.uncut c)) t := by
  rw [simplex_stdSimplex]
  change stdSimplexHomeo 1 (stdSimplexHomeomorphUnitInterval.symm
    (stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut c) t))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

lemma uncut_one : (Circle.uncut (1 : Fin (1 + 1))) = OrderHom.id := by
  ext t
  fin_cases t <;> rfl

lemma edgeCoord_one (y : stdSimplex ℝ (Fin 2)) :
    edgeCoord (1 : Fin (1 + 1)) y = stdSimplexHomeomorphUnitInterval y := by
  change stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut 1) y) = _
  rw [uncut_one]
  exact congrArg _ (stdSimplex.map_id_apply y)

/-- `ν ∘ ν⁻¹ = id`. -/
lemma nuFam_nuInvFun {m : ℕ} (φ : PtSSet.MapFam ptCircle (sing W) ⦋m⦌) :
    nuFam W (nuInvFun W φ) = φ := by
  apply PtSSet.MapFam.ext
  funext k α
  obtain ⟨⟨k⟩⟩ := k
  apply Pointed.Hom.ext
  funext c
  obtain ⟨c⟩ := c
  change (W.X.toSSetObjEquivSet _).symm (loopSimplex W (nuInvFun W φ) α.toOrderHom c) = _
  refine (Equiv.symm_apply_eq _).2 ?_
  ext t
  change famFun W φ (stdSimplex.map α.toOrderHom t, edgeCoord c t) = _
  let p : ((Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) _⦋k⦌ :=
    (SSet.stdSimplex.objEquiv.symm α, CircleQuotient.ofMono (K := op ⦋k⦌) (Circle.uncut c))
  have h : (productHomeoOfCompact (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u})).symm
      (stdSimplexHomeo m (stdSimplex.map α.toOrderHom t), intervalHomeo (edgeCoord c t)) =
      simplex p t := by
    rw [productHomeoOfCompact_symm_apply, Equiv.symm_apply_eq, coordEquiv_apply, coord_simplex]
    refine Prod.ext ?_ ?_
    · exact (simplex_stdSimplex _ _).symm
    · exact intervalHomeo_edgeCoord (k := k) (c : Fin (k + 1)) t
  rw [famFun_eq W φ p t _ _ h]
  have hq : CircleQuotient.quot.{u}.app (op ⦋k⦌) p.2 = (⟨c⟩ : ULift (Fin (k + 1))) :=
    congrArg ULift.up (Circle.act_uncut c)
  rw [hq]
  rfl

/-- `ν⁻¹ ∘ ν = id`. -/
lemma nuInvFun_nuFam {m : ℕ} (Γ : C(stdSimplex ℝ (Fin (m + 1)), Path W.pt W.pt)) :
    nuInvFun W (nuFam W Γ) = Γ := by
  ext s τ
  change famFun W (nuFam W Γ) (s, τ) = Γ s τ
  obtain ⟨k, p, w, hz⟩ := exists_simplex
    ((productHomeoOfCompact (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u})).symm
      (stdSimplexHomeo m s, intervalHomeo τ))
  rw [famFun_eq W _ p w _ _ hz.symm]
  have hc := congrArg (coord _ _) hz
  rw [coord_simplex, ← coordEquiv_apply, productHomeoOfCompact_symm_apply,
    Equiv.apply_symm_apply] at hc
  have h1 : simplex p.1 w = stdSimplexHomeo m s := congrArg Prod.fst hc
  have h2 : simplex p.2 w = intervalHomeo τ := congrArg Prod.snd hc
  rw [simplex_stdSimplex] at h1 h2
  have hs : stdSimplex.map (SSet.stdSimplex.objEquiv p.1).toOrderHom w = s :=
    (stdSimplexHomeo m).injective h1
  have hτ : stdSimplexHomeomorphUnitInterval
      (stdSimplex.map (SSet.stdSimplex.objEquiv p.2).toOrderHom w) = τ := by
    have := (stdSimplexHomeo 1).injective h2
    rw [this]
    exact Homeomorph.apply_symm_apply _ _
  change W.X.toSSetObjEquivSet _ ((W.X.toSSetObjEquivSet _).symm (loopSimplex W Γ
    (SSet.stdSimplex.objEquiv p.1).toOrderHom
      (Circle.act (SSet.stdSimplex.objEquiv p.2).toOrderHom 1))) w = _
  rw [Equiv.apply_symm_apply]
  change Γ (stdSimplex.map (SSet.stdSimplex.objEquiv p.1).toOrderHom w)
    (edgeCoord (Circle.act (SSet.stdSimplex.objEquiv p.2).toOrderHom 1) w) = _
  rw [loop_edgeCoord_naturality, edgeCoord_one, hs, hτ]

/-- Simplices of `Sing (Ω W)` as singular simplices into the path space. -/
noncomputable def loopEquiv (m : ℕ) :
    (sing (loop W)).obj (op ⦋m⦌) ≃ C(stdSimplex ℝ (Fin (m + 1)), Path W.pt W.pt) :=
  (loop W).X.toSSetObjEquivSet (op ⦋m⦌)

lemma nu_app_apply {m : ℕ} (γ : (sing (loop W)).obj (op ⦋m⦌)) :
    ((nu W).app (op ⦋m⦌)).toFun γ = nuFam W (loopEquiv W m γ) :=
  rfl

lemma nuFam_bijective (m : ℕ) :
    Function.Bijective (nuFam W : C(stdSimplex ℝ (Fin (m + 1)), Path W.pt W.pt) → _) :=
  Function.bijective_iff_has_inverse.2 ⟨nuInvFun W, nuInvFun_nuFam W, nuFam_nuInvFun W⟩

/-- `ν` is bijective in every degree. -/
lemma nu_app_bijective (K : SimplexCategoryᵒᵖ) : Function.Bijective ((nu W).app K).toFun := by
  obtain ⟨⟨m⟩⟩ := K
  have e : ((nu W).app (op ⦋m⦌)).toFun = nuFam W ∘ loopEquiv W m := funext (nu_app_apply W)
  rw [e]
  exact (nuFam_bijective W m).comp (loopEquiv W m).bijective

/-- **`Sing (Ω W) ≅ Ωₛ (Sing W)`**: the loop comparison is an isomorphism. -/
instance isIso_nu : IsIso (nu W) := by
  have : ∀ K, IsIso ((nu W).app K) := fun K => by
    let e := Equiv.ofBijective _ (nu_app_bijective W K)
    exact ⟨⟨⟨e.symm, by
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact ((nu W).app K).map_point.symm⟩,
      Pointed.Hom.ext (funext e.symm_apply_apply),
      Pointed.Hom.ext (funext e.apply_symm_apply)⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The natural isomorphism `Sing (Ω W) ≅ Ωₛ (Sing W)`. -/
noncomputable def singLoopIso : sing (loop W) ≅ PtSSet.mapObj ptCircle (sing W) := asIso (nu W)

end LoopComparison

end StableAdams.GammaSpaceHomotopyTheory
