module

public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.RealizationComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import all Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.AlgebraicTopology.TopologicalSimplex
import all Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.Basic.Real.Basic
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.WeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy category of a singular complex is the fundamental groupoid

For a topological space `T`, the functor `singHo T : ho (Sing T) ⥤ Π T` (edges ↦ paths) extends to
an equivalence `FreeGroupoid (ho (Sing T)) ≌ Π T` (`isEquivalence_liftSingHo`). The inverse
`singInv T` sends a path to its singular `1`-simplex. It is well defined because path-homotopic
edges are equal in `ho (Sing T)` (`homMk_eq_of_homotopic`). The witness `2`-simplex is obtained
from the homotopy through the prism quotient map `Δ¹ × I ⟶ Δ²` of
`StableAdams.GammaSpaceHomotopyTheory.SingularCube`. It is functorial because the horn filler of
`StableAdams.GammaSpaceHomotopyTheory.SingularKan` gives a `2`-simplex with any two prescribed composable edges.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite TopCat SSet
open SimplexCategory.Truncated SimplicialObject.Truncated
open StableAdams.GammaSpaceHomotopyTheory.SingularCube SSet.Truncated.HomotopyCategory

namespace StableAdams.EtaleHomotopyType

namespace Realization

variable {T : TopCat.{u}}

/-- The homeomorphism `Δ¹ ≃ₜ I`. -/
abbrev hI : stdSimplex ℝ (Fin 2) ≃ₜ unitInterval := stdSimplexHomeomorphUnitInterval

lemma hI_vertex_zero : hI (stdSimplex.vertex 0) = 0 := rfl
lemma hI_vertex_one : hI (stdSimplex.vertex 1) = 1 := rfl

/-- The singular `1`-simplex of a path. -/
def edgeOfFun {a b : T} (γ : Path a b) : (toSSet.obj T) _⦋1⦌ :=
  (T.toSSetObjEquivSet (op ⦋1⦌)).symm ((γ : C(unitInterval, T)).comp ⟨hI, hI.continuous⟩)

lemma sing_edgeOfFun {a b : T} (γ : Path a b) (z : stdSimplex ℝ (Fin 2)) :
    T.toSSetObjEquivSet (op ⦋1⦌) (edgeOfFun γ) z = γ (hI z) := by
  change (T.toSSetObjEquivSet (op ⦋1⦌)) ((T.toSSetObjEquivSet (op ⦋1⦌)).symm _) z = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The edge of a path** between the points of two singular vertices. -/
def edgeOf {x y : (V2 T) _⦋0⦌₂} (γ : Path (pt (U0 x)) (pt (U0 y))) : SSet.Truncated.Edge x y where
  edge := edgeOfFun γ
  src_eq := by
    refine toSSetObj₀Equiv.injective (?_ : pt ((toSSet.obj T).δ 1 (edgeOfFun γ)) = pt (U0 x))
    rw [pt_δ, TopCat.toSSetObjEquiv_apply_eq, sing_edgeOfFun]
    exact (congrArg γ (congrArg hI (Convexity.StdSimplex.toStdSimplexSet_single _))).trans γ.source
  tgt_eq := by
    refine toSSetObj₀Equiv.injective (?_ : pt ((toSSet.obj T).δ 0 (edgeOfFun γ)) = pt (U0 y))
    rw [pt_δ, TopCat.toSSetObjEquiv_apply_eq, sing_edgeOfFun]
    exact (congrArg γ (congrArg hI (Convexity.StdSimplex.toStdSimplexSet_single _))).trans γ.target

lemma edgePath_edgeOf {x y : (V2 T) _⦋0⦌₂} (γ : Path (pt (U0 x)) (pt (U0 y))) :
    edgePath (edgeOf γ) = γ := by
  ext t
  change sing (edgeOfFun γ) (φ t) = γ t
  rw [TopCat.toSSetObjEquiv_apply_eq, sing_edgeOfFun]
  exact congrArg γ (Convexity.StdSimplex.homeomorphI.apply_symm_apply t)

lemma edgeOf_edgePath {x y : (V2 T) _⦋0⦌₂} (e : SSet.Truncated.Edge x y) :
    edgeOf (edgePath e) = e := by
  apply SSet.Truncated.Edge.ext
  apply (T.toSSetObjEquivSet (op ⦋1⦌)).injective
  ext z
  change T.toSSetObjEquivSet (op ⦋1⦌) (edgeOfFun (edgePath e)) z =
    T.toSSetObjEquivSet (op ⦋1⦌) (U1 e.edge) z
  rw [sing_edgeOfFun]
  change sing (U1 e.edge) (φ (hI z)) = _
  exact congrArg (sing (U1 e.edge)) ((Homeomorph.symm_apply_eq _).2
    (Convexity.StdSimplex.homeomorphI_toStdSimplexSet_symm z).symm)

lemma sing_injective {n : ℕ} {a b : (toSSet.obj T) _⦋n⦌}
    (h : ∀ z, T.toSSetObjEquivSet _ a z = T.toSSetObjEquivSet _ b z) : a = b :=
  (T.toSSetObjEquivSet _).injective (ContinuousMap.ext h)

lemma sing_degenerate (x : (toSSet.obj T) _⦋0⦌) (z : stdSimplex ℝ (Fin 2)) :
    T.toSSetObjEquivSet _ ((toSSet.obj T).σ 0 x) z = pt x :=
  (toSSetObjEquivSet_σ_apply x 0 z).trans (toSSetObj₀Equiv_eq_toSSetObjEquivSet x _).symm

/-- **Path-homotopic edges are equal in the homotopy category of the singular complex.** -/
theorem homMk_eq_of_homotopic {x y : (V2 T) _⦋0⦌₂} (e e' : SSet.Truncated.Edge x y)
    (h : (edgePath e).Homotopic (edgePath e')) : homMk e = homMk e' := by
  obtain ⟨F⟩ := h
  let g : C(stdSimplex ℝ (Fin 2) × unitInterval, T) :=
    ⟨fun w => F (w.2, hI w.1), F.continuous.comp (continuous_snd.prodMk
      (hI.continuous.comp continuous_fst))⟩
  have hI1 : ∀ z : stdSimplex ℝ (Fin 2), z.1 0 = 0 → hI z = 1 := by
    intro z hz
    apply Subtype.ext
    have hs := z.2.2
    rw [Fin.sum_univ_two, hz, zero_add] at hs
    exact hs
  have hfac : Function.FactorsThrough g (prismC 1) := by
    intro a b hab
    obtain ⟨h1, h2 | h2⟩ := prismMap_inj hab
    · rw [show a = b from Prod.ext h1 h2]
    · change F (a.2, hI a.1) = F (b.2, hI b.1)
      rw [hI1 a.1 h2, hI1 b.1 (h1 ▸ h2), F.target, F.target]
  let G := (isQuotientMap_prismMap 1).lift g hfac
  have hG : ∀ w, G (prismMap 1 w) = g w := fun w =>
    congrArg (fun ψ : C(_, T) => ψ w) ((isQuotientMap_prismMap 1).lift_comp g hfac)
  let σ : (toSSet.obj T) _⦋2⦌ := (T.toSSetObjEquivSet (op ⦋2⦌)).symm G
  have hσ : ∀ (i : Fin 3) (z : stdSimplex ℝ (Fin 2)),
      T.toSSetObjEquivSet _ ((toSSet.obj T).δ i σ) z = G (stdSimplex.map i.succAbove z) := by
    intro i z
    rw [toSSetObjEquivSet_δ_apply]
    change (T.toSSetObjEquivSet (op ⦋2⦌)) ((T.toSSetObjEquivSet (op ⦋2⦌)).symm G) _ = _
    rw [Equiv.apply_symm_apply]
  let c : SSet.Truncated.Edge.CompStruct (SSet.Truncated.Edge.id x) e e' :=
    { simplex := σ
      d₂ := by
        refine sing_injective (fun z => ?_)
        change T.toSSetObjEquivSet _ ((toSSet.obj T).δ 2 σ) z =
          T.toSSetObjEquivSet _ ((toSSet.obj T).σ 0 (U0 x)) z
        rw [hσ, sing_degenerate]
        obtain ⟨⟨z', s'⟩, hzs⟩ := prismMap_surjective 1 (stdSimplex.map (Fin.succAbove 2) z)
        have h2 : (prismMap 1 (z', s')).1 2 = 0 := by
          rw [hzs]
          exact map_succAbove_apply_self 2 z
        have hz' : hI z' = 0 := by
          apply Subtype.ext
          rw [prismMap_val] at h2
          exact h2
        rw [← hzs, hG]
        change F (s', hI z') = _
        rw [hz', F.source]
      d₀ := by
        refine sing_injective (fun z => ?_)
        change T.toSSetObjEquivSet _ ((toSSet.obj T).δ 0 σ) z =
          T.toSSetObjEquivSet _ (U1 e.edge) z
        rw [hσ, ← prismMap_zero, hG]
        change F (0, hI z) = _
        rw [F.apply_zero]
        change sing (U1 e.edge) (φ (hI z)) = _
        exact congrArg (sing (U1 e.edge)) ((Homeomorph.symm_apply_eq _).2
          (Convexity.StdSimplex.homeomorphI_toStdSimplexSet_symm z).symm)
      d₁ := by
        refine sing_injective (fun z => ?_)
        change T.toSSetObjEquivSet _ ((toSSet.obj T).δ 1 σ) z =
          T.toSSetObjEquivSet _ (U1 e'.edge) z
        rw [hσ, ← prismMap_one, hG]
        change F (1, hI z) = _
        rw [F.apply_one]
        change sing (U1 e'.edge) (φ (hI z)) = _
        exact congrArg (sing (U1 e'.edge)) ((Homeomorph.symm_apply_eq _).2
          (Convexity.StdSimplex.homeomorphI_toStdSimplexSet_symm z).symm) }
  have := homMk_comp_homMk c
  rwa [homMk_id, Category.id_comp] at this

/-- **Composition filler**: two composable edges of the singular complex are two faces of a
`2`-simplex (the topological horn filler). -/
theorem exists_compStruct {x₀ x₁ x₂ : (V2 T) _⦋0⦌₂} (e₀₁ : SSet.Truncated.Edge x₀ x₁)
    (e₁₂ : SSet.Truncated.Edge x₁ x₂) :
    ∃ ε : SSet.Truncated.Edge x₀ x₂, Nonempty (SSet.Truncated.Edge.CompStruct e₀₁ e₁₂ ε) := by
  let g : ∀ j : Fin 3, j ≠ 1 → stdSimplex ℝ (Fin 2) → T :=
    fun j _ => if j = 0 then T.toSSetObjEquivSet (op ⦋1⦌) (U1 e₁₂.edge)
      else T.toSSetObjEquivSet (op ⦋1⦌) (U1 e₀₁.edge)
  have hv : ∀ z : stdSimplex ℝ (Fin 1), z = stdSimplex.vertex 0 := fun z => Subsingleton.elim _ _
  have hg : StableAdams.GammaSpaceHomotopyTheory.SingularKan.FaceCompatible 1 g := by
    intro j k hj hk hjk z
    rw [hv z, stdSimplex.map_vertex, stdSimplex.map_vertex]
    fin_cases j <;> fin_cases k
    all_goals first
      | exact absurd rfl hj
      | exact absurd rfl hk
      | exact absurd hjk (by decide)
      | skip
    show T.toSSetObjEquivSet (op ⦋1⦌) (U1 e₁₂.edge) (stdSimplex.vertex (0 : Fin 2)) =
      T.toSSetObjEquivSet (op ⦋1⦌) (U1 e₀₁.edge) (stdSimplex.vertex (1 : Fin 2))
    exact ((congrArg (sing (U1 e₁₂.edge)) (Convexity.StdSimplex.toStdSimplexSet_symm_vertex 0)).trans
      ((pt_src e₁₂).symm.trans (pt_tgt e₀₁))).trans
      (congrArg (sing (U1 e₀₁.edge)) (Convexity.StdSimplex.toStdSimplexSet_symm_vertex 1)).symm
  have hgc : ∀ j hj, Continuous (g j hj) := by
    intro j hj
    by_cases h : j = 0
    · simp only [g, h, ite_true]
      exact ContinuousMap.continuous _
    · simp only [g, h, ite_false]
      exact ContinuousMap.continuous _
  let Gc : C(stdSimplex ℝ (Fin 3), T) :=
    ⟨StableAdams.GammaSpaceHomotopyTheory.SingularKan.hornFiller 1 g, StableAdams.GammaSpaceHomotopyTheory.SingularKan.continuous_hornFiller hg hgc⟩
  let σ : (toSSet.obj T) _⦋2⦌ := (T.toSSetObjEquivSet (op ⦋2⦌)).symm Gc
  have hσ : ∀ (i : Fin 3) (z : stdSimplex ℝ (Fin 2)),
      T.toSSetObjEquivSet _ ((toSSet.obj T).δ i σ) z = Gc (stdSimplex.map i.succAbove z) := by
    intro i z
    rw [toSSetObjEquivSet_δ_apply]
    change (T.toSSetObjEquivSet (op ⦋2⦌)) ((T.toSSetObjEquivSet (op ⦋2⦌)).symm Gc) _ = _
    rw [Equiv.apply_symm_apply]
  have h2 : (toSSet.obj T).δ 2 σ = U1 e₀₁.edge := sing_injective fun z => by
    rw [hσ]
    exact StableAdams.GammaSpaceHomotopyTheory.SingularKan.hornFiller_map_succAbove hg (by decide) z
  have h0 : (toSSet.obj T).δ 0 σ = U1 e₁₂.edge := sing_injective fun z => by
    rw [hσ]
    exact StableAdams.GammaSpaceHomotopyTheory.SingularKan.hornFiller_map_succAbove hg (by decide) z
  have hsrc : (toSSet.obj T).δ 1 ((toSSet.obj T).δ 1 σ) = U0 x₀ := by
    refine toSSetObj₀Equiv.injective (?_ : pt _ = pt (U0 x₀))
    rw [pt_δ, sing_δ_vertex, pt_src e₀₁, ← h2, sing_δ_vertex]
    rfl
  have htgt : (toSSet.obj T).δ 0 ((toSSet.obj T).δ 1 σ) = U0 x₂ := by
    refine toSSetObj₀Equiv.injective (?_ : pt _ = pt (U0 x₂))
    rw [pt_δ, sing_δ_vertex, pt_tgt e₁₂, ← h0, sing_δ_vertex]
    rfl
  exact ⟨⟨(toSSet.obj T).δ 1 σ, hsrc, htgt⟩, ⟨{ simplex := σ, d₂ := h2, d₀ := h0, d₁ := rfl }⟩⟩

lemma cast_homotopic {X : Type*} [TopologicalSpace X] {a b a' b' : X} {p q : Path a b}
    (h : p.Homotopic q) (ha : a' = a) (hb : b' = b) : (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst ha hb
  exact h

lemma edgeOfFun_cast {a b a' b' : T} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    edgeOfFun (γ.cast ha hb) = edgeOfFun γ := rfl

/-- The singular vertex of a point. -/
abbrev vtx (t : T) : (V2 T) _⦋0⦌₂ := toSSetObj₀Equiv.symm t

lemma pt_vtx (t : T) : pt (U0 (vtx t)) = t := Equiv.apply_symm_apply _ _

/-- The edge of a path between arbitrary points. -/
abbrev pathEdge {t t' : T} (γ : Path t t') : SSet.Truncated.Edge (vtx t) (vtx t') :=
  edgeOf (γ.cast (pt_vtx t) (pt_vtx t'))

lemma homMk_pathEdge_eq {t t' : T} {γ γ' : Path t t'} (h : γ.Homotopic γ') :
    homMk (pathEdge γ) = homMk (pathEdge γ') :=
  homMk_eq_of_homotopic _ _ (by
    rw [edgePath_edgeOf, edgePath_edgeOf]
    exact cast_homotopic h _ _)

variable (T) in
/-- **The inverse functor** `Π T ⥤ FreeGroupoid (ho (Sing T))`: a path goes to its edge. -/
def singInv : FundamentalGroupoid T ⥤ FreeGroupoid (V2 T).HomotopyCategory where
  obj t := FreeGroupoid.mk (mk (vtx t.as))
  map {t t'} p := Quotient.lift (fun γ : Path t.as t'.as => FreeGroupoid.homMk (homMk (pathEdge γ)))
    (fun _ _ h => congrArg _ (homMk_pathEdge_eq h)) p
  map_id t := by
    change FreeGroupoid.homMk (homMk (pathEdge (Path.refl t.as))) = 𝟙 _
    have : pathEdge (Path.refl t.as) = SSet.Truncated.Edge.id (vtx t.as) := by
      apply SSet.Truncated.Edge.ext
      refine sing_injective fun z => ?_
      change T.toSSetObjEquivSet _ (edgeOfFun _) z =
        T.toSSetObjEquivSet _ ((toSSet.obj T).σ 0 (U0 (vtx t.as))) z
      rw [sing_edgeOfFun, sing_degenerate]
      exact (pt_vtx t.as).symm
    rw [this, homMk_id]
    exact (FreeGroupoid.of _).map_id _
  map_comp {t t' t''} p q := by
    induction p using Quotient.inductionOn with | h γ => ?_
    induction q using Quotient.inductionOn with | h δ => ?_
    change FreeGroupoid.homMk (homMk (pathEdge (γ.trans δ))) =
      FreeGroupoid.homMk (homMk (pathEdge γ)) ≫ FreeGroupoid.homMk (homMk (pathEdge δ))
    rw [← Functor.map_comp]
    congr 1
    obtain ⟨ε, ⟨c⟩⟩ := exists_compStruct (pathEdge γ) (pathEdge δ)
    rw [homMk_comp_homMk c]
    refine (homMk_eq_of_homotopic _ _ ?_).symm
    have hc := singHo_map_comp c
    have hq : ((edgePath (pathEdge γ)).trans (edgePath (pathEdge δ))).Homotopic (edgePath ε) :=
      Quotient.exact hc
    rw [edgePath_edgeOf, edgePath_edgeOf] at hq
    rw [edgePath_edgeOf]
    exact hq.symm

lemma quot_cast {a b a' b' : T} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.cast ha hb)) =
      eqToHom (congrArg FundamentalGroupoid.mk ha) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
          eqToHom (congrArg FundamentalGroupoid.mk hb).symm := by
  subst ha hb
  simp

variable (T) in
lemma liftSingHo_comp_singInv : FreeGroupoid.lift (singHo T) ⋙ singInv T = 𝟭 _ := by
  apply FreeGroupoid.lift_unique'
  rw [← Functor.assoc, FreeGroupoid.lift_spec, Functor.comp_id]
  have hx : ∀ x : (V2 T) _⦋0⦌₂, vtx (pt (U0 x)) = x := fun x => Equiv.symm_apply_apply _ _
  refine functor_ext (fun x => congrArg (fun v => FreeGroupoid.mk (mk v)) (hx x))
    (fun x y e => ?_)
  have he : (pathEdge (edgePath e)).edge = e.edge :=
    (edgeOfFun_cast _ _ _).trans (congrArg SSet.Truncated.Edge.edge (edgeOf_edgePath e))
  rw [Functor.comp_map, singHo_map_homMk]
  change FreeGroupoid.homMk (homMk (pathEdge (edgePath e))) = _
  have key := congrArg (FreeGroupoid.of (V2 T).HomotopyCategory).map
    (NerveHomotopy.homMk_congr _ e (hx x) (hx y) he)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at key
  exact key

variable (T) in
lemma singInv_comp_liftSingHo : singInv T ⋙ FreeGroupoid.lift (singHo T) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun t => congrArg FundamentalGroupoid.mk (pt_vtx t.as))
    (fun t t' p => ?_)
  induction p using Quotient.inductionOn with | h γ => ?_
  change (FreeGroupoid.lift (singHo T)).map (FreeGroupoid.homMk (homMk (pathEdge γ))) = _
  refine (FreeGroupoid.lift_map_homMk _ _).trans ((singHo_map_homMk _).trans ?_)
  have key := quot_cast γ (pt_vtx t.as) (pt_vtx t'.as)
  rw [← edgePath_edgeOf (γ.cast (pt_vtx t.as) (pt_vtx t'.as))] at key
  exact key

variable (T) in
/-- **The fundamental groupoid of a space is the free groupoid on the homotopy category of its
singular complex**, through `singHo`. -/
def singEquiv : FreeGroupoid (V2 T).HomotopyCategory ≌ FundamentalGroupoid T :=
  CategoryTheory.Equivalence.mk (FreeGroupoid.lift (singHo T)) (singInv T)
    (eqToIso (liftSingHo_comp_singInv T).symm) (eqToIso (singInv_comp_liftSingHo T))

instance isEquivalence_liftSingHo : (FreeGroupoid.lift (singHo T)).IsEquivalence :=
  (singEquiv T).isEquivalence_functor

/-- **The realization comparison is an equivalence of groupoids**
`FreeGroupoid (ho K) ≌ Π |K|`, for every simplicial set `K`, with `|K| = SSet.toTop.obj K`. -/
instance isEquivalence_realizationFunctor (K : SSet.{u}) : (realizationFunctor K).IsEquivalence := by
  have := Pi1Invariance.isEquivalence_pi1_unit K
  have h2 : (FreeGroupoid.lift (singHo (SSet.toTop.obj K))).IsEquivalence :=
    isEquivalence_liftSingHo
  rw [realizationFunctor, ← FreeGroupoid.map_comp_lift]
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ this h2

/-- The realization comparison, as an equivalence. -/
def realizationEquiv (K : SSet.{u}) :
    FreeGroupoid K.HomotopyCategory ≌ FundamentalGroupoid (SSet.toTop.obj K) :=
  (realizationFunctor K).asEquivalence

/-- The realized vertex is the vertex of the realization model. -/
lemma realPt_eq_vertex {K : SSet.{u}} (k : K _⦋0⦌) :
    realPt k = StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex k := rfl

end Realization

end StableAdams.EtaleHomotopyType
