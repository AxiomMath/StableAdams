module

public import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.ComplexPoints
public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.TopologicalRegularAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionReduction
public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.BarComparison
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The complementary bar factor of `ι^{top}` is a mod-`p` chain quasi-isomorphism

For `p ≠ q`, every grading `J` and rigid subset `S`, the complementary bar factor map
`compFactorMap E J S : B(∏_{t ∉ S} N_{J t}(F̄_q)) → diag Sing B(∏_{t ∉ S} N_{J t}(ℂ))` of `ι^{top}` is a mod-`p`
chain quasi-isomorphism (`chainQI_compFactorMap`): it is the product of the rank-wise maps; in rank `0`
both bars are points; in positive rank `N_{m+1}(ℂ) ≅ (ℂˣ)^{m+1} ⋊ Σ_{m+1}` as topological groups (`normCEquiv`),
the semidirect comparison reduces to the torus comparison.
-/

open CategoryTheory CategoryTheory.Limits Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.ArithmeticFractureSquare.BarBorel

noncomputable section

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- The discrete normalizer of rank `i` over `F̄_q`. -/
abbrev ND (i : ℕ) : Type := TSemi (permAction i (Gdisc q))

/-- The rank-`i` factor of `ι^{top}`: the Teichmüller map followed by the analytic identification. -/
def ψN (i : ℕ) : ND (q := q) i →* fixedSN.GP i :=
  (pG i).symm.toMonoidHom.comp (normalizerMap (teichDisc E))

lemma barCmp_congr {G G' : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace G']
    [Group G'] [IsTopologicalGroup G'] {f g : G →* G'} (h : f = g) (hf : Continuous f) (hg : Continuous g) :
    barCmp f hf = barCmp g hg := by
  subst h; rfl

/-- A continuous multiplicative equivalence with continuous inverse induces an isomorphism of bar nerve spaces. -/
def barIsoOf {G G' : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace G']
    [Group G'] [IsTopologicalGroup G'] (f : G ≃* G') (hf : Continuous f) (hf' : Continuous f.symm) :
    topDiag (trivTopAct G) ≅ topDiag (trivTopAct G') where
  hom := (trivTopCoord f.toMonoidHom hf).topDiagHom
  inv := (trivTopCoord f.symm.toMonoidHom hf').topDiagHom
  hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => by
    apply Prod.ext
    · rfl
    funext k
    exact f.symm_apply_apply _)
  inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => by
    apply Prod.ext
    · rfl
    funext k
    exact f.apply_symm_apply _)

lemma barCmp_comp {G G' G'' : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace G']
    [Group G'] [IsTopologicalGroup G'] [TopologicalSpace G''] [Group G''] [IsTopologicalGroup G'']
    (f : G →* G') (g : G' →* G'') (hf : Continuous f) (hg : Continuous g) :
    barCmp (g.comp f) (hg.comp hf) = barCmp f hf ≫ diagSingMap (trivTopCoord g hg).topDiagHom := rfl

variable (p : ℕ) [Fact p.Prime]

def isTerminal_ptDiag_triv (G : Type) [Group G] [Subsingleton G] : IsTerminal (ptDiag (trivData G)) :=
  isTerminalOfSubsingleton _ (fun _ => inferInstanceAs (Subsingleton (PUnit × (Fin _ → G))))
    (fun _ => (PUnit.unit, fun _ => 1))

def isTerminal_diagSing_triv (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [Subsingleton G] :
    IsTerminal (diagSing (topDiag (trivTopAct G))) :=
  isTerminalOfSubsingleton _ (fun n => ⟨fun _ _ => (TopCat.toSSetObjEquiv _ n).injective
      (ContinuousMap.ext fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩)
    (fun n => constSimplex n (PUnit.unit, fun _ => 1))

instance : Subsingleton (ND (q := q) 0) :=
  ⟨fun _ _ => SemidirectProduct.ext (funext fun k => k.elim0) (Subsingleton.elim _ _)⟩

/-- **The rank-wise factor comparison** is a mod-`p` chain quasi-isomorphism. -/
theorem chainQI_ψN (hpq : p ≠ q) (i : ℕ) :
    ChainQI (ZMod p) (barCmp (ψN E i) continuous_of_discreteTopology) := by
  cases i with
  | zero =>
    have := BlockPres.subsingleton_GP_zero (P := fixedSN)
    have : IsIso (barCmp (ψN (q := q) E 0) continuous_of_discreteTopology) :=
      ⟨⟨(isTerminal_ptDiag_triv (ND (q := q) 0)).from _,
        (isTerminal_ptDiag_triv (ND (q := q) 0)).hom_ext _ _,
        (isTerminal_diagSing_triv (fixedSN.GP 0)).hom_ext _ _⟩⟩
    exact chainQI_of_isIso _ _
  | succ m =>
    have hψ : ∀ (k : Equiv.Perm (Fin (m + 1))) (t : Fin (m + 1) → Gdisc q),
        MonoidHom.piMap (fun _ : Fin (m + 1) => teichDisc E) (permAction (m + 1) (Gdisc q) k t) =
          permAction (m + 1) ℂˣ k (MonoidHom.piMap (fun _ : Fin (m + 1) => teichDisc E) t) := fun _ _ => rfl
    have e1 : (normalizerMap (n := m + 1) (teichDisc E) : ND (q := q) (m + 1) →* NC m) =
        semiMapHom (MonoidHom.piMap fun _ : Fin (m + 1) => teichDisc E) hψ :=
      MonoidHom.ext fun x => SemidirectProduct.ext rfl rfl
    have e2 : ψN E (m + 1) = (normCEquiv m).symm.toMonoidHom.comp
        (normalizerMap (n := m + 1) (teichDisc E) : ND (q := q) (m + 1) →* NC m) := rfl
    rw [barCmp_congr e2 _ ((continuous_normCEquiv_symm m).comp continuous_of_discreteTopology),
      barCmp_comp _ _ continuous_of_discreteTopology (continuous_normCEquiv_symm m),
      barCmp_congr e1 _ continuous_of_discreteTopology]
    have hT := chainQI_barCmp_semi (φd := permAction (m + 1) (Gdisc q)) (φ := permAction (m + 1) ℂˣ)
      (MonoidHom.piMap fun _ : Fin (m + 1) => teichDisc E)
      (continuous_pi fun _ => (continuous_of_discreteTopology (f := teichDisc E)).comp (continuous_apply _)) hψ
      (ZMod p) (chainQI_teichBar_pow E p hpq (m + 1))
    have hI : IsIso (diagSingMap (trivTopCoord (normCEquiv m).symm.toMonoidHom (continuous_normCEquiv_symm m)).topDiagHom) :=
      (bisimplicialDiag.mapIso (Functor.isoWhiskerRight
        (barIsoOf (normCEquiv m).symm (continuous_normCEquiv_symm m) (continuous_normCEquiv m)) TopCat.toSSet)).isIso_hom
    exact chainQI_comp _ hT (chainQI_of_isIso _ _)

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The inverse coordinate functor of `θComp`. -/
def θCompInv : SimpCoord (trivData (compGroup ℂ J S)) (trivTopAct (anCompGroup fixedSN J S)).D where
  Φ _ :=
    { F := fun x => x
      L := fun _ g => (pComp J S).symm g
      tgt := fun _ _ => rfl
      one := fun _ => map_one _
      mul := fun _ g h => map_mul _ g h }
  F_natural _ _ := rfl
  L_natural _ _ _ := rfl

lemma inv_θComp : inv (θComp J S).ptDiagHom = (θCompInv J S).ptDiagHom := by
  refine IsIso.inv_eq_of_hom_inv_id (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => ?_))
  refine Prod.ext rfl (funext fun k => ?_)
  exact (pComp J S).symm_apply_apply _

/-- The product of the rank-wise factors over the complement of the support. -/
def ψComp : (∀ t : {t : Fin n // t ∉ S}, ND (q := q) (J t.1)) →* anCompGroup fixedSN J S :=
  MonoidHom.piMap fun t => ψN E (J t.1)

/-- **The complementary bar factor map is the bar comparison of the product of the rank-wise factors.** -/
theorem compFactorMap_eq : compFactorMap E J S = barCmpD (ψComp E J S) := by
  rw [compFactorMap, inv_θComp]
  rfl

/-- **The complementary bar factor of `ι^{top}` is a mod-`p` chain quasi-isomorphism** (`p ≠ q`). -/
theorem chainQI_compFactorMap (hpq : p ≠ q) : ChainQI (ZMod p) (compFactorMap E J S) := by
  rw [compFactorMap_eq, barCmpD_eq (hψc := continuous_of_discreteTopology)]
  exact chainQI_barCmp_pi (fun t : {t : Fin n // t ∉ S} => ψN E (J t.1))
    (fun _ => continuous_of_discreteTopology) (ZMod p) fun t => chainQI_ψN E p hpq (J t.1)

end StableAdams.ArithmeticFractureSquare.PointNerve
