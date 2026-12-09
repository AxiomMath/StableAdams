module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.CompletedEquivalence
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.EtaleRigidSections
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionQuasiIso
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Coproduct
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed points Γ-spaces with rigid sections in universe `1`

Let `Φ_p = C_p ⋙ ULift : SSet.{0} ⥤ SSet.{1}` (Bousfield–Kan `𝔽_p`-completion, then a universe lift).

* `rigSObjFCU p F : RigSObj.{1}` is the normalized Γ-space with rigid sections of `Φ_p` applied to
  the `F`-points of the integral `(S, N)` system (`E0F F ⋙ Φ_p` on `CT`, over `Spec ℤ`, at the
  completed basepoint vertex). It is the universe-`1` form of `rigSObjFC p F`. `rigSObjAnCU p` is
  the same for the analytic model `E0an`.
* `iotaTopRigSCU p E : rigSObjFCU p (F̄_q) ⟶ rigSObjAnCU p`: the universe-`1` form of the completed topological
  Teichmüller arrow. For `p ≠ q` it is an equivalence (`isEquiv_iotaTopRigSCU`), by `chainQI_iotaTopSec`, `bk_completion_mod_p_equivalences₀` and
  `isWeakEquivalence_ulift`.
-/

universe v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
 StableAdams.AlgebraicPermutativeCategories.EtGamma

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-! ### Whiskering across universes -/

section ops

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B)}
  {hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)}
  {hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S)} {hpt : P.BasepointFixed}
  {E0 E0' : C.FullSubcategory ⥤ SSet.{v}}

/-- Whiskering a structurally natural family by a functor into another universe. -/
def StructTrans.whiskerRightU (α : StructTrans C hD hR hpt E0 E0') (Φ : SSet.{v} ⥤ SSet.{w}) :
    StructTrans C hD hR hpt (E0 ⋙ Φ) (E0' ⋙ Φ) where
  appF J := Φ.map (α.appF J)
  appR J S := Φ.map (α.appR J S)
  nat_piece f a := by
    change Φ.map _ ≫ Φ.map _ = Φ.map _ ≫ Φ.map _
    rw [← Φ.map_comp, ← Φ.map_comp, α.nat_piece]
  nat_rig n I _ _ f := by
    change Φ.map _ ≫ Φ.map _ = Φ.map _ ≫ Φ.map _
    rw [← Φ.map_comp, ← Φ.map_comp, α.nat_rig]
  nat_ins J R := by
    change Φ.map _ ≫ Φ.map _ = Φ.map _ ≫ Φ.map _
    rw [← Φ.map_comp, ← Φ.map_comp, α.nat_ins]
  nat_fdRig d I U := by
    change Φ.map _ ≫ Φ.map _ = Φ.map _ ≫ Φ.map _
    rw [← Φ.map_comp, ← Φ.map_comp, α.nat_fdRig]

end ops

/-- A square of `F`-values and `H ∘ G`-values, pushed through `Φ`, with abstract functors. -/
lemma sq_comp {𝒜 𝒜' 𝒜'' ℬ 𝒞 : Type*} [Category 𝒜] [Category 𝒜'] [Category 𝒜''] [Category ℬ] [Category 𝒞]
    (F : 𝒜 ⥤ ℬ) (G : 𝒜' ⥤ 𝒜'') (H : 𝒜'' ⥤ ℬ) (Φ : ℬ ⥤ 𝒞) {a b : 𝒜} {a' b' : 𝒜'} (g : a ⟶ b) (g' : a' ⟶ b')
    (u : F.obj a ⟶ H.obj (G.obj a')) (u' : F.obj b ⟶ H.obj (G.obj b')) (h : F.map g ≫ u' = u ≫ H.map (G.map g')) :
    (F ⋙ Φ).map g ≫ Φ.map u' = Φ.map u ≫ (G ⋙ H ⋙ Φ).map g' := by
  change Φ.map (F.map g) ≫ Φ.map u' = Φ.map u ≫ Φ.map (H.map (G.map g'))
  rw [← Φ.map_comp, h, Φ.map_comp]

variable (p : ℕ) [Fact p.Prime]

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p

/-- Completion followed by the universe lift. -/
abbrev compU : SSet.{0} ⥤ SSet.{1} := Cp ⋙ SSet.uliftFunctor.{1, 0}

/-! ### The universe-`1` completed Γ-spaces -/

/-- The vertex of the lifted completed points of the terminal nerve. -/
def eFCU (F : Type) [Field F] : ((E0F F ⋙ compU p).obj (termC CT hTT)).obj (op (SimplexCategory.mk 0)) :=
  ULift.up (eFC p F)

/-- The vertex of the lifted completed analytic singular complex of the terminal nerve. -/
def eAnCU : ((E0an ⋙ compU p).obj (termC CT hTT)).obj (op (SimplexCategory.mk 0)) := ULift.up (eAnC p)

/-- **The completed Γ-space with rigid sections of the `F`-points, in universe `1`.** -/
abbrev rigSObjFCU (F : Type) [Field F] : RigSObj.{1} :=
  ⟨normGraded PZ CT hDT (E0F F ⋙ compU p) hTT (eFCU p F),
    normRigS CT hDT (E0F F ⋙ compU p) hTT (eFCU p F) hRT (basepointFixed_SN ZB) (constSymm_SN ZB)⟩

/-- **The completed analytic Γ-space with rigid sections, in universe `1`.** -/
abbrev rigSObjAnCU : RigSObj.{1} :=
  ⟨normGraded PZ CT hDT (E0an ⋙ compU p) hTT (eAnCU p),
    normRigS CT hDT (E0an ⋙ compU p) hTT (eAnCU p) hRT (basepointFixed_SN ZB) (constSymm_SN ZB)⟩

/-! ### The lifted completed topological Teichmüller arrow -/

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- **The completed topological Teichmüller arrow in universe `1`.** -/
def iotaTopRigSCU : rigSObjFCU p (Fqbar q) ⟶ rigSObjAnCU p :=
  structRigSHom ((iotaTopST E).whiskerRightU (compU p)) hTT (eFCU p (Fqbar q)) (eAnCU p) (constSymm_SN ZB)

theorem iotaTopRigSCU_φ (n : ℕ) (I : Vec n) (S : RS n) :
    (show RigSHom _ _ from iotaTopRigSCU p E).φ n I S =
      (collapseF (I = zv (FinPt.of n))).map (SSet.uliftFunctor.{1, 0}.map
        ((StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p).map
          (teichRigPts E (vecI I) (nz S.carrier) ≫ topNat.app (rigC PZ CT hRT (vecI I) (nz S.carrier))))) :=
  rfl

/-- **For `p ≠ q` the lifted completed topological Teichmüller arrow is an equivalence.** -/
theorem isEquiv_iotaTopRigSCU (hpq : p ≠ q) : RigSObj.IsEquiv (iotaTopRigSCU p E) := fun n I S => by
  rw [iotaTopRigSCU_φ]
  refine StableAdams.ArithmeticFractureSquare.ModP.Et.weq_collapseMap _ _ (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ ?_)
  exact ((StableAdams.ArithmeticFractureSquare.BKModP.bk_completion_mod_p_equivalences₀ p).1 _
    (rigVtx (Fqbar q) (vecI I) (nz S.carrier))
    ((chainQI_iff_homology (ZMod p) _).1 (chainQI_iotaTopSec E p hpq (vecI I) (nz S.carrier)))).2

end StableAdams.ArithmeticFractureSquare.PointNerve
