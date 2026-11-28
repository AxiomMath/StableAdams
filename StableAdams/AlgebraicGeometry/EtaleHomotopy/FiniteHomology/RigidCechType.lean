module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.FiniteHomology.QuasiCompactCechNerve
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.FiniteHomology.ProFiniteDimensional
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLeg
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.HomotopyLimitCriterion
public import StableAdams.AlgebraicGeometry.Analytification.ResidueFieldEmbedding
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ResolutionStageLinear
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ReductionToRho
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.FiniteHomology.Diagonal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.Empty
public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.H0Surjective
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.AugmentationKernelHomology
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.FiniteHomology.Transfer
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.StageInduction
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.SimplicialRefinement
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pro-finite-dimensional homology of the rigid Čech and hypercover types

Let `X` be a simplicial scheme with quasi-compact locally Noetherian terms whose residue fields
embed into the separably closed field `Ω`, and `k` a finite field.

* `rcBis X`: the bisimplicial diagram `S ↦ ((m, q) ↦ π₀ Čech_q(U_m(S) ⟶ X_m))` on simplicial rigid
  covers; `rcIso X : rigidCechType Ω X ≅ rcBis X ⋙ diagF`; its columns are the `π₀`-Čech nerves of
  the degreewise covers.
* **`proFinDim_rcBis_col`**: every column is pro-finite-dimensional in every degree: refine the
  degree-`p` cover with finite images (`exists_refinement_cech_finite`), then intersect with the
  simplicial rigid cover `ofDegree` generated in that degree.
* **`proFinDim_rigidCechType`**, **`proFinDim_retS`**: the diagonal, through
  `proFinDim_diag_of_columns`, and its restriction to the poset model.

Actual (`X` over `Spec ℂ` with locally finite type, quasi-compact AF terms):

* **`proFinDim_retS_AF`**, **`proFinDim_hyperType_AF`**: `ProFinDim (ZMod p)` of the rigid Čech type
  and of the hypercover type `hyperType`, in every degree, with no finiteness premise;
* **`rhoShC_alphaC_of_artin_finT_AF`**: Theorem 8.4's completed `ρ` and `α` from
  `ArtinComparisonHyp` and the finiteness of `H_*(singX)` alone, unpointed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
  HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.AlgebraicPermutativeCategories

section generic

variable {k : Type} [Field k] {J : Type*} [Category J]

/-- **`ProFinDim` is invariant under natural isomorphism.** -/
theorem proFinDim_of_iso {F G : J ⥤ SSet.{0}} (e : F ≅ G) (n : ℕ) (h : ProFinDim k G n) :
    ProFinDim k F n := by
  intro j
  obtain ⟨j', f, hf⟩ := h j
  refine ⟨j', f, ?_⟩
  have hF : F.map f = e.hom.app j' ≫ G.map f ≫ e.inv.app j := by simp
  have hle : LinearMap.range (HHmap k (F.map f) n) ≤
      (LinearMap.range (HHmap k (G.map f) n)).map (HHmap k (e.inv.app j) n) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨HHmap k (G.map f) n (HHmap k (e.hom.app j') n x), ⟨_, rfl⟩, ?_⟩
    rw [hF, HHmap_comp_apply, HHmap_comp_apply]
  exact Submodule.finiteDimensional_of_le hle

end generic

section rigid

variable {Ω : Type} [Field Ω] (X : SimplicialObject Scheme.{0})

/-- **The bisimplicial rigid Čech diagram.** -/
noncomputable def rcBis : SimplicialRigidCover Ω X ⥤ Diag.Bis :=
  SimplicialRigidCover.arrowsFunctor ⋙ (Functor.whiskeringRight _ _ _).obj
    (SimplicialObject.cechNerve ⋙ (SimplicialObject.whiskering _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0)

/-- **The rigid Čech type is the diagonal of `rcBis`.** -/
noncomputable def rcIso : SimplicialRigidCover.rigidCechType Ω X ≅ rcBis (Ω := Ω) X ⋙ Diag.diagF :=
  NatIso.ofComponents (fun S => NatIso.ofComponents (fun n => Iso.refl _) (fun {n n'} θ => by
    change StableAdams.AlgebraicPermutativeCategories.pi0.map (((S.arrows ⋙ SimplicialObject.cechNerve).map θ).app n ≫
      ((S.arrows ⋙ SimplicialObject.cechNerve).obj n').map θ) ≫ 𝟙 _ =
        𝟙 _ ≫ (StableAdams.AlgebraicPermutativeCategories.pi0.map (((S.arrows ⋙ SimplicialObject.cechNerve).map θ).app n) ≫
          StableAdams.AlgebraicPermutativeCategories.pi0.map (((S.arrows ⋙ SimplicialObject.cechNerve).obj n').map θ))
    rw [Category.comp_id, Category.id_comp, Functor.map_comp]))
    (fun h => by ext; rfl)

lemma cechPi0Map_comp {Y : Scheme.{0}} {A B C : RigidCover Ω Y} (g : A ⟶ B) (h : B ⟶ C) :
    cechPi0Map (g ≫ h) = cechPi0Map g ≫ cechPi0Map h := by
  have e : (Arrow.homMk (RigidCover.totalHom (g ≫ h)) (𝟙 Y) (by simp) :
      Arrow.mk A.totalMap ⟶ Arrow.mk C.totalMap) =
      Arrow.homMk (f := Arrow.mk A.totalMap) (g := Arrow.mk B.totalMap)
          (RigidCover.totalHom g) (𝟙 Y) (by simp) ≫
        Arrow.homMk (f := Arrow.mk B.totalMap) (g := Arrow.mk C.totalMap)
          (RigidCover.totalHom h) (𝟙 Y) (by simp) := by
    ext <;> simp
  change ((SimplicialObject.whiskering _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0).map
    (SimplicialObject.cechNerve.map _) = _
  rw [e, Functor.map_comp, Functor.map_comp]
  rfl

variable [∀ n, IsLocallyNoetherian (X.obj (op n))] [IsSepClosed Ω]
  (hC : ∀ q : ℕ, CompactSpace (X.obj (op ⦋q⦌)))
  (hres : ∀ (q : ℕ) (z : X.obj (op ⦋q⦌)),
    Nonempty ((X.obj (op ⦋q⦌)).residueField z ⟶ CommRingCat.of Ω))

include hC hres in
/-- **Every column of `rcBis` is pro-finite-dimensional.** -/
theorem proFinDim_rcBis_col {k : Type} [Field k] [Finite k] (p q : ℕ) :
    ProFinDim k (rcBis (Ω := Ω) X ⋙ Diag.colF p) q := by
  intro S
  have := hC p
  obtain ⟨A', h', hfin⟩ := exists_refinement_cech_finite (hres p) (k := k) (S.cover ⦋p⦌)
  obtain ⟨g⟩ := StableAdams.EtaleHomotopyType.SimplicialRigidCover.ofDegree_cover_refines A'
  let f := SimplicialRigidCover.interFst S (StableAdams.EtaleHomotopyType.SimplicialRigidCover.ofDegree A')
  refine ⟨_, f, ?_⟩
  have e : f.app ⦋p⦌ = (SimplicialRigidCover.interSnd S
      (StableAdams.EtaleHomotopyType.SimplicialRigidCover.ofDegree A')).app ⦋p⦌ ≫ g ≫ h' := Subsingleton.elim _ _
  change FiniteDimensional k (LinearMap.range (HHmap k (cechPi0Map (f.app ⦋p⦌)) q))
  rw [e, ← Category.assoc, cechPi0Map_comp]
  have := hfin q
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (HHmap k (cechPi0Map h') q)) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (HHmap_comp_apply _ _ _ _).symm⟩

include hC hres in
/-- **The rigid Čech type is pro-finite-dimensional.** -/
theorem proFinDim_rigidCechType {k : Type} [Field k] [Finite k] (n : ℕ) :
    ProFinDim k (SimplicialRigidCover.rigidCechType Ω X) n :=
  proFinDim_of_iso (rcIso X) n
    (proFinDim_diag_of_columns (fun p q => proFinDim_rcBis_col X hC hres p q) n)

include hC hres in
/-- **The rigid Čech type on the poset model is pro-finite-dimensional.** -/
theorem proFinDim_retS {k : Type} [Field k] [Finite k] (n : ℕ) :
    ProFinDim k (retS Ω X) n := by
  refine proFinDim_restrict n (fromSkeleton _) _ (fun a T f => ?_)
    (proFinDim_rigidCechType X hC hres n)
  exact ⟨toSkeleton T, (fromSkeleton _).preimage ((fromSkeletonToSkeletonIso T).hom ≫ f),
    ⟨(fromSkeletonToSkeletonIso T).hom⟩⟩

end rigid

section actual

open AnalyticMiddle Generality LiftOver SimplicialZigzag StableAdams.ArithmeticFractureSquare.Totalization HoLim
  ConstCoh Completion

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
  (hC : ∀ q : ℕ, CompactSpace ((Xs X).obj (op ⦋q⦌)))
  (hA : ∀ (q : ℕ) (s : Finset ((Xs X).obj (op ⦋q⦌))),
    ∃ U : ((Xs X).obj (op ⦋q⦌)).Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U)
  (p : ℕ) [Fact p.Prime]

include hL hC in
/-- **The rigid Čech type of a quasi-compact locally finite type simplicial `ℂ`-scheme is
pro-finite-dimensional** with `𝔽_p` coefficients, in every degree. -/
theorem proFinDim_retS_AF (n : ℕ) :
    letI := isLocallyNoetherian_of_lft X hL
    ProFinDim (ZMod p) (retS ℂ (Xs X)) n := by
  let := isLocallyNoetherian_of_lft X hL
  exact proFinDim_retS (Xs X) hC (fun q => by have := hL q; exact hres_of_lft (X.obj (op ⦋q⦌))) n

include hL hC hA in
/-- **The hypercover type is pro-finite-dimensional**, quasi-compact AF terms, every degree. -/
theorem proFinDim_hyperType_AF (n : ℕ) :
    letI := isLocallyNoetherian_of_lft X hL
    ProFinDim (ZMod p) (SimplicialRigidHypercover.hyperType ℂ (Xs X)) n :=
  proFinDim_hyperType_of_cech X hL hC hA p n
    (proFinDim_G₀_retS_of_PS X hL p n (proFinDim_retS_AF X hL hC p n))

include hL hC hA in
/-- **The literal completed `ρ` goal**, unpointed, quasi-compact AF terms, from `ArtinComparisonHyp`
and the finiteness of `H_*(singX)`. -/
theorem rhoGoal_of_artin_finT_AF
    (hArt : letI := isLocallyNoetherian_of_lft X hL; ∀ n, ArtinComparisonHyp (ZMod p) X n)
    (hT : ∀ n, FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor X) n)) :
    letI := isLocallyNoetherian_of_lft X hL
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (analyticρh ℂ X) (completionFunctor₀ p))) := by
  let := isLocallyNoetherian_of_lft X hL
  by_cases hne : Nonempty (X.obj (op ⦋0⦌)).left
  · have := hL 0
    obtain ⟨x₀, hx₀⟩ := exists_complexPoint (X.obj (op ⦋0⦌))
    exact rhoGoal_of_artin_finT_proFinDim X hL p x₀ hx₀ hArt hT
      (fun n => proFinDim_hyperType_AF X hL hC hA p n)
  · exact rhoGoal_of_empty X p (not_nonempty_iff.1 hne)

include hL hC hA in
/-- **The literal completed `compMid` goal**, unpointed, quasi-compact AF terms, from
`ArtinComparisonHyp` and the finiteness of `H_*(singX)`. -/
theorem compMidGoal_of_artin_finT_AF
    (hArt : letI := isLocallyNoetherian_of_lft X hL; ∀ n, ArtinComparisonHyp (ZMod p) X n)
    (hT : ∀ n, FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor X) n)) :
    letI := isLocallyNoetherian_of_lft X hL
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (compMid X) (completionFunctor₀ p))) := by
  let := isLocallyNoetherian_of_lft X hL
  by_cases hne : Nonempty (X.obj (op ⦋0⦌)).left
  · have := hL 0
    obtain ⟨x₀, hx₀⟩ := exists_complexPoint (X.obj (op ⦋0⦌))
    have hτ := isIso_natMap_τPro_AF X hL hC hA
    have hρ := fun n => rho_hPro_of_artin_finT_proFinDim X hL p n (hArt n) (hT n)
      (proFinDim_hyperType_AF X hL hC hA p n)
    refine compMidGoal_of_stageProIso X hL p x₀ hx₀ (kStage_proIso_of_zero (k := ZMod p)
      (muCoh X x₀ hx₀) (compMidCoh X x₀ hx₀) (compMid X) (fun _ => rfl) fun n => ?_)
    have h := compMid_hPro_of_rhoUniform_natIso X hL p n (hρ n) hτ
    exact ⟨proKerZero_kStage_zero _ n h.1, proCokerZero_kStage_zero _ n h.2⟩
  · exact compMidGoal_of_empty X p (not_nonempty_iff.1 hne)

include hL hC hA in
/-- **Theorem 8.4: completed `ρ` and `α`**, unpointed, quasi-compact AF terms, from
`ArtinComparisonHyp` and the finiteness of `H_*(singX)` alone. -/
theorem rhoShC_alphaC_of_artin_finT_AF
    (hArt : letI := isLocallyNoetherian_of_lft X hL; ∀ n, ArtinComparisonHyp (ZMod p) X n)
    (hT : ∀ n, FiniteDimensional (ZMod p) (HH (ZMod p) (singX ptFunctor X) n)) :
    letI := isLocallyNoetherian_of_lft X hL
    SSetW.IsWeakEquivalence (rhoShC X (completionFunctor₀ p)) ∧
      SSetW.IsWeakEquivalence (SimplicialRigidCover.alphaC ℂ (completionFunctor₀ p) X) := by
  let := isLocallyNoetherian_of_lft X hL
  exact ⟨rhoShC_isWeak_of_rhoGoal X p (rhoGoal_of_artin_finT_AF X hL hC hA p hArt hT),
    alphaC_isWeak_of_compMidGoal X p (compMidGoal_of_artin_finT_AF X hL hC hA p hArt hT)⟩

end actual

end HolimTot

end StableAdams.EtaleHomotopyType
