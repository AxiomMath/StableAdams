module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.ModelLadder
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.BasepointSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.TopologicalSource
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RealizationRow
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.TopologicalPLocalization
import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vertex-free fracture-square equivalences, and the fracture square of `kapAn` with no vertex premise

* `weq_ratCompletion`: the Bousfield–Kan rational completion preserves every weak equivalence (a simplicial set
  without vertices is initial, and a weak equivalence out of it is an isomorphism);
* `isEquiv_afsHom_of_isEquiv`: a square with equivalence verticals induces an equivalence of fracture squares, with
  no vertex hypotheses;
* `normSecVtx`: the basepoint vertex of every normalized rigid section (the row vertex pushed along
  the basepoint section of the rigid nerve); `topENVtx`: a vertex of every section of the
  topological `𝓝(𝒟¹)` row;
* **`fracture_square_pLocTop_noVtx`**: the zigzag of equivalences
  `afsObj(kapAn) ~ … ~ afsObj(κ₂) ~ componentwisePLocalization(GL^{top})`, without any vertex
  premise;
* `weaklyEquivalent_afsKapAn_plTop`: hence `afsObj(kapAn)` is weakly equivalent to
  `componentwisePLocalization(GL^{top})` as Γ-spaces with rigid sections.
-/

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

/-- A simplicial set with no vertex has no simplices. -/
theorem isEmpty_obj_of_noVtx (X : SSet.{u}) (h : IsEmpty (X _⦋0⦌)) (k : SimplexCategoryᵒᵖ) : IsEmpty (X.obj k) :=
  ⟨fun x => h.false (X.map (SimplexCategory.const ⦋0⦌ k.unop 0).op x)⟩

/-- A simplicial set with no vertex is initial. -/
def isInitial_of_noVtx (X : SSet.{u}) (h : IsEmpty (X _⦋0⦌)) : IsInitial X :=
  IsInitial.ofUniqueHom
    (fun _ => { app := fun k => TypeCat.ofHom fun x => ((isEmpty_obj_of_noVtx X h k).false x).elim
                naturality := fun k _ _ => ConcreteCategory.hom_ext _ _ fun x =>
                  ((isEmpty_obj_of_noVtx X h k).false x).elim })
    (fun _ _ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
      ((isEmpty_obj_of_noVtx X h k).false x).elim))

theorem isEmpty_toTop_of_noVtx (X : SSet.{u}) (h : IsEmpty (X _⦋0⦌)) : IsEmpty (SSet.toTop.obj X) := by
  have hI := (isInitial_of_noVtx X h).isInitialObj SSet.toTop
  exact ⟨fun t => ((hI.to (TopCat.of PEmpty)) t).elim⟩

/-- **A weak equivalence out of a simplicial set without vertices is an isomorphism.** -/
theorem isIso_of_weq_noVtx {X Y : SSet.{u}} (f : X ⟶ Y) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f)
    (h : IsEmpty (X _⦋0⦌)) : IsIso f := by
  have hY : IsEmpty (Y _⦋0⦌) := by
    refine ⟨fun y => ?_⟩
    let py : SSet.toTop.obj Y := SSet.toTop.map (SSet.yonedaEquiv.symm y) (Classical.arbitrary _)
    obtain ⟨c, -⟩ := hf.1.2 (ZerothHomotopy.mk py)
    obtain ⟨x, -⟩ := Quotient.exists_rep c
    exact (isEmpty_toTop_of_noVtx X h).false x
  let hX := isInitial_of_noVtx X h
  let hY' := isInitial_of_noVtx Y hY
  exact ⟨hY'.to X, hX.hom_ext _ _, hY'.hom_ext _ _⟩

/-- **The Bousfield–Kan rational completion preserves every weak equivalence** (no base point needed: a section
without vertices is empty and the map is an isomorphism). -/
theorem weq_ratCompletion {X Y : SSet.{u}} (f : X ⟶ Y) (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.ArithmeticFractureSquare.BKRational.ratCompletionFunctor.map f) := by
  by_cases hx : Nonempty (X _⦋0⦌)
  · exact (StableAdams.ArithmeticFractureSquare.BKRational.rat_completion_map_isWeakEquivalence f hx.some
      (StableAdams.ArithmeticFractureSquare.BKCompleteness.isRatHomologyEquiv_of_isWeakEquivalence f hf)).2
  · have : IsIso f := isIso_of_weq_noVtx f hf (not_nonempty_iff.1 hx)
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

section Afs

open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.BKRational

variable {A B A' B' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B') (sq : a ≫ κ' = κ ≫ b)

/-- **A commuting square of arrows whose two vertical maps are equivalences induces an equivalence of fracture
squares**, with no vertex or connectivity hypothesis. -/
theorem isEquiv_afsHom_of_isEquiv (ha : RigSObj.IsEquiv a) (hb : RigSObj.IsEquiv b) :
    RigSObj.IsEquiv (afsHom a b sq) := by
  refine isEquiv_afsHom_of _ _ _ fun n J S => ?_
  have h3 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((show RigSHom B.X B'.X from b).φ n J S) := hb n J S
  exact StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
    (isCubicalWeakEquivalence_hoPbMap _ _ _
      ((ratArrowCospanHom (PsiMap a) (PsiMap b) (psi_sq sq)).h1_app (RigC.mk ⟨n, J, S⟩))
      ((ratArrowCospanHom (PsiMap a) (PsiMap b) (psi_sq sq)).h2_app (RigC.mk ⟨n, J, S⟩))
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
        (weq_ratCompletion _ (ha n J S)))
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
        (weq_ratCompletion _ h3))
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence h3))

end Afs

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

section NormVtx

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B))
  (hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)) (E0 : C.FullSubcategory ⥤ SSet.{1})
  (hT : C ptSimp) (e : (E0.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S)) (hpt : P.BasepointFixed)
  (hcs : ConstSymm P)

/-- **The basepoint vertex of a normalized rigid section**: the row vertex `e` pushed along the basepoint section
`pt ⟶ D_I^S` of the rigid nerve. -/
def normSecVtx (n : ℕ) (I : Vec n) (S : RS n) : ((normSec C E0 @hR hpt n I).obj S) _⦋0⦌ :=
  Quot.mk _ ((E0.map (ObjectProperty.homMk (rigSec P (vecI I) (nz S.carrier)) :
    termC C hT ⟶ StableAdams.AlgebraicPermutativeCategories.FullDomain.rigC P C @hR (vecI I) (nz S.carrier))).app _ e)

end NormVtx

open Opposite StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

/-- **Every section of the topological `𝓝(𝒟¹)` row has a vertex.** -/
def topENVtx (eT₁ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) (S : RS n) :
    (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n I).obj S) _⦋0⦌ :=
  normSecVtx lftC (singularAnalyticRealization (𝟭 SSet.{0})) lft_hT eT₁ (lft_hR _ goodFactors_EN) (basepointFixed_EN specC) n I S

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

variable (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN) (hαG : AlphaWeak p _ goodFactors_DGL)
  (hpq : p ≠ q)

  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))

include hz hαS hαE hαG hpq hzR in
/-- **The actual fracture square of the paper's topological `κ` is identified with the componentwise
`p`-localization of `GL^{top}`**, with no vertex premise: every rung of the strict rigid ladder and the remaining steps
induce equivalences of Γ-spaces with rigid sections. Explicit externals: `p ≠ q`, `ZWeak` of the
étale functor (`hz`), `AlphaWeak` SN/EN/DGL, `ZWeak (singularAnalyticRealization 𝟭)`, `hzR`. -/
theorem fracture_square_pLocTop_noVtx (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0}))) :
    RigSObj.IsEquiv (afsHom (ladSEt p E eP eS₁ eS e₁ eE) _
      (hatModelF_kap p E _ eS₁ eS eS₃ e₁ eE e₃ _ _ (gS_alpha p E eP eS eE))) ∧
    RigSObj.IsEquiv (afsHom (ladSH p E eP eS₁ eS v eH₁ eH) _
      (hatModelF_kap p E _ eS₁ eS eS₃ eH₁ eH eH₃ _ _ rfl)) ∧
    RigSObj.IsEquiv (afsHom (ladLH p E eP eS v eH₁ eH eL₁ eL) _
      (hatModelF_kap p E _ eL₁ eL eL₃ eH₁ eH eH₃ _ _ (gL_tgt p E eP eS v eH eL))) ∧
    RigSObj.IsEquiv (afsHom (ladLR p E eP eL₁ eL eR₁ eR) _
      (hatModelF_kap p E _ eL₁ eL eL₃ eR₁ eR eR₃ _ _ (gL_real p E eP eL eR))) ∧
    RigSObj.IsEquiv (afsHom (ladCancel p E eL eR₁ eR) _ (ladCancel_kap p E eL eR₁ eR eR₃)) ∧
    RigSObj.IsEquiv (afsHom (ladSrc p eL eR₁ eR) _ (ladSrc_kap p eL eR₁ eR eR₃)) ∧
    RigSObj.IsEquiv (afsHom (ladZig2 p eL eR₁ eR e0 eT) _ (ladZig2_kap p eL eR₁ eR eR₃ e0 eT)) ∧
    RigSObj.IsEquiv (afsSrcTop p eT eT₁ eT₃ eR₁ eR eR₃) ∧
    RigSObj.IsEquiv (pLocHomTop p eT₁ eT₃ eR₃) :=
  ⟨isEquiv_afsHom_of_isEquiv _ _ _
    (isEquiv_hatModelF _ _ _ _ _ _ _ _ _ _ (isEquiv_zSet p hz hαS hαE eS₁ eS e₁ eE) (isEquiv_rigZ hz e₁ eE))
    (fun n I S => weq_alphaGL p eS₃ e₃ hαG n I S),
   isEquiv_afsHom_of_isEquiv _ _ _
    (isEquiv_hatModelF _ _ _ _ _ _ _ _ _ _ (isEquiv_zSet p hz hαS hαE eS₁ eS e₁ eE)
      (isEquiv_zTop p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH))
    (fun n I S => weq_rowBetaE p goodFactors_DGL _ _ v eS₃ eH₃ n I S),
   isEquiv_afsHom_of_isEquiv _ _ _
    (isEquiv_hatModelF _ _ _ _ _ _ _ _ _ _ (isEquiv_zL p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH eL₁ eL)
      (isEquiv_zTop p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH))
    (fun n I S => weq_tgtGL p eH₃ eL₃ n I S),
   isEquiv_afsHom_of_isEquiv _ _ _
    (isEquiv_hatModelF _ _ _ _ _ _ _ _ _ _ (isEquiv_zL p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH eL₁ eL)
      (isEquiv_zR p hz hαS hαE v eS₁ eS e₁ eE eH₁ eH eL₁ eL eR₁ eR))
    (fun n I S => weq_realN_GL p eL₃ eR₃ n I S),
   isEquiv_afsHom_of_isEquiv _ _ _ (isEquiv_ladCancel p E eL eR₁ eR hpq hzR)
    (fun _ _ _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _),
   isEquiv_afsHom_of_isEquiv _ _ _ (isEquiv_ladSrc p eL eR₁ eR hzR)
    (fun _ _ _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _),
   isEquiv_afsHom_of_isEquiv _ _ _ (isEquiv_ladZig2 p eL eR₁ eR e0 eT hzR)
    (fun _ _ _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _),
   isEquiv_afsHom_of_isEquiv _ _ _ (isEquiv_srcRow (unitTop p) eT eT₁ eR₁ eR hzT hzR)
    (fun _ _ _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _),
   (PLoc.adams_pLocalizationTop_final p eT eT₁ eT₃ eR₁ eR eR₃ hzT hzR (topENVtx eT₁)).2.2⟩

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₃ e0 eT hz hαS hαE hαG hpq hzR in
/-- **The fracture square of the paper's topological `κ` is weakly equivalent to the componentwise
`p`-localization of `GL^{top}`** as Γ-spaces with rigid sections (the actual zigzag of
`fracture_square_pLocTop_noVtx`). -/
theorem weaklyEquivalent_afsKapAn_plTop (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0}))) :
    RigSObj.WeaklyEquivalent (afsObj (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p E eP eS eE e₁ e₃))
      (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := fracture_square_pLocTop_noVtx p E eP eS₁ eS eS₃ e₁ eE e₃ v
    eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, h1⟩)) <| .trans _ _ _ (.rel _ _ ⟨_, h2⟩) <|
    .trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, h3⟩)) <| .trans _ _ _ (.rel _ _ ⟨_, h4⟩) <|
    .trans _ _ _ (.rel _ _ ⟨_, h5⟩) <| .trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, h6⟩)) <|
    .trans _ _ _ (.rel _ _ ⟨_, h7⟩) <| .trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, h8⟩)) (.rel _ _ ⟨_, h9⟩)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
