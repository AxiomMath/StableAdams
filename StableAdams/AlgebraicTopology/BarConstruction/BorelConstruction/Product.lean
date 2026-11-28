module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Map
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.BorelUnitary
import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.ProductHomologyIso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Products of action bars

For continuous right actions `α` of `G` on `X` and `β` of `H` on `Y`, the factorwise action of
`G × H` on `X × Y` (`prodAction`) has action bar `B(G × H, X × Y) ≅ B(G, X) × B(H, Y)`, by the map
induced by the two projections (`prodActMap`, an isomorphism of simplicial sets).  It is natural in
equivariant pairs (`prodActMap_naturality`), so a product of rational homology isomorphisms of
action bars is one (`isIso_homologyMap_actMap_prod`, by the Künneth theorem).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification MonoidalCategory
  CartesianMonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H] [SequentialSpace (G × H)]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [SequentialSpace (X × Y)]

theorem continuous_prodAct {α : ContRightAction X G} {β : ContRightAction Y H}
    (hα : Continuous fun p : X × G => α.act p.1 p.2) (hβ : Continuous fun p : Y × H => β.act p.1 p.2) :
    Continuous fun p : (X × Y) × (G × H) => (α.act p.1.1 p.2.1, β.act p.1.2 p.2.2) :=
  (hα.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
    (hβ.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

/-- The factorwise action of `G × H` on `X × Y`. -/
def prodAction (α : ContRightAction X G) (β : ContRightAction Y H)
    (hα : Continuous fun p : X × G => α.act p.1 p.2) (hβ : Continuous fun p : Y × H => β.act p.1 p.2) :
    ContRightAction (X × Y) (G × H) where
  act p g := (α.act p.1 g.1, β.act p.2 g.2)
  act_one p := Prod.ext (α.act_one _) (β.act_one _)
  act_mul p g h := Prod.ext (α.act_mul _ _ _) (β.act_mul _ _ _)
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction (G × H)).continuous_mul
  continuous_act := (continuous_prodAct hα hβ).comp continuous_kspace_val

variable (α : ContRightAction X G) (β : ContRightAction Y H)
  (hα : Continuous fun p : X × G => α.act p.1 p.2) (hβ : Continuous fun p : Y × H => β.act p.1 p.2)

theorem continuous_prodAction :
    Continuous fun p : (X × Y) × (G × H) => (prodAction α β hα hβ).act p.1 p.2 :=
  continuous_prodAct hα hβ

/-- The first projection `B(G × H, X × Y) ⟶ B(G, X)`. -/
abbrev prodFst : (prodAction α β hα hβ).actionCat.singNerve ⟶ α.actionCat.singNerve :=
  actMap (prodAction α β hα hβ) α Prod.fst continuous_fst (MonoidHom.fst G H) continuous_fst
    (fun _ _ => rfl)

/-- The second projection `B(G × H, X × Y) ⟶ B(H, Y)`. -/
abbrev prodSnd : (prodAction α β hα hβ).actionCat.singNerve ⟶ β.actionCat.singNerve :=
  actMap (prodAction α β hα hβ) β Prod.snd continuous_snd (MonoidHom.snd G H) continuous_snd
    (fun _ _ => rfl)

/-- The comparison `B(G × H, X × Y) ⟶ B(G, X) × B(H, Y)`. -/
def prodActMap : (prodAction α β hα hβ).actionCat.singNerve ⟶
    α.actionCat.singNerve ⊗ β.actionCat.singNerve :=
  lift (prodFst α β hα hβ) (prodSnd α β hα hβ)

theorem prodActMap_app_bijective (m : ℕ) :
    Function.Bijective ((prodActMap α β hα hβ).app (op ⦋m⦌)) := by
  constructor
  · intro a b h
    have h1 : (prodFst α β hα hβ).app _ a = (prodFst α β hα hβ).app _ b := congrArg Prod.fst h
    have h2 : (prodSnd α β hα hβ).app _ a = (prodSnd α β hα hβ).app _ b := congrArg Prod.snd h
    refine action_ext (ContinuousMap.ext fun t => Prod.ext ?_ ?_) (bar_ext fun t => funext fun i =>
      Prod.ext ?_ ?_)
    · exact congrArg (fun e => x0 e t) h1
    · exact congrArg (fun e => x0 e t) h2
    · exact congrArg (fun e => labs G ((bundleProj α).app _ e) t i) h1
    · exact congrArg (fun e => labs H ((bundleProj β).app _ e) t i) h2
  · rintro ⟨e₁, e₂⟩
    obtain ⟨b, hb⟩ := (prodBarMap_app_bijective (G := G) (H := H) (op ⦋m⦌)).2
      ((bundleProj α).app _ e₁, (bundleProj β).app _ e₂)
    have hb1 : (singBarMap (MonoidHom.fst G H) continuous_fst).app _ b = (bundleProj α).app _ e₁ :=
      congrArg Prod.fst hb
    have hb2 : (singBarMap (MonoidHom.snd G H) continuous_snd).app _ b = (bundleProj β).app _ e₂ :=
      congrArg Prod.snd hb
    let x : C(Simp m, X × Y) := ⟨fun t => (x0 e₁ t, x0 e₂ t),
      (x0 e₁).continuous.prodMk (x0 e₂).continuous⟩
    refine ⟨mkE (α := prodAction α β hα hβ) x b, Prod.ext ?_ ?_⟩
    · refine action_ext (ContinuousMap.ext fun t => ?_) (bar_ext fun t => ?_)
      · change (x0 (mkE (α := prodAction α β hα hβ) x b) t).1 = _
        rw [x0_mkE]; rfl
      · change (fun i => (labs (G × H) ((bundleProj _).app _ (mkE (α := prodAction α β hα hβ) x b))
          t i).1) = _
        rw [bundleProj_mkE, ← hb1]
        rfl
    · refine action_ext (ContinuousMap.ext fun t => ?_) (bar_ext fun t => ?_)
      · change (x0 (mkE (α := prodAction α β hα hβ) x b) t).2 = _
        rw [x0_mkE]; rfl
      · change (fun i => (labs (G × H) ((bundleProj _).app _ (mkE (α := prodAction α β hα hβ) x b))
          t i).2) = _
        rw [bundleProj_mkE, ← hb2]
        rfl

instance : IsIso (prodActMap α β hα hβ) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  induction Δ using Opposite.rec with | op Δ =>
  obtain ⟨m⟩ := Δ
  exact (isIso_iff_bijective _).2 (prodActMap_app_bijective α β hα hβ m)

/-- **`B(G × H, X × Y) ≅ B(G, X) × B(H, Y)`.** -/
def prodActIso : (prodAction α β hα hβ).actionCat.singNerve ≅
    α.actionCat.singNerve ⊗ β.actionCat.singNerve :=
  asIso (prodActMap α β hα hβ)

section Naturality

variable {G' H' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [SequentialSpace G']
  [T2Space G'] [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [SequentialSpace H']
  [T2Space H'] [SequentialSpace (G' × H')]
  {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] [T2Space X'] [T2Space Y']
  [SequentialSpace (X' × Y')]
  (α' : ContRightAction X' G') (β' : ContRightAction Y' H')
  (hα' : Continuous fun p : X' × G' => α'.act p.1 p.2)
  (hβ' : Continuous fun p : Y' × H' => β'.act p.1 p.2)
  (f₁ : X → X') (hf₁ : Continuous f₁) (φ₁ : G →* G') (hφ₁ : Continuous φ₁)
  (h₁ : ∀ x g, f₁ (α.act x g) = α'.act (f₁ x) (φ₁ g))
  (f₂ : Y → Y') (hf₂ : Continuous f₂) (φ₂ : H →* H') (hφ₂ : Continuous φ₂)
  (h₂ : ∀ y g, f₂ (β.act y g) = β'.act (f₂ y) (φ₂ g))

/-- The product of two equivariant pairs. -/
abbrev prodActMapOf : (prodAction α β hα hβ).actionCat.singNerve ⟶
    (prodAction α' β' hα' hβ').actionCat.singNerve :=
  actMap (prodAction α β hα hβ) (prodAction α' β' hα' hβ') (Prod.map f₁ f₂) (hf₁.prodMap hf₂)
    (φ₁.prodMap φ₂) (hφ₁.prodMap hφ₂) (fun p g => Prod.ext (h₁ _ _) (h₂ _ _))

/-- **Naturality of the product decomposition.** -/
theorem prodActMap_naturality :
    prodActMapOf α β hα hβ α' β' hα' hβ' f₁ hf₁ φ₁ hφ₁ h₁ f₂ hf₂ φ₂ hφ₂ h₂ ≫
        prodActMap α' β' hα' hβ' =
      prodActMap α β hα hβ ≫ (actMap α α' f₁ hf₁ φ₁ hφ₁ h₁ ⊗ₘ actMap β β' f₂ hf₂ φ₂ hφ₂ h₂) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, tensorHom_fst, prodActMap, prodActMap, lift_fst,
      lift_fst_assoc]
    exact actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · rw [Category.assoc, Category.assoc, tensorHom_snd, prodActMap, prodActMap, lift_snd,
      lift_snd_assoc]
    exact actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- **Products of rational comparisons of action bars.** -/
theorem isIso_homologyMap_actMap_prod
    (hc₁ : ∀ p, IsIso (SSet.homologyMap (actMap α α' f₁ hf₁ φ₁ hφ₁ h₁) ratCoeff p))
    (hc₂ : ∀ q, IsIso (SSet.homologyMap (actMap β β' f₂ hf₂ φ₂ hφ₂ h₂) ratCoeff q)) (N : ℕ) :
    IsIso (SSet.homologyMap
      (prodActMapOf α β hα hβ α' β' hα' hβ' f₁ hf₁ φ₁ hφ₁ h₁ f₂ hf₂ φ₂ hφ₂ h₂) ratCoeff N) := by
  have hT := isIso_ratHomologyMap_tensor _ _ hc₁ hc₂ N
  have hsq := congrArg (fun φ => SSet.homologyMap φ ratCoeff N)
    (prodActMap_naturality α β hα hβ α' β' hα' hβ' f₁ hf₁ φ₁ hφ₁ h₁ f₂ hf₂ φ₂ hφ₂ h₂)
  simp only [SSet.homologyMap_comp] at hsq
  have : IsIso (SSet.homologyMap
      (prodActMapOf α β hα hβ α' β' hα' hβ' f₁ hf₁ φ₁ hφ₁ h₁ f₂ hf₂ φ₂ hφ₂ h₂) ratCoeff N ≫
        SSet.homologyMap (prodActMap α' β' hα' hβ') ratCoeff N) := by
    rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_right _ (SSet.homologyMap (prodActMap α' β' hα' hβ') ratCoeff N)

end Naturality

end StableAdams.ConnectiveComplexKTheory
