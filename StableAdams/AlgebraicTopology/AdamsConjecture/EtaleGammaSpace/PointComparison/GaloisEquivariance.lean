module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.PointComparison.GammaMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.IntegralForm

@[expose] public section

/-!
# Galois equivariance of the prescribed `η` through an integral form

* `gPts π ρ g hg`: for a **semilinear** endomorphism `g` of a simplicial scheme over `Spec ℂ`
  (`g ≫ π = π ≫ Spec ρ`), the induced action on `ℂ`-points, `s ↦ Spec ρ⁻¹ ≫ s ≫ g` (the
  `pointAct` convention); natural for maps commuting with the symmetries (`gPts_natural`);
* `eta_conj_of_intertwine`: if `g` corresponds under an identification `e : X ≅ X_ℤ × Spec ℂ` over
  `Spec ℂ` to `galAct ρ`, then `η ≫ (pre (specH ρ⁻¹) ≫ (ét_C g)_*) = C(gPts g) ≫ η` — from
  the strict `eta_galois`, `eta_natural` and `conj_intertwine`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory MonoidalClosed StableAdams.GammaSpaceHomotopyTheory

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open StableAdams.EtaleHomotopyType PointsToEtaleType GradedPermCat

/-! ### The semilinear point action -/

section points

variable {X : SimplicialObject Scheme.{0}} (π : X ⟶ (SimplicialObject.const Scheme.{0}).obj (Spec (.of ℂ)))
  (ρ : Gal ℂ)

/-- **The action of a semilinear symmetry on `ℂ`-points**: `s ↦ Spec ρ⁻¹ ≫ s ≫ g`. -/
noncomputable def gPts (g : X ⟶ X) (hg : g ≫ π = π ≫ (Functor.const SimplexCategoryᵒᵖ).map (galSpec ρ)) :
    StableAdams.EtaleHomotopyType.complexPoints ℂ X π ⟶ StableAdams.EtaleHomotopyType.complexPoints ℂ X π where
  app n := TypeCat.ofHom fun s => ⟨galSpec ρ⁻¹ ≫ s.1 ≫ g.app n, by
    have h := congrArg (fun φ => NatTrans.app φ n) hg
    simp only [NatTrans.comp_app] at h
    rw [Category.assoc, Category.assoc, h, ← Category.assoc s.1, s.2, Category.id_comp]
    exact galSpec_inv_comp ρ⟩
  naturality _ _ α := by
    ext s
    exact Subtype.ext (by
      change galSpec ρ⁻¹ ≫ (s.1 ≫ X.map α) ≫ g.app _ = (galSpec ρ⁻¹ ≫ s.1 ≫ g.app _) ≫ X.map α
      simp only [Category.assoc, g.naturality])

lemma gPts_val (g : X ⟶ X) (hg) {n : SimplexCategoryᵒᵖ} (s : (StableAdams.EtaleHomotopyType.complexPoints ℂ X π).obj n) :
    ((gPts π ρ g hg).app n s).1 = galSpec ρ⁻¹ ≫ s.1 ≫ g.app n := rfl

/-- The point action is natural for maps commuting with the symmetries. -/
lemma gPts_natural {Y : SimplicialObject Scheme.{0}} {πY : Y ⟶ (SimplicialObject.const Scheme.{0}).obj (Spec (.of ℂ))}
    (g : X ⟶ X) (hg) (g' : Y ⟶ Y) (hg') (f : X ⟶ Y) (hf : f ≫ πY = π) (hfg : f ≫ g' = g ≫ f) :
    pointsMap f hf ≫ gPts πY ρ g' hg' = gPts π ρ g hg ≫ pointsMap f hf := by
  ext n s
  refine Subtype.ext ?_
  change galSpec ρ⁻¹ ≫ (s.1 ≫ f.app n) ≫ g'.app n = (galSpec ρ⁻¹ ≫ s.1 ≫ g.app n) ≫ f.app n
  have h := congrArg (fun φ => NatTrans.app φ n) hfg
  simp only [NatTrans.comp_app] at h
  simp only [Category.assoc, h]

lemma galAct_baseChangeStr (XZ : SimplicialObject Scheme.{0}) :
    galAct XZ ρ ≫ baseChangeStr XZ = baseChangeStr XZ ≫ (Functor.const SimplexCategoryᵒᵖ).map (galSpec ρ) := by
  ext n : 2
  change prod.map (𝟙 _) (galSpec ρ) ≫ prod.snd = prod.snd ≫ galSpec ρ
  rw [prod.map_snd]

/-- Semilinearity follows from an intertwining with `galAct`. -/
lemma semilinear_of_intertwine (XZ : SimplicialObject Scheme.{0}) (e : X ⟶ baseChange ℂ XZ)
    (he : e ≫ baseChangeStr XZ = π) (g : X ⟶ X) (hg : g ≫ e = e ≫ galAct XZ ρ) :
    g ≫ π = π ≫ (Functor.const SimplexCategoryᵒᵖ).map (galSpec ρ) := by
  rw [← he, ← Category.assoc, hg, Category.assoc, galAct_baseChangeStr, Category.assoc]

/-- Under the identification, the point action is `pointAct ρ`. -/
lemma gPts_pointsMap (XZ : SimplicialObject Scheme.{0}) (e : X ⟶ baseChange ℂ XZ)
    (he : e ≫ baseChangeStr XZ = π) (g : X ⟶ X) (hg : g ≫ e = e ≫ galAct XZ ρ) :
    gPts π ρ g (semilinear_of_intertwine π ρ XZ e he g hg) ≫ pointsMap e he =
      pointsMap e he ≫ pointActSSet XZ ρ := by
  ext n s
  refine Subtype.ext ?_
  change (galSpec ρ⁻¹ ≫ s.1 ≫ g.app n) ≫ e.app n = galSpec ρ⁻¹ ≫ (s.1 ≫ e.app n) ≫ (galAct XZ ρ).app n
  have h := congrArg (fun φ => NatTrans.app φ n) hg
  simp only [NatTrans.comp_app] at h
  simp only [Category.assoc, h]

end points

/-! ### Equivariance of `η` through an integral form -/

section intertwine

variable {Ω : Type} [Field Ω] {C : SSet.{0} ⥤ SSet.{0}} (pp : ProductPairing C)
  {X : SimplicialObject Scheme.{0}} (π : X ⟶ (SimplicialObject.const Scheme.{0}).obj (Spec (.of ℂ)))
  [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (X.obj n)]
  (XZ : SimplicialObject Scheme.{0}) [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian ((baseChange ℂ XZ).obj n)]
  (e : X ≅ baseChange ℂ XZ) (he : e.hom ≫ baseChangeStr XZ = π) (ρ : Gal ℂ) (g : X ⟶ X)
  (hg : g ≫ e.hom = e.hom ≫ galAct XZ ρ)

/-- **Equivariance of `η` for a symmetry corresponding to `galAct ρ`.** -/
theorem eta_conj_of_intertwine :
    eta (Ω := Ω) pp X π ≫ ((pre (specH Ω C ρ⁻¹)).app (etC Ω C X) ≫ (ihom (Kt Ω C)).map (etMap C g)) =
      SSet.uliftFunctor.map (C.map (gPts π ρ g (semilinear_of_intertwine π ρ XZ e.hom he g hg))) ≫
        eta (Ω := Ω) pp X π := by
  have hn := eta_natural (Ω := Ω) pp e.hom he
  have key : (eta (Ω := Ω) pp X π ≫ ((pre (specH Ω C ρ⁻¹)).app (etC Ω C X) ≫
        (ihom (Kt Ω C)).map (etMap C g))) ≫ mapEt Ω C e.hom =
      (SSet.uliftFunctor.map (C.map (gPts π ρ g (semilinear_of_intertwine π ρ XZ e.hom he g hg))) ≫
        eta (Ω := Ω) pp X π) ≫ mapEt Ω C e.hom := by
    have hc := conj_intertwine Ω C e.hom g ρ hg
    calc _ = eta (Ω := Ω) pp X π ≫ (((pre (specH Ω C ρ⁻¹)).app (etC Ω C X) ≫ mapEt Ω C g) ≫ mapEt Ω C e.hom) := by
            simp only [Category.assoc]
      _ = (eta (Ω := Ω) pp X π ≫ mapEt Ω C e.hom) ≫ conjH Ω C XZ ρ := by rw [hc, Category.assoc]
      _ = SSet.uliftFunctor.map (C.map (pointsMap e.hom he)) ≫
            (eta (Ω := Ω) pp (baseChange ℂ XZ) (baseChangeStr XZ) ≫ conjH Ω C XZ ρ) := by
            rw [mapEt, hn, Category.assoc]
      _ = SSet.uliftFunctor.map (C.map (pointsMap e.hom he ≫ pointActSSet XZ ρ)) ≫
            eta (Ω := Ω) pp (baseChange ℂ XZ) (baseChangeStr XZ) := by
            rw [eta_galois, Functor.map_comp, Functor.map_comp, Category.assoc]
      _ = _ := by
            rw [← gPts_pointsMap π ρ XZ e.hom he g hg, Functor.map_comp, Functor.map_comp, Category.assoc,
              Category.assoc, mapEt, hn]
  exact (cancel_mono (mapEtIso Ω C e).hom).1 key

end intertwine

variable {P : GradedPermCat (Over specC)} (hP : GoodFactors P) (β : ∀ ρ : Gal ℂ, BCHom (galSpec ρ) P P)

variable {hP β}

variable (hP β)

variable {Ω : Type} [Field Ω] {C : SSet.{0} ⥤ SSet.{0}} (pp : ProductPairing C)

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
