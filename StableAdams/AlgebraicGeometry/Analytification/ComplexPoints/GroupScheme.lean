module

public import StableAdams.Topology.Homotopy.Cofibration.PointHEP
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineSpace
public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.GroupLaw
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Products
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Algebra.MvPolynomial
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic general linear and normalizer groups

The cofibration statement uses that `P(G_n)` is openly embedded in `ℂ^{n×n}`, and that each torus
component of `P(N_n)` is a clopen piece openly embedded in `ℂ^n` (`EuclidPiece`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

universe w

/-! ### Analytic groups of group objects over `ℂ` -/

section group

variable (G : Over SpecC)

/-- Complex points of `G` are the maps from the unit object. -/
noncomputable def ptHomEquiv : Pt G.hom ≃ (𝟙_ (Over SpecC) ⟶ G) where
  toFun x := Over.homMk x.1 x.2
  invFun f := ⟨f.left, Over.w f⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [GrpObj G]

/-- The group of complex points of a group object over `ℂ`. -/
noncomputable instance ptGroup : Group (Pt G.hom) := (ptHomEquiv G).group

/-- Products of points are the point map of the scheme multiplication. -/
lemma pt_mul_eq (x y : Pt G.hom) :
    x * y = Pt.map (prodStr G.hom G.hom) (μ : G ⊗ G ⟶ G).left (Over.w μ) (prodPtInv G.hom G.hom (x, y)) :=
  rfl

/-- Inverses of points are the point map of the scheme inverse. -/
lemma pt_inv_eq (x : Pt G.hom) : x⁻¹ = Pt.map G.hom (ι : G ⟶ G).left (Over.w (ι : G ⟶ G)) x := rfl

lemma ptHomEquiv_mul (x y : Pt G.hom) : ptHomEquiv G (x * y) = ptHomEquiv G x * ptHomEquiv G y :=
  (ptHomEquiv G).apply_symm_apply _

lemma ptHomEquiv_one : ptHomEquiv G 1 = 1 := (ptHomEquiv G).apply_symm_apply _

/-- The analytic points of a group object over
`ℂ` form a topological group. -/
instance ptTopologicalGroup : IsTopologicalGroup (Pt G.hom) where
  continuous_mul := by
    have : (fun p : Pt G.hom × Pt G.hom => p.1 * p.2) =
        Pt.map (prodStr G.hom G.hom) (μ : G ⊗ G ⟶ G).left (Over.w μ) ∘ prodPtInv G.hom G.hom :=
      funext fun _ => rfl
    rw [this]
    exact (continuous_Pt_map _ _ _ _).comp (continuous_prodPtInv _ _)
  continuous_inv := by
    have : (fun x : Pt G.hom => x⁻¹) = Pt.map G.hom (ι : G ⟶ G).left (Over.w (ι : G ⟶ G)) := funext fun _ => rfl
    rw [this]
    exact continuous_Pt_map _ _ _ _

end group

/-! ### Affine coordinates for an arbitrary finite index -/

section coord

variable (σ : Type)

/-- The structure map of `𝔸^σ_ℂ`. -/
noncomputable abbrev affStrIdx : 𝔸(σ; SpecC) ⟶ SpecC := 𝔸(σ; SpecC) ↘ SpecC

/-- Coordinates of a complex point of `ℂ[X_σ]`. -/
noncomputable def coordIdx (x : AffPt (MvPolynomial σ ℂ)) : σ → ℂ := fun r => x (MvPolynomial.X r)

lemma specIso_over_idx :
    (AffineSpace.SpecIso σ (.of ℂ)).inv ≫ affStrIdx σ = specStr (MvPolynomial σ ℂ) := by
  rw [AffineSpace.SpecIso_inv_over, specStr, MvPolynomial.algebraMap_eq]

/-- `P(𝔸^σ_ℂ) ≃ₜ ℂ^σ`. -/
noncomputable def affPtCoordHomeomorphIdx : Pt (affStrIdx σ) ≃ₜ (σ → ℂ) where
  toFun x := coordIdx σ
    ((affPtEquiv _).symm ((Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ)).symm x))
  invFun z := Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ)
    (affPtEquiv _ (MvPolynomial.aeval z))
  left_inv x := by
    have : MvPolynomial.aeval (coordIdx σ
        ((affPtEquiv _).symm ((Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ)).symm x))) =
        (affPtEquiv _).symm ((Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ)).symm x) := by
      apply MvPolynomial.algHom_ext; intro r; simp [coordIdx]
    simp only
    rw [this, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
  right_inv z := by
    funext r
    simp [coordIdx]
  continuous_toFun := by
    have : (fun x => coordIdx σ
        ((affPtEquiv _).symm ((Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ)).symm x))) =
        coordIdx σ ∘ (affPtHomeomorph _).symm ∘
          (Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ)).symm := by
      funext x; simp only [Function.comp, affPtHomeomorph_symm_eq]
    rw [this]
    exact (continuous_pi fun r => AffPt.continuous_apply _).comp
      ((affPtHomeomorph _).symm.continuous.comp
        (Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ)).symm.continuous)
  continuous_invFun := by
    have : (fun z : σ → ℂ => Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ)
        (affPtEquiv _ (MvPolynomial.aeval z))) =
        Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ) ∘ affPtHomeomorph _ ∘
          fun z => MvPolynomial.aeval z := by
      funext z; simp only [Function.comp, affPtHomeomorph_apply]
    rw [this]
    refine (Pt.homeomorphOfIso (AffineSpace.SpecIso σ (.of ℂ)).symm (specIso_over_idx σ)).continuous.comp
      ((affPtHomeomorph _).continuous.comp ?_)
    rw [AffPt.continuous_iff]
    intro p
    simpa [MvPolynomial.coe_aeval_eq_eval] using MvPolynomial.continuous_eval p

end coord

/-! ### `G_n` and `N_n` -/

section units

variable (n : ℕ)

noncomputable instance groupGl : Group (Pt (glStr SpecC n)) := ptGroup (GLn SpecC n)

instance topGroupGl : IsTopologicalGroup (Pt (glStr SpecC n)) := ptTopologicalGroup (GLn SpecC n)

noncomputable instance groupN : Group (Pt (NStr SpecC n)) := ptGroup (NOver SpecC n)

instance topGroupN : IsTopologicalGroup (Pt (NStr SpecC n)) := ptTopologicalGroup (NOver SpecC n)

/-- `P(G_n)` is openly embedded in `ℂ^{n×n}`. -/
noncomputable def glPtEmb : Pt (glStr SpecC n) → (Fin n × Fin n → ℂ) :=
  affPtCoordHomeomorphIdx (Fin n × Fin n) ∘ Pt.incl (affStrIdx (Fin n × Fin n)) (glOpens SpecC n)

lemma isOpenEmbedding_glPtEmb : IsOpenEmbedding (glPtEmb n) :=
  (affPtCoordHomeomorphIdx _).isOpenEmbedding.comp (isOpenEmbedding_incl _ _).1

/-- `P(T_n)` is openly embedded in `ℂ^n`. -/
noncomputable def torPtEmb : Pt (torStr SpecC n) → (Fin n → ℂ) :=
  affPtCoordHomeomorph n ∘ Pt.incl (affStr n) (torOpens SpecC n)

lemma isOpenEmbedding_torPtEmb : IsOpenEmbedding (torPtEmb n) :=
  (affPtCoordHomeomorph n).isOpenEmbedding.comp (isOpenEmbedding_incl _ _).1

/-- `P(N_n) ≃ₜ ∐_σ P(T_n)`. -/
noncomputable def NPtHomeomorph : (Σ _ : Equiv.Perm (Fin n), Pt (torStr SpecC n)) ≃ₜ Pt (NStr SpecC n) :=
  sigmaPtHomeomorph (fun _ : Equiv.Perm (Fin n) => (torOpens SpecC n : Scheme.{0})) (fun _ => torStr SpecC n)

lemma euclidPiece_gl (g : Pt (glStr SpecC n)) : EuclidPiece (Pt (glStr SpecC n)) g :=
  EuclidPiece.of_isOpenEmbedding (isOpenEmbedding_glPtEmb n) g

lemma euclidPiece_N (g : Pt (NStr SpecC n)) : EuclidPiece (Pt (NStr SpecC n)) g := by
  obtain ⟨⟨σ, x⟩, rfl⟩ := (NPtHomeomorph n).surjective g
  exact EuclidPiece.homeomorph _ (EuclidPiece.sigma (EuclidPiece.of_isOpenEmbedding (isOpenEmbedding_torPtEmb n) x))

lemma locallyCompactSpace_sigma {κ : Type} {X : κ → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, LocallyCompactSpace (X i)] : LocallyCompactSpace (Σ i, X i) := by
  refine ⟨fun ⟨i, x⟩ N hN => ?_⟩
  have hN' : Sigma.mk i ⁻¹' N ∈ 𝓝 x := continuous_sigmaMk.continuousAt.preimage_mem_nhds hN
  obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds hN'
  exact ⟨Sigma.mk i '' K, IsOpenEmbedding.sigmaMk.image_mem_nhds.mpr hK, Set.image_subset_iff.mpr hKN,
    hKc.image continuous_sigmaMk⟩

instance t2Space_gl : T2Space (Pt (glStr SpecC n)) := (isOpenEmbedding_glPtEmb n).isEmbedding.t2Space

instance locallyCompactSpace_gl : LocallyCompactSpace (Pt (glStr SpecC n)) :=
  (isOpenEmbedding_glPtEmb n).locallyCompactSpace

instance t2Space_tor : T2Space (Pt (torStr SpecC n)) := (isOpenEmbedding_torPtEmb n).isEmbedding.t2Space

instance locallyCompactSpace_tor : LocallyCompactSpace (Pt (torStr SpecC n)) :=
  (isOpenEmbedding_torPtEmb n).locallyCompactSpace

instance t2Space_N : T2Space (Pt (NStr SpecC n)) := (NPtHomeomorph n).symm.isEmbedding.t2Space

instance locallyCompactSpace_N : LocallyCompactSpace (Pt (NStr SpecC n)) :=
  have := locallyCompactSpace_sigma (X := fun _ : Equiv.Perm (Fin n) => Pt (torStr SpecC n))
  (NPtHomeomorph n).symm.isOpenEmbedding.locallyCompactSpace

/-- Rank zero: `P(G_0)` is a single point. -/
instance subsingleton_gl_zero : Subsingleton (Pt (glStr SpecC 0)) :=
  (isOpenEmbedding_glPtEmb 0).injective.subsingleton

/-- Rank zero: `P(N_0)` is a single point. -/
instance subsingleton_N_zero : Subsingleton (Pt (NStr SpecC 0)) := by
  have : Subsingleton (Pt (torStr SpecC 0)) := (isOpenEmbedding_torPtEmb 0).injective.subsingleton
  have : Subsingleton (Σ _ : Equiv.Perm (Fin 0), Pt (torStr SpecC 0)) :=
    ⟨fun ⟨a, x⟩ ⟨b, y⟩ => by cases Subsingleton.elim a b; cases Subsingleton.elim x y; rfl⟩
  exact (NPtHomeomorph 0).symm.injective.subsingleton

/-- The group of complex points of `G_n` is `GL_n(ℂ)` with matrix multiplication. -/
noncomputable def glPtMulEquiv : Pt (glStr SpecC n) ≃* GL (Fin n) ℂ where
  toEquiv := ((ptHomEquiv (GLn SpecC n)).trans (glEquiv _)).trans
    (Units.mapEquiv (RingEquiv.mapMatrix (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv).toMulEquiv).toEquiv
  map_mul' x y := by
    show (Units.mapEquiv (RingEquiv.mapMatrix (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv).toMulEquiv)
        (glEquiv _ (ptHomEquiv (GLn SpecC n) (x * y))) =
      (Units.mapEquiv (RingEquiv.mapMatrix (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv).toMulEquiv)
        (glEquiv _ (ptHomEquiv (GLn SpecC n) x)) *
      (Units.mapEquiv (RingEquiv.mapMatrix (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv).toMulEquiv)
        (glEquiv _ (ptHomEquiv (GLn SpecC n) y))
    rw [ptHomEquiv_mul, show ptHomEquiv (GLn SpecC n) x * ptHomEquiv (GLn SpecC n) y =
      lift (ptHomEquiv (GLn SpecC n) x) (ptHomEquiv (GLn SpecC n) y) ≫ μ from rfl, glEquiv_mul, map_mul]

end units

/-! ### Main statement -/

/-- For every rank `n`, the analytic groups
`P(G_n)` and `P(N_n)` are Hausdorff locally compact topological groups whose identity (indeed every
point) is a closed cofibration; rank zero is the trivial group; `P(G_n)` is `GL_n(ℂ)` as a group;
finite products of such groups are Hausdorff, locally compact and compactly generated (so the
ordinary and compactly generated product topologies agree) with closed-cofibration units. -/
theorem sphere_analytic_group_units_cofibrant :
    (∀ n : ℕ, IsTopologicalGroup (Pt (glStr SpecC n)) ∧ T2Space (Pt (glStr SpecC n)) ∧
      LocallyCompactSpace (Pt (glStr SpecC n)) ∧ PointHEP.{w} (Pt (glStr SpecC n)) 1 ∧
      Nonempty (Pt (glStr SpecC n) ≃* GL (Fin n) ℂ)) ∧
    (∀ n : ℕ, IsTopologicalGroup (Pt (NStr SpecC n)) ∧ T2Space (Pt (NStr SpecC n)) ∧
      LocallyCompactSpace (Pt (NStr SpecC n)) ∧ PointHEP.{w} (Pt (NStr SpecC n)) 1) ∧
    Subsingleton (Pt (glStr SpecC 0)) ∧ Subsingleton (Pt (NStr SpecC 0)) ∧
    (∀ {k : ℕ} (n : Fin k → ℕ),
      T2Space (∀ i, Pt (glStr SpecC (n i))) ∧ LocallyCompactSpace (∀ i, Pt (glStr SpecC (n i))) ∧
      CompactlyGeneratedSpace (∀ i, Pt (glStr SpecC (n i))) ∧ PointHEP.{w} (∀ i, Pt (glStr SpecC (n i))) 1) ∧
    (∀ {k : ℕ} (n : Fin k → ℕ),
      T2Space (∀ i, Pt (NStr SpecC (n i))) ∧ LocallyCompactSpace (∀ i, Pt (NStr SpecC (n i))) ∧
      CompactlyGeneratedSpace (∀ i, Pt (NStr SpecC (n i))) ∧ PointHEP.{w} (∀ i, Pt (NStr SpecC (n i))) 1) ∧
    (∀ m n : ℕ, CompactlyGeneratedSpace (Pt (glStr SpecC m) × Pt (NStr SpecC n)) ∧
      PointHEP.{w} (Pt (glStr SpecC m) × Pt (NStr SpecC n)) 1) := by
  refine ⟨fun n => ⟨inferInstance, inferInstance, inferInstance, (euclidPiece_gl n 1).pointHEP,
      ⟨glPtMulEquiv n⟩⟩,
    fun n => ⟨inferInstance, inferInstance, inferInstance, (euclidPiece_N n 1).pointHEP⟩,
    inferInstance, inferInstance, fun n => ⟨inferInstance, inferInstance, inferInstance,
      (EuclidPiece.pi fun i => euclidPiece_gl (n i) _).pointHEP⟩,
    fun n => ⟨inferInstance, inferInstance, inferInstance,
      (EuclidPiece.pi fun i => euclidPiece_N (n i) _).pointHEP⟩,
    fun m n => ⟨inferInstance, (EuclidPiece.prod (euclidPiece_gl m _) (euclidPiece_N n _)).pointHEP⟩⟩

end StableAdams.AlgebraicPermutativeCategories
