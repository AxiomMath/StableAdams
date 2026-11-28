module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Constant
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.LeftColumn
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `H_0(B; ℋ_n)` is the monodromy coinvariants

For `p : X ⟶ B` with `Sing p` a Kan fibration, `B` path connected and `b₀ : B`:

* `coinvRel`: the span of `γ · k - k` for loops `γ` at `b₀` acting on `H_n(p⁻¹ b₀; R)` by path
  monodromy, and `Coinv = H_n(p⁻¹ b₀; R)_{π₁(B, b₀)}`;
* `coinvEquiv : H_0(B; ℋ_n) ≃ Coinv`, with `H_0(B; ℋ_n) = Hc (twistedChains R n (Sing p)) 0`;
  on the summand of a vertex `y` it is the identification of `H_n((Sing p)⁻¹ y)` with
  `H_n(p⁻¹ b₀)` along a chosen path, followed by the projection (`toCoinvX`).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSingularTransport TauCeti
  TauCeti.LocalCoefficientSystem

variable (R : Type u) [CommRing R] (n : ℕ) {X B : TopCat.{u}} (p : X ⟶ B)
  [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)

/-! ### Coinvariants -/

/-- The loop-action relations `γ · k - k` on `H_n(p⁻¹ b₀; R)`. -/
def coinvRel : Submodule R (NH R n (TopCat.toSSet.obj (fiberTop p b₀))) :=
  Submodule.span R {k | ∃ (γ : Path b₀ b₀) (h : NH R n (TopCat.toSSet.obj (fiberTop p b₀))),
    (monodromy R n p γ).hom h - h = k}

/-- **The monodromy coinvariants** `H_n(p⁻¹ b₀; R)_{π₁(B, b₀)}`. -/
abbrev Coinv : Type u := NH R n (TopCat.toSSet.obj (fiberTop p b₀)) ⧸ coinvRel R n p b₀

lemma mk_loop (ℓ : FundamentalGroupoid.mk b₀ ⟶ FundamentalGroupoid.mk b₀)
    (k : NH R n (TopCat.toSSet.obj (fiberTop p b₀))) :
    (Submodule.Quotient.mk ((monodromySystem R n p).map ℓ k) : Coinv R n p b₀) =
      Submodule.Quotient.mk k := by
  induction ℓ using Quotient.ind with
  | _ γ => exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨γ, k, rfl⟩)

omit [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] in
lemma apply_of_comp_eq {A C C' D : ModuleCat.{u} R} {f : A ⟶ C} {g : C ⟶ D} {f' : A ⟶ C'}
    {g' : C' ⟶ D} (h : f ≫ g = f' ≫ g') (x : A) : g (f x) = g' (f' x) :=
  congrArg (fun φ => φ.hom x) h

omit [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] in
lemma comp3_apply_eq {A C D E : ModuleCat.{u} R} {f₁ : A ⟶ C} {f₂ : C ⟶ D} {f₃ : D ⟶ E}
    {g : A ⟶ E} (h : f₁ ≫ f₂ ≫ f₃ = g) (x : A) : f₃ (f₂ (f₁ x)) = g x :=
  congrArg (fun φ => φ.hom x) h

omit [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] in
lemma comp4_apply_eq {A C D E F G : ModuleCat.{u} R} {f₁ : A ⟶ C} {f₂ : C ⟶ D} {f₃ : D ⟶ E}
    {f₄ : E ⟶ F} {g₁ : A ⟶ G} {g₂ : G ⟶ F} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g₁ ≫ g₂) (x : A) :
    f₄ (f₃ (f₂ (f₁ x))) = g₂ (g₁ x) :=
  congrArg (fun φ => φ.hom x) h

/-- Transports between path identifications are loops at `b₀`. -/
lemma pathTriv_map_eq {x x' : FundamentalGroupoid B} (f : x ⟶ x') :
    ∃ ℓ : FundamentalGroupoid.mk b₀ ⟶ FundamentalGroupoid.mk b₀,
      (monodromySystem R n p).map f ≫ (pathTriv R n p b₀ x').hom =
        (pathTriv R n p b₀ x).hom ≫ (monodromySystem R n p).map ℓ := by
  let g : FundamentalGroupoid.mk b₀ ⟶ x :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b₀ x.as)
  let g' : FundamentalGroupoid.mk b₀ ⟶ x' :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b₀ x'.as)
  refine ⟨g ≫ f ≫ inv g', ?_⟩
  change (monodromySystem R n p).map f ≫ (monodromySystem R n p).map (inv g') =
    (monodromySystem R n p).map (inv g) ≫ (monodromySystem R n p).map (g ≫ f ≫ inv g')
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id_assoc]

/-- **Face relation**: the identification of the face coefficient differs from that of the simplex
by a loop at `b₀`. -/
lemma serreTriv_face (m : ℕ) (σ : (TopCat.toSSet.obj B) _⦋m + 1⦌) (i : Fin (m + 2)) :
    ∃ ℓ : FundamentalGroupoid.mk b₀ ⟶ FundamentalGroupoid.mk b₀,
      (faceCoef R n (TopCat.toSSet.map p) σ i).hom ≫
          (serreTriv R n p b₀ ((TopCat.toSSet.obj B).δ i σ)).hom =
        (serreTriv R n p b₀ σ).hom ≫ (monodromySystem R n p).map ℓ := by
  obtain ⟨ℓ, hℓ⟩ := pathTriv_map_eq R n p b₀ (vertexTransport (SimplexCategory.δ i).op σ)
  exact ⟨ℓ, face_aux _ _ _ _ _ _ _ (map_vertexTransport_coefIso R n p σ i) hℓ⟩
where
  face_aux {A A' C C' T : ModuleCat.{u} R} (cσ : A ≅ C) (cδ : A' ≅ C') (v : A ⟶ A')
      (F : C ⟶ C') (P : A ≅ T) (P' : A' ≅ T) (lam : T ⟶ T) (hkey : v ≫ cδ.hom = cσ.hom ≫ F)
      (hP : v ≫ P'.hom = P.hom ≫ lam) :
      F ≫ (cδ.symm ≪≫ P').hom = (cσ.symm ≪≫ P).hom ≫ lam := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← cancel_epi cσ.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← hkey, Category.assoc,
      Iso.hom_inv_id_assoc, hP]

/-! ### The map to the coinvariants -/

open Classical in
/-- On twisted `0`-chains: `[y] ⊗ h ↦ [θ_y h]`. -/
def toCoinvX : TwC R n (TopCat.toSSet.map p) 0 →ₗ[R] Coinv R n p b₀ :=
  DirectSum.toModule R _ _ fun σ => (coinvRel R n p b₀).mkQ ∘ₗ (serreTriv R n p b₀ σ.1).hom.hom

lemma mem_nonDegenerate_zero (y : (TopCat.toSSet.obj B) _⦋0⦌) :
    y ∈ (TopCat.toSSet.obj B).nonDegenerate 0 := by
  simp

open Classical in
lemma toCoinvX_gen (y : (TopCat.toSSet.obj B) _⦋0⦌) (h : Coef R n (TopCat.toSSet.map p) y) :
    toCoinvX R n p b₀ (gen R n (TopCat.toSSet.map p) y h) =
      Submodule.Quotient.mk ((serreTriv R n p b₀ y).hom h) := by
  rw [gen_of_mem R n _ y (mem_nonDegenerate_zero y), toCoinvX, DirectSum.toModule_lof]
  rw [LinearMap.comp_apply, Submodule.mkQ_apply]

/-- The boundary of a `1`-simplex with coefficients. -/
lemma twistedD_gen_one (e : (TopCat.toSSet.obj B) _⦋1⦌) (h : Coef R n (TopCat.toSSet.map p) e) :
    twistedD R n (TopCat.toSSet.map p) 0 (gen R n (TopCat.toSSet.map p) e h) =
      gen R n (TopCat.toSSet.map p) ((TopCat.toSSet.obj B).δ 0 e)
          ((faceCoef R n (TopCat.toSSet.map p) e 0).hom h) -
        gen R n (TopCat.toSSet.map p) ((TopCat.toSSet.obj B).δ 1 e)
          ((faceCoef R n (TopCat.toSSet.map p) e 1).hom h) := by
  rw [gen_eq_pullAt_id, twistedD_pullAt, Fin.sum_univ_two,
    pullAt_congr R n _ e _ _ rfl (Category.comp_id (SimplexCategory.δ 0)),
    pullAt_congr R n _ e _ _ rfl (Category.comp_id (SimplexCategory.δ 1))]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg]
  rfl

lemma toCoinvX_twistedD (v : TwC R n (TopCat.toSSet.map p) 1) :
    toCoinvX R n p b₀ (twistedD R n (TopCat.toSSet.map p) 0 v) = 0 := by
  classical
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
  | of e h =>
    rw [← DirectSum.lof_eq_of R, ← gen_of_mem R n _ e.1 e.2, twistedD_gen_one, map_sub,
      toCoinvX_gen, toCoinvX_gen, sub_eq_zero]
    obtain ⟨ℓ₀, h₀⟩ := serreTriv_face R n p b₀ 0 e.1 0
    obtain ⟨ℓ₁, h₁⟩ := serreTriv_face R n p b₀ 0 e.1 1
    rw [apply_of_comp_eq R h₀ h, apply_of_comp_eq R h₁ h]
    exact (mk_loop R n p b₀ ℓ₀ _).trans (mk_loop R n p b₀ ℓ₁ _).symm

lemma dI_twistedChains (v : TwC R n (TopCat.toSSet.map p) 1) :
    dI (twistedChains R n (TopCat.toSSet.map p)) 0 v = twistedD R n (TopCat.toSSet.map p) 0 v := by
  rw [dI, twistedChains_d]
  rfl

set_option maxHeartbeats 400000 in
/-- **`H_0(B; ℋ_n) ⟶ H_n(p⁻¹ b₀; R)_{π₁}`.** -/
def toCoinv : Hc (twistedChains R n (TopCat.toSSet.map p)) 0 →ₗ[R] Coinv R n p b₀ :=
  Submodule.liftQ _ (toCoinvX R n p b₀ ∘ₗ (LinearMap.ker _).subtype) (by
    rintro ⟨x, hx⟩ ⟨y, rfl⟩
    exact (congrArg (toCoinvX R n p b₀) (dI_twistedChains R n p y)).trans
      (toCoinvX_twistedD R n p b₀ y))

/-- The class of a twisted `0`-chain. -/
def hcls0 (v : TwC R n (TopCat.toSSet.map p) 0) : Hc (twistedChains R n (TopCat.toSSet.map p)) 0 :=
  hcls (C := twistedChains R n (TopCat.toSSet.map p)) v (by
    rw [twistedChains_dO_zero]; rfl)

lemma toCoinv_hcls0 (v : TwC R n (TopCat.toSSet.map p) 0) :
    toCoinv R n p b₀ (hcls0 R n p v) = toCoinvX R n p b₀ v := rfl

lemma hcls0_add (v w : TwC R n (TopCat.toSSet.map p) 0) :
    hcls0 R n p (v + w) = hcls0 R n p v + hcls0 R n p w := rfl

lemma hcls0_surjective (c : Hc (twistedChains R n (TopCat.toSSet.map p)) 0) :
    ∃ v, hcls0 R n p v = c := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨v, rfl⟩

lemma hcls0_eq_of_boundary (v w : TwC R n (TopCat.toSSet.map p) 0)
    (h : ∃ z, twistedD R n (TopCat.toSSet.map p) 0 z = v - w) : hcls0 R n p v = hcls0 R n p w := by
  obtain ⟨z, hz⟩ := h
  refine (Submodule.Quotient.eq _).2 ⟨z, ?_⟩
  rw [dI_twistedChains, hz]
  rfl

/-! ### The inverse -/

/-- The base vertex `y₀ = b₀` of `Sing B`. -/
abbrev y₀ : (TopCat.toSSet.obj B) _⦋0⦌ := vtx b₀

lemma vertex0_y₀ : vtx b₀ = vertex0 (y₀ b₀) := (charMap_app_vtxAt_zero_zero (y₀ b₀)).symm

/-- `H_n(p⁻¹ b₀) ≅ H_n((Sing p)⁻¹ y₀)`, the simplicial identification. -/
def ψ : NH R n (TopCat.toSSet.obj (fiberTop p b₀)) ⟶ Coef R n (TopCat.toSSet.map p) (y₀ b₀) :=
  (fibreNH R n p b₀).hom ≫ (fibreCongr R n (TopCat.toSSet.map p) (vertex0_y₀ b₀)).hom

lemma gen_congr {m : ℕ} {τ τ' : (TopCat.toSSet.obj B) _⦋m⦌} (hτ : τ = τ')
    (k : Coef R n (TopCat.toSSet.map p) τ) :
    gen R n (TopCat.toSSet.map p) τ k =
      gen R n (TopCat.toSSet.map p) τ'
        ((fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hτ)).hom k) := by
  subst hτ
  rfl

lemma serreTriv_congr {m : ℕ} {τ τ' : (TopCat.toSSet.obj B) _⦋m⦌} (hτ : τ = τ')
    (k : Coef R n (TopCat.toSSet.map p) τ) :
    (serreTriv R n p b₀ τ').hom
        ((fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hτ)).hom k) =
      (serreTriv R n p b₀ τ).hom k := by
  subst hτ
  rfl

lemma mkOfLe_zero_one_eq_id : SimplexCategory.mkOfLe (n := 0 + 1) (0 : Fin 2) 1 (by simp) = 𝟙 _ := by
  ext i : 3
  fin_cases i <;> rfl

lemma edge01_one (e : (TopCat.toSSet.obj B) _⦋1⦌) : edge01 e = e := by
  rw [edge01, mkOfLe_zero_one_eq_id]
  simp

/-- **The boundary of an edge**: `[δ₀ e] ⊗ c₀ h ~ [δ₁ e] ⊗ c₁ h` in `H_0`. -/
lemma hcls0_edge (e : (TopCat.toSSet.obj B) _⦋1⦌) {y y' : (TopCat.toSSet.obj B) _⦋0⦌}
    (hδ₀ : (TopCat.toSSet.obj B).δ 0 e = y) (hδ₁ : (TopCat.toSSet.obj B).δ 1 e = y')
    (h' : Coef R n (TopCat.toSSet.map p) e) :
    hcls0 R n p (gen R n _ y ((fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hδ₀)).hom
        ((faceCoef R n (TopCat.toSSet.map p) e 0).hom h'))) =
      hcls0 R n p (gen R n _ y' ((fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hδ₁)).hom
        ((faceCoef R n (TopCat.toSSet.map p) e 1).hom h'))) := by
  refine hcls0_eq_of_boundary R n p _ _ ⟨gen R n _ e h', (twistedD_gen_one R n p e h').trans ?_⟩
  rw [gen_congr R n p hδ₀ ((faceCoef R n (TopCat.toSSet.map p) e 0).hom h'),
    gen_congr R n p hδ₁ ((faceCoef R n (TopCat.toSSet.map p) e 1).hom h')]

/-- The zeroth face of the singular edge of a loop is its monodromy. -/
lemma faceCoef_zero_loop (γ : Path b₀ b₀)
    (hv : vtx b₀ = vertex0 (pathSimplex γ.toContinuousMap))
    (hδ₀ : (TopCat.toSSet.obj B).δ 0 (pathSimplex γ.toContinuousMap) = y₀ b₀) :
    (fibreNH R n p b₀).hom ≫ (fibreCongr R n (TopCat.toSSet.map p) hv).hom ≫
        (faceCoef R n (TopCat.toSSet.map p) (pathSimplex γ.toContinuousMap) 0).hom ≫
          (fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hδ₀)).hom =
      (monodromy R n p γ).hom ≫ ψ R n p b₀ := by
  have hc := edgeTransport'_congr_edge R n (TopCat.toSSet.map p)
    (edge01_one (pathSimplex γ.toContinuousMap)) _ _ (δ_one_edge01 _) (δ_zero_edge01 _)
    (charMap_app_vtxAt_one _).symm (charMap_app_vtxAt_zero_zero _).symm
  have hr := fibreCongr_edgeTransport' R n (TopCat.toSSet.map p) (pathSimplex γ.toContinuousMap)
    (δ_one_pathSimplex_eq γ.source) (δ_zero_pathSimplex_eq γ.target)
    (charMap_app_vtxAt_one _).symm (charMap_app_vtxAt_zero_zero _).symm hv
    ((vertex0_y₀ b₀).trans (congrArg vertex0 hδ₀).symm)
  rw [faceCoef_zero, hc, reassoc_of% hr, ψ, reassoc_of% (monodromy_hom_eq_edgeTransport R n p γ),
    fibreCongr_trans]

/-- **Loop relations are boundaries**: for a loop `γ` at `b₀`, `[y₀] ⊗ (γ · k) - [y₀] ⊗ k` is the
boundary of the singular edge of `γ`. -/
lemma hcls0_monodromy (γ : Path b₀ b₀) (k : NH R n (TopCat.toSSet.obj (fiberTop p b₀))) :
    hcls0 R n p (gen R n _ (y₀ b₀) ((ψ R n p b₀) ((monodromy R n p γ).hom k))) =
      hcls0 R n p (gen R n _ (y₀ b₀) ((ψ R n p b₀) k)) := by
  have hδ₀ : (TopCat.toSSet.obj B).δ 0 (pathSimplex γ.toContinuousMap) = y₀ b₀ :=
    δ_zero_pathSimplex_eq γ.target
  have hδ₁ : (TopCat.toSSet.obj B).δ 1 (pathSimplex γ.toContinuousMap) = y₀ b₀ :=
    δ_one_pathSimplex_eq γ.source
  have hv : vtx b₀ = vertex0 (pathSimplex γ.toContinuousMap) :=
    ((charMap_app_vtxAt_one _).trans hδ₁).symm
  have key := hcls0_edge R n p (pathSimplex γ.toContinuousMap) hδ₀ hδ₁
    ((fibreCongr R n (TopCat.toSSet.map p) hv).hom ((fibreNH R n p b₀).hom k))
  have hA := comp4_apply_eq R (faceCoef_zero_loop R n p b₀ γ hv hδ₀) k
  have hB : (fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hδ₁)).hom
      ((faceCoef R n (TopCat.toSSet.map p) (pathSimplex γ.toContinuousMap) 1).hom
        ((fibreCongr R n (TopCat.toSSet.map p) hv).hom ((fibreNH R n p b₀).hom k))) =
      (ψ R n p b₀) k := by
    have : (fibreCongr R n (TopCat.toSSet.map p) hv).hom ≫
        (faceCoef R n (TopCat.toSSet.map p) (pathSimplex γ.toContinuousMap) 1).hom ≫
          (fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hδ₁)).hom =
        (fibreCongr R n (TopCat.toSSet.map p) (vertex0_y₀ b₀)).hom := by
      rw [show faceCoef R n (TopCat.toSSet.map p) (pathSimplex γ.toContinuousMap) 1 =
          fibreCongr R n _ _ from faceCoef_succ R n _ _ 0, fibreCongr_trans, fibreCongr_trans]
    exact comp3_apply_eq R this _
  refine Eq.trans ?_ (key.trans ?_)
  · exact congrArg (fun t => hcls0 R n p (gen R n _ (y₀ b₀) t)) hA.symm
  · exact congrArg (fun t => hcls0 R n p (gen R n _ (y₀ b₀) t)) hB

/-- `ψ` and the path identification at `y₀` differ by a loop. -/
lemma ψ_serreTriv :
    ∃ μ : FundamentalGroupoid.mk b₀ ⟶ FundamentalGroupoid.mk b₀,
      ψ R n p b₀ ≫ (serreTriv R n p b₀ (y₀ b₀)).hom = (monodromySystem R n p).map μ := by
  have aux : ∀ (x : FundamentalGroupoid B) (hb : FundamentalGroupoid.mk b₀ = x)
      (h1 : vtx b₀ = vertex0 (y₀ b₀)) (h2 : vtx x.as = vertex0 (y₀ b₀)),
      (fibreNH R n p b₀).hom ≫ (fibreCongr R n (TopCat.toSSet.map p) h1).hom ≫
          (fibreCongr R n (TopCat.toSSet.map p) h2).inv ≫ (fibreNH R n p x.as).inv =
        eqToHom (congrArg (monodromySystem R n p).obj hb) := by
    rintro x rfl h1 h2
    simp
    rfl
  have hb : FundamentalGroupoid.mk b₀ = initialVertex (y₀ b₀) := by
    rw [initialVertex_zero]
    exact congrArg FundamentalGroupoid.mk (Equiv.apply_symm_apply _ _).symm
  refine ⟨eqToHom hb ≫ inv (Path.Homotopic.Quotient.mk
    (PathConnectedSpace.somePath b₀ (initialVertex (y₀ b₀)).as) :
      FundamentalGroupoid.mk b₀ ⟶ initialVertex (y₀ b₀)), ?_⟩
  rw [CategoryTheory.Functor.map_comp, eqToHom_map, ← aux _ hb (vertex0_y₀ b₀)
    (vtx_initialVertex (y₀ b₀))]
  simp only [ψ, serreTriv, coefIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  rfl

/-- The inverse map `H_n(p⁻¹ b₀)_{π₁} ⟶ H_0(B; ℋ_n)`. -/
def fromCoinv : Coinv R n p b₀ →ₗ[R] Hc (twistedChains R n (TopCat.toSSet.map p)) 0 :=
  Submodule.liftQ _
    { toFun := fun k => hcls0 R n p (gen R n _ (y₀ b₀) ((ψ R n p b₀) k))
      map_add' := fun k k' => by rw [map_add, map_add]; rfl
      map_smul' := fun r k => by rw [map_smul, map_smul]; rfl } (by
    rw [coinvRel, Submodule.span_le]
    rintro _ ⟨γ, k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change hcls0 R n p (gen R n _ (y₀ b₀) ((ψ R n p b₀) ((monodromy R n p γ).hom k - k))) = 0
    rw [map_sub, map_sub, show ∀ v w : TwC R n (TopCat.toSSet.map p) 0,
      hcls0 R n p (v - w) = hcls0 R n p v - hcls0 R n p w from fun _ _ => rfl,
      hcls0_monodromy, sub_self])

lemma fromCoinv_mk (k : NH R n (TopCat.toSSet.obj (fiberTop p b₀))) :
    fromCoinv R n p b₀ (Submodule.Quotient.mk k) =
      hcls0 R n p (gen R n _ (y₀ b₀) ((ψ R n p b₀) k)) := rfl

lemma fromCoinv_loop (ℓ : FundamentalGroupoid.mk b₀ ⟶ FundamentalGroupoid.mk b₀)
    (k : NH R n (TopCat.toSSet.obj (fiberTop p b₀))) :
    hcls0 R n p (gen R n _ (y₀ b₀) ((ψ R n p b₀) ((monodromySystem R n p).map ℓ k))) =
      hcls0 R n p (gen R n _ (y₀ b₀) ((ψ R n p b₀) k)) := by
  exact (fromCoinv_mk R n p b₀ _).symm.trans
    ((congrArg (fromCoinv R n p b₀) (mk_loop R n p b₀ ℓ k)).trans (fromCoinv_mk R n p b₀ k))

omit [PathConnectedSpace B] in
lemma map_inv_apply {x x' : FundamentalGroupoid B} (ℓ : x ⟶ x')
    (t : (monodromySystem R n p).obj x') :
    (monodromySystem R n p).map ℓ ((monodromySystem R n p).map (inv ℓ) t) = t := by
  have : (monodromySystem R n p).map (inv ℓ) ≫ (monodromySystem R n p).map ℓ = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun φ => φ.hom t) this

omit [PathConnectedSpace B] in
lemma map_inv_apply' {x x' : FundamentalGroupoid B} (ℓ : x ⟶ x')
    (t : (monodromySystem R n p).obj x) :
    (monodromySystem R n p).map (inv ℓ) ((monodromySystem R n p).map ℓ t) = t := by
  have : (monodromySystem R n p).map ℓ ≫ (monodromySystem R n p).map (inv ℓ) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun φ => φ.hom t) this

omit [PathConnectedSpace B] in
lemma map_comp_apply' {x x' x'' : FundamentalGroupoid B} (f : x ⟶ x') (g : x' ⟶ x'')
    (t : (monodromySystem R n p).obj x) :
    (monodromySystem R n p).map (f ≫ g) t =
      (monodromySystem R n p).map g ((monodromySystem R n p).map f t) := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

set_option maxHeartbeats 1600000 in
lemma fromCoinv_toCoinv_lof (y : (TopCat.toSSet.obj B) _⦋0⦌)
    (h : Coef R n (TopCat.toSSet.map p) y) :
    fromCoinv R n p b₀ (toCoinv R n p b₀ (hcls0 R n p (gen R n _ y h))) =
      hcls0 R n p (gen R n _ y h) := by
  rw [toCoinv_hcls0, toCoinvX_gen, fromCoinv_mk]
  -- an edge from `y₀` to `y`
  have hδ₀ : (TopCat.toSSet.obj B).δ 0
      (pathSimplex (PathConnectedSpace.somePath b₀ (TopCat.toSSetObj₀Equiv y)).toContinuousMap) =
        y :=
    (δ_zero_pathSimplex_eq (PathConnectedSpace.somePath b₀ _).target).trans
      (Equiv.symm_apply_apply _ _)
  have hδ₁ : (TopCat.toSSet.obj B).δ 1
      (pathSimplex (PathConnectedSpace.somePath b₀ (TopCat.toSSetObj₀Equiv y)).toContinuousMap) =
        y₀ b₀ :=
    δ_one_pathSimplex_eq (PathConnectedSpace.somePath b₀ _).source
  generalize pathSimplex (PathConnectedSpace.somePath b₀ (TopCat.toSSetObj₀Equiv y)).toContinuousMap
    = e at hδ₀ hδ₁
  let h' : Coef R n (TopCat.toSSet.map p) e :=
    (faceCoef R n (TopCat.toSSet.map p) e 0).inv
      ((fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hδ₀)).inv h)
  have hh : (fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hδ₀)).hom
      ((faceCoef R n (TopCat.toSSet.map p) e 0).hom h') = h := by
    simp only [h', Iso.inv_hom_id_apply]
  let z := (fibreCongr R n (TopCat.toSSet.map p) (congrArg vertex0 hδ₁)).hom
    ((faceCoef R n (TopCat.toSSet.map p) e 1).hom h')
  have hb : hcls0 R n p (gen R n _ y h) = hcls0 R n p (gen R n _ (y₀ b₀) z) := by
    have key := hcls0_edge R n p e hδ₀ hδ₁ h'
    rw [hh] at key
    exact key
  rw [hb]
  obtain ⟨ℓ₀, h₀⟩ := serreTriv_face R n p b₀ 0 e 0
  obtain ⟨ℓ₁, h₁⟩ := serreTriv_face R n p b₀ 0 e 1
  obtain ⟨μ, hμ⟩ := ψ_serreTriv R n p b₀
  have a0 : (serreTriv R n p b₀ y).hom h =
      (monodromySystem R n p).map ℓ₀ ((serreTriv R n p b₀ e).hom h') := by
    have := serreTriv_congr R n p b₀ hδ₀ ((faceCoef R n (TopCat.toSSet.map p) e 0).hom h')
    rw [hh] at this
    exact this.trans (apply_of_comp_eq R h₀ h')
  have a1 : (serreTriv R n p b₀ (y₀ b₀)).hom z =
      (monodromySystem R n p).map ℓ₁ ((serreTriv R n p b₀ e).hom h') :=
    (serreTriv_congr R n p b₀ hδ₁ _).trans (apply_of_comp_eq R h₁ h')
  have hθy : (serreTriv R n p b₀ y).hom h =
      (monodromySystem R n p).map (inv ℓ₁ ≫ ℓ₀) ((serreTriv R n p b₀ (y₀ b₀)).hom z) := by
    rw [a0, a1, map_comp_apply']
    exact congrArg (fun t => (monodromySystem R n p).map ℓ₀ t) (map_inv_apply' R n p ℓ₁ _).symm
  rw [hθy, fromCoinv_loop]
  have hz : (ψ R n p b₀) ((monodromySystem R n p).map (inv μ)
      ((serreTriv R n p b₀ (y₀ b₀)).hom z)) = z := by
    apply (serreTriv R n p b₀ (y₀ b₀)).toLinearEquiv.injective
    change (ψ R n p b₀ ≫ (serreTriv R n p b₀ (y₀ b₀)).hom).hom _ = _
    rw [hμ]
    exact map_inv_apply R n p μ _
  conv_rhs => rw [← hz]
  rw [fromCoinv_loop]

/-- **`H_0(B; ℋ_n) ≅ H_n(p⁻¹ b₀; R)_{π₁(B, b₀)}`**, the monodromy coinvariants. -/
def coinvEquiv : Hc (twistedChains R n (TopCat.toSSet.map p)) 0 ≃ₗ[R] Coinv R n p b₀ :=
  LinearEquiv.ofBijective (toCoinv R n p b₀) ⟨fun c c' hcc' => by
    have hleft : ∀ c, fromCoinv R n p b₀ (toCoinv R n p b₀ c) = c := by
      intro c
      obtain ⟨v, rfl⟩ := hcls0_surjective R n p c
      classical
      induction v using DirectSum.induction_on with
      | zero => rw [show hcls0 R n p 0 = 0 from rfl, map_zero, map_zero]
      | add v w hv hw => rw [hcls0_add, map_add, map_add, hv, hw]
      | of y h =>
        rw [← DirectSum.lof_eq_of R, ← gen_of_mem R n _ y.1 y.2]
        exact fromCoinv_toCoinv_lof R n p b₀ y.1 h
    rw [← hleft c, ← hleft c', hcc'], fun k => by
    obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ k
    obtain ⟨μ, hμ⟩ := ψ_serreTriv R n p b₀
    refine ⟨hcls0 R n p (gen R n _ (y₀ b₀) ((ψ R n p b₀) k)), ?_⟩
    rw [toCoinv_hcls0, toCoinvX_gen]
    exact (congrArg (fun t => (Submodule.Quotient.mk t : Coinv R n p b₀))
      (congrArg (fun φ => φ.hom k) hμ)).trans (mk_loop R n p b₀ μ k)⟩

/-- **The left edge through the coinvariants**: `E²_{0,n} ≅ H_0(B; ℋ_n) ≅ H_n(p⁻¹ b₀)_{π₁}`. -/
def serreLeftEdgeCoinv : E (serreFiltration R p) 1 0 n ≃ₗ[R] Coinv R n p b₀ :=
  (serreLeftEdgeSecondPage R p n).trans (coinvEquiv R n p b₀)

end StableAdams.ArithmeticFractureSquare.SerreSS
