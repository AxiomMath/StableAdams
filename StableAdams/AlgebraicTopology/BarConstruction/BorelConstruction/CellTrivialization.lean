module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.PartialProductFamily
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.SimplexNullHomotopy
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cell trivialization of `B(G, X) ⟶ B_sing G`

For a nondegenerate `d`-simplex `σ` of `B_sing G`, with partial products `H^σ_j : Δ^d → G`, the
pullback `Yσ` of `B(G, X) ⟶ B_sing G` along the characteristic map of `σ` is isomorphic over
`Δ[d]` to `Δ[d] ⊗ Sing X`: the simplex `(α, y)` corresponds to the simplex of `B(G, X)` with
first-vertex path `t ↦ y(t) · H^σ_{α 0}(α_* t)` over `α^* σ` (`cellPData`, `cellPhi`), with inverse
`(e, α) ↦ (α, t ↦ x₀ e (t) · (H^σ_{α 0}(α_* t))⁻¹)` (`cellPsi`).
-/

noncomputable section

open CategoryTheory Limits StableAdams.SectionedFibrationClassification Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv

namespace StableAdams.ConnectiveComplexKTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]

/-- The realization `α_* : Δ^m → Δ^d` of a simplex `α` of `Δ[d]`. -/
abbrev realize {d m : ℕ} (a : (Δ[d] : SSet.{0}) _⦋m⦌) : Simp m → Simp d :=
  stdSimplex.map (⇑a)

theorem continuous_realize {d m : ℕ} (a : (Δ[d] : SSet.{0}) _⦋m⦌) : Continuous (realize a) :=
  stdSimplex.continuous_map _

theorem realize_map {d m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (a : (Δ[d] : SSet.{0}) _⦋m⦌) (t : Simp m') :
    realize ((Δ[d] : SSet.{0}).map θ.op a) t = realize a (stdSimplex.map θ t) := by
  rw [realize, realize, stdSimplex.map_comp_apply]
  rfl

theorem map_apply_stdSimplex {d m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (a : (Δ[d] : SSet.{0}) _⦋m⦌)
    (j : Fin (m' + 1)) : ((Δ[d] : SSet.{0}).map θ.op a) j = a (θ.toOrderHom j) :=
  rfl

/-- The partial products of a simplex of `B_sing G`. -/
abbrev Hs {d : ℕ} (σ : singBar G _⦋d⦌) (s : Simp d) (j : Fin (d + 1)) : G :=
  ActionLevel.H (labs G σ s) j

theorem continuous_Hs {d : ℕ} (σ : singBar G _⦋d⦌) (j : Fin (d + 1)) :
    Continuous fun s => Hs σ s j := by
  have hc := continuous_labs σ
  change Continuous fun s => ContRightAction.pprod (labs G σ s) j
  induction j using Fin.induction with
  | zero => simpa [ContRightAction.pprod_zero] using continuous_const
  | succ k ih =>
    simp only [ContRightAction.pprod_succ]
    exact ih.mul ((continuous_apply k).comp hc)

/-- **The partial-product datum of a cell**: `P_α(t)_j = H^σ_{α j}(α_* t)`. -/
def cellPData {d : ℕ} (σ : singBar G _⦋d⦌) : PData G (Δ[d] : SSet.{0}) where
  P a t j := Hs σ (realize a t) (a j)
  cont a := continuous_pi fun j => (continuous_Hs σ _).comp (continuous_realize a)
  nat θ a t j := by
    rw [realize_map]
    rfl

theorem cellPData_base {d m : ℕ} (σ : singBar G _⦋d⦌) (a : (Δ[d] : SSet.{0}) _⦋m⦌) :
    (cellPData σ).base a = (singBar G).map (SSet.stdSimplex.objEquiv a).op σ := by
  refine bar_ext fun t => PData.labels_eq_of_pprod fun j => ?_
  rw [PData.labs_base, PData.pprod_lab, pprod_labs_map]
  rfl

theorem cellPData_baseMap {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    (cellPData σ.1).baseMap = cellMap σ := by
  ext m a
  change (cellPData σ.1).base (m := m.unop.len) a = (SSet.yonedaEquiv.symm σ.1).app m a
  rw [cellPData_base]
  rfl

section Cell

variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2)

theorem bundleProj_fibreFst {d m : ℕ} (σ : (singBar G).nonDegenerate d)
    (z : (fibre (bundleProj α) σ) _⦋m⦌) :
    (bundleProj α).app _ (fibreFst (bundleProj α) σ z) =
      (singBar G).map (SSet.stdSimplex.objEquiv (fibreSnd (bundleProj α) σ z)).op σ.1 :=
  fibre_simplex_condition (bundleProj α) z

theorem labs_fibreFst {d m : ℕ} (σ : (singBar G).nonDegenerate d)
    (z : (fibre (bundleProj α) σ) _⦋m⦌) (t : Simp m) (j : Fin (m + 1)) :
    ActionLevel.H (labs G ((bundleProj α).app _ (fibreFst (bundleProj α) σ z)) t) j =
      (Hs σ.1 (realize (fibreSnd (bundleProj α) σ z) t) (fibreSnd (bundleProj α) σ z 0))⁻¹ *
        Hs σ.1 (realize (fibreSnd (bundleProj α) σ z) t) (fibreSnd (bundleProj α) σ z j) := by
  rw [bundleProj_fibreFst, pprod_labs_map]
  rfl

/-- **`Φ̂ σ : Δ[d] ⊗ Sing X ⟶ Yσ`.** -/
def cellPhi {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    (Δ[d] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of X) ⟶ fibre (bundleProj α) σ :=
  pullback.lift ((cellPData σ.1).phi α hact) (fst _ _)
    (by rw [PData.phi_bundleProj, cellPData_baseMap])

theorem cellPhi_fst {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    cellPhi α hact σ ≫ fstMap (bundleProj α) σ = (cellPData σ.1).phi α hact :=
  pullback.lift_fst _ _ _

theorem cellPhi_snd {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    cellPhi α hact σ ≫ sndMap (bundleProj α) σ = fst _ _ :=
  pullback.lift_snd _ _ _

/-- The untwisted path `t ↦ x₀ e(t) · (H^σ_{α 0}(α_* t))⁻¹` of a simplex `(e, α)` of `Yσ`. -/
def psiPath {d m : ℕ} (σ : (singBar G).nonDegenerate d) (z : (fibre (bundleProj α) σ) _⦋m⦌) :
    C(Simp m, X) :=
  ⟨fun t => α.act (x0 (fibreFst (bundleProj α) σ z) t)
      (Hs σ.1 (realize (fibreSnd (bundleProj α) σ z) t) (fibreSnd (bundleProj α) σ z 0))⁻¹,
    PData.continuous_act_comp α hact (x0 _).continuous
      (((continuous_Hs σ.1 _).comp (continuous_realize _)).inv)⟩

theorem psiPath_map {d m m' : ℕ} (σ : (singBar G).nonDegenerate d) (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (z : (fibre (bundleProj α) σ) _⦋m⦌) (t : Simp m') :
    psiPath α hact σ ((fibre (bundleProj α) σ).map θ.op z) t =
      psiPath α hact σ z (stdSimplex.map θ t) := by
  change α.act (x0 (fibreFst (bundleProj α) σ ((fibre (bundleProj α) σ).map θ.op z)) t) _ =
    α.act (x0 (fibreFst (bundleProj α) σ z) _) _
  rw [fibreFst_map, x0_map, labs_fibreFst, fibreSnd_map, realize_map, ← α.act_mul]
  congr 1
  rw [map_apply_stdSimplex]
  group

/-- The second component of `Ψ̂ σ : Yσ ⟶ Δ[d] ⊗ Sing X`. -/
def cellPsiF {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    fibre (bundleProj α) σ ⟶ TopCat.toSSet.obj (TopCat.of X) where
  app m := ↾fun z => (PData.singEquiv X m.unop.len).symm (psiPath α hact σ (m := m.unop.len) z)
  naturality {m m'} θ := by
    ext z
    apply (PData.singEquiv X m'.unop.len).injective
    refine ContinuousMap.ext fun t => ?_
    change (PData.singEquiv X _) ((PData.singEquiv X _).symm (psiPath α hact σ _)) t =
      (PData.singEquiv X _) ((TopCat.toSSet.obj (TopCat.of X)).map θ
        ((PData.singEquiv X _).symm (psiPath α hact σ z))) t
    rw [Equiv.apply_symm_apply]
    erw [TopCat.toSSetObjEquivSet_naturality_apply]
    rw [Equiv.apply_symm_apply]
    exact psiPath_map α hact σ θ.unop z t

/-- **`Ψ̂ σ : Yσ ⟶ Δ[d] ⊗ Sing X`.** -/
def cellPsi {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    fibre (bundleProj α) σ ⟶ (Δ[d] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of X) :=
  lift (sndMap (bundleProj α) σ) (cellPsiF α hact σ)

theorem singEquiv_cellPsiF_app {d m : ℕ} (σ : (singBar G).nonDegenerate d)
    (z : (fibre (bundleProj α) σ) _⦋m⦌) :
    PData.singEquiv X m ((cellPsiF α hact σ).app (op ⦋m⦌) z) = psiPath α hact σ z :=
  Equiv.apply_symm_apply _ _

theorem fibreFst_cellPhi_app {d m : ℕ} (σ : (singBar G).nonDegenerate d)
    (p : ((Δ[d] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    fibreFst (bundleProj α) σ ((cellPhi α hact σ).app (op ⦋m⦌) p) =
      (cellPData σ.1).phiSimplex α hact p.1 p.2 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (cellPhi_fst α hact σ) (op ⦋m⦌)) p

theorem fibreSnd_cellPhi_app {d m : ℕ} (σ : (singBar G).nonDegenerate d)
    (p : ((Δ[d] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    fibreSnd (bundleProj α) σ ((cellPhi α hact σ).app (op ⦋m⦌) p) = p.1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (cellPhi_snd α hact σ) (op ⦋m⦌)) p

theorem psiPath_cellPhi {d m : ℕ} (σ : (singBar G).nonDegenerate d)
    (p : ((Δ[d] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    psiPath α hact σ ((cellPhi α hact σ).app (op ⦋m⦌) p) = PData.singEquiv X m p.2 := by
  ext t
  change α.act (x0 (fibreFst (bundleProj α) σ ((cellPhi α hact σ).app (op ⦋m⦌) p)) t)
    (Hs σ.1 (realize (fibreSnd (bundleProj α) σ ((cellPhi α hact σ).app (op ⦋m⦌) p)) t)
      (fibreSnd (bundleProj α) σ ((cellPhi α hact σ).app (op ⦋m⦌) p) 0))⁻¹ = _
  rw [fibreFst_cellPhi_app, fibreSnd_cellPhi_app, PData.x0_phiSimplex, ← α.act_mul]
  change α.act _ (Hs σ.1 (realize p.1 t) (p.1 0) * _) = _
  rw [mul_inv_cancel, α.act_one]

theorem cellPhi_cellPsi {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    cellPhi α hact σ ≫ cellPsi α hact σ = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, cellPsi, lift_fst, cellPhi_snd, Category.id_comp]
  · rw [Category.assoc, cellPsi, lift_snd, Category.id_comp]
    ext m p
    induction m using Opposite.rec with | op m =>
    apply (PData.singEquiv X m.len).injective
    exact (singEquiv_cellPsiF_app α hact σ _).trans (psiPath_cellPhi α hact σ p)

theorem cellPsi_cellPhi {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    cellPsi α hact σ ≫ cellPhi α hact σ = 𝟙 _ := by
  refine fibre_hom_ext _ σ ?_ ?_
  · ext m z
    change fibreFst (bundleProj α) σ ((cellPhi α hact σ).app m ((cellPsi α hact σ).app m z)) =
      fibreFst (bundleProj α) σ z
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (cellPhi_fst α hact σ) m)
      ((cellPsi α hact σ).app m z)
    change fibreFst (bundleProj α) σ ((cellPhi α hact σ).app m ((cellPsi α hact σ).app m z)) =
      (cellPData σ.1).phiSimplex α hact (fibreSnd (bundleProj α) σ z)
        ((PData.singEquiv X _).symm (psiPath α hact σ z)) at h1
    rw [h1]
    refine action_ext ?_ ?_
    · ext t
      rw [PData.x0_phiSimplex, Equiv.apply_symm_apply]
      change α.act (α.act _ _) _ = _
      rw [← α.act_mul]
      change α.act _ ((Hs σ.1 (realize (fibreSnd (bundleProj α) σ z) t)
        (fibreSnd (bundleProj α) σ z 0))⁻¹ * Hs σ.1 _ _) = _
      rw [inv_mul_cancel, α.act_one]
    · rw [PData.phiSimplex, bundleProj_mkE, cellPData_base, bundleProj_fibreFst]
  · rw [Category.assoc, cellPhi_snd, cellPsi, lift_fst, Category.id_comp]

end Cell

section Faces

variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2)

theorem Hs_zero {d : ℕ} (σ : singBar G _⦋d⦌) (s : Simp d) : Hs σ s 0 = 1 :=
  ContRightAction.pprod_zero _

theorem Hs_face {d : ℕ} (σ : singBar G _⦋d + 1⦌) (i : Fin (d + 2)) (s : Simp d) (k : Fin (d + 1)) :
    Hs ((singBar G).δ i σ) s k =
      (Hs σ (stdSimplex.map (SimplexCategory.δ i) s) ((SimplexCategory.δ i).toOrderHom 0))⁻¹ *
        Hs σ (stdSimplex.map (SimplexCategory.δ i) s) ((SimplexCategory.δ i).toOrderHom k) :=
  pprod_labs_map (SimplexCategory.δ i) σ s k

theorem realize_δ {d m : ℕ} (i : Fin (d + 2)) (b : (Δ[d] : SSet.{0}) _⦋m⦌) (t : Simp m) :
    realize ((SSet.stdSimplex.δ i).app (op ⦋m⦌) b) t =
      stdSimplex.map (SimplexCategory.δ i) (realize b t) := by
  rw [realize, realize, stdSimplex.map_comp_apply]
  rfl

theorem δ_app_apply {d m : ℕ} (i : Fin (d + 2)) (b : (Δ[d] : SSet.{0}) _⦋m⦌) (j : Fin (m + 1)) :
    ((SSet.stdSimplex.δ i).app (op ⦋m⦌) b) j = (SimplexCategory.δ i).toOrderHom (b j) :=
  rfl

theorem cellPData_base_δ {d m : ℕ} (σ : singBar G _⦋d + 1⦌) (i : Fin (d + 2))
    (b : (Δ[d] : SSet.{0}) _⦋m⦌) :
    (cellPData σ).base ((SSet.stdSimplex.δ i).app (op ⦋m⦌) b) =
      (cellPData ((singBar G).δ i σ)).base b := by
  rw [cellPData_base, cellPData_base, SimplicialObject.δ, ← Functor.map_comp_apply]
  rfl

theorem cellPData_phiSimplex_face {d m : ℕ} (σ : singBar G _⦋d + 1⦌) (i : Fin (d + 2))
    (hi : i ≠ 0) (b : (Δ[d] : SSet.{0}) _⦋m⦌) (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (cellPData σ).phiSimplex α hact ((SSet.stdSimplex.δ i).app (op ⦋m⦌) b) y =
      (cellPData ((singBar G).δ i σ)).phiSimplex α hact b y := by
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex]
    congr 1
    change Hs σ (realize ((SSet.stdSimplex.δ i).app (op ⦋m⦌) b) t)
        (((SSet.stdSimplex.δ i).app (op ⦋m⦌) b) 0) =
      Hs ((singBar G).δ i σ) (realize b t) (b 0)
    rw [Hs_face, realize_δ, δ_app_apply]
    have h0 : (SimplexCategory.δ i).toOrderHom 0 = 0 := by
      change Fin.succAbove i 0 = 0
      exact Fin.succAbove_ne_zero_zero hi
    rw [h0, Hs_zero, inv_one, one_mul]
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE, cellPData_base_δ]

/-- **Strict compatibility with the faces `δ i`, `i ≠ 0`.** -/
theorem cellPData_phi_face {d : ℕ} (σ : singBar G _⦋d + 1⦌) (i : Fin (d + 2)) (hi : i ≠ 0) :
    SSet.stdSimplex.δ i ▷ TopCat.toSSet.obj (TopCat.of X) ≫ (cellPData σ).phi α hact =
      (cellPData ((singBar G).δ i σ)).phi α hact := by
  ext m p
  induction m using Opposite.rec with | op m =>
  exact cellPData_phiSimplex_face α hact σ i hi (m := m.len) p.1 p.2

theorem cellPhi_face {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1))
    (τ : (singBar G).nonDegenerate d) (i : Fin (d + 2)) (hτ : τ.1 = (singBar G).δ i σ.1)
    (hi : i ≠ 0) :
    SSet.stdSimplex.δ i ▷ TopCat.toSSet.obj (TopCat.of X) ≫ cellPhi α hact σ =
      cellPhi α hact τ ≫ fibreFaceMap (bundleProj α) σ τ i hτ := by
  refine fibre_hom_ext _ σ ?_ ?_
  · rw [Category.assoc, Category.assoc, cellPhi_fst, fibreFaceMap_comp_fst, cellPhi_fst,
      cellPData_phi_face α hact σ.1 i hi, hτ]
  · rw [Category.assoc, Category.assoc, cellPhi_snd, fibreFaceMap_comp_snd, ← Category.assoc,
      cellPhi_snd, whiskerRight_fst]

/-- The weight of the vertex `1` of `Δ[1]` along a simplex: the homotopy parameter. -/
def weight {m : ℕ} (ε : (Δ[1] : SSet.{0}) _⦋m⦌) (t : Simp m) : ℝ := realize ε t 1

theorem continuous_weight {m : ℕ} (ε : (Δ[1] : SSet.{0}) _⦋m⦌) : Continuous (weight ε) :=
  (continuous_apply 1).comp (continuous_subtype_val.comp (continuous_realize ε))

theorem weight_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (ε : (Δ[1] : SSet.{0}) _⦋m⦌) (t : Simp m') :
    weight ((Δ[1] : SSet.{0}).map θ.op ε) t = weight ε (stdSimplex.map θ t) := by
  rw [weight, weight, realize_map]

theorem weight_const {m : ℕ} (ε : (Δ[1] : SSet.{0}) _⦋m⦌) (c : Fin 2) (h : ∀ k, ε k = c)
    (t : Simp m) : weight ε t = if c = 1 then 1 else 0 := by
  rw [weight, realize, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have hf : (Finset.univ.filter fun x : Fin (m + 1) => ε x = 1) =
      if c = 1 then Finset.univ else ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
    split_ifs with hc <;> simp [hc]
  rw [hf]
  split_ifs
  · exact t.2.2
  · simp

theorem weight_zero_of {m : ℕ} (ε : (Δ[1] : SSet.{0}) _⦋m⦌) (h : ∀ k, ε k = 0) (t : Simp m) :
    weight ε t = 0 := by
  rw [weight_const ε 0 h]
  simp

theorem weight_one_of {m : ℕ} (ε : (Δ[1] : SSet.{0}) _⦋m⦌) (h : ∀ k, ε k = 1) (t : Simp m) :
    weight ε t = 1 := by
  rw [weight_const ε 1 h]
  simp

/-- Reassociation `(K ⊗ F) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ F`. -/
abbrev reassoc (K F : SSet.{0}) :
    (K ⊗ F) ⊗ (Δ[1] : SSet.{0}) ⟶ (K ⊗ (Δ[1] : SSet.{0})) ⊗ F :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

variable [PathConnectedSpace G]

/-- The partial-product datum of the homotopy for the face `δ 0`. -/
def faceZeroPData {d : ℕ} (σ : singBar G _⦋d + 1⦌) :
    PData G ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) where
  P p t j := nullFamily (fun s => (Hs σ s 1)⁻¹) (weight p.2 t)
      (realize ((SSet.stdSimplex.δ 0).app _ p.1) t) *
    Hs σ (realize ((SSet.stdSimplex.δ 0).app _ p.1) t) (((SSet.stdSimplex.δ 0).app _ p.1) j)
  cont p := continuous_pi fun j =>
    ((continuous_nullFamily ((continuous_Hs σ 1).inv)).comp
      ((continuous_weight p.2).prodMk (continuous_realize _))).mul
    ((continuous_Hs σ _).comp (continuous_realize _))
  nat θ p t j := by
    have e : (SSet.stdSimplex.δ 0).app _ ((Δ[d] : SSet.{0}).map θ.op p.1) =
        (Δ[d + 1] : SSet.{0}).map θ.op ((SSet.stdSimplex.δ 0).app _ p.1) :=
      (NatTrans.naturality_apply (SSet.stdSimplex.δ 0) θ.op p.1).symm
    change nullFamily _ (weight ((Δ[1] : SSet.{0}).map θ.op p.2) t)
        (realize ((SSet.stdSimplex.δ 0).app _ ((Δ[d] : SSet.{0}).map θ.op p.1)) t) *
      Hs σ (realize ((SSet.stdSimplex.δ 0).app _ ((Δ[d] : SSet.{0}).map θ.op p.1)) t)
        (((SSet.stdSimplex.δ 0).app _ ((Δ[d] : SSet.{0}).map θ.op p.1)) j) = _
    rw [e, weight_map, realize_map, map_apply_stdSimplex]

theorem faceZeroPData_base {d m : ℕ} (σ : singBar G _⦋d + 1⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) :
    (faceZeroPData σ).base p = (cellPData σ).base ((SSet.stdSimplex.δ 0).app _ p.1) := by
  refine bar_ext fun t => ?_
  rw [PData.labs_base, PData.labs_base]
  funext i
  simp only [PData.lab, faceZeroPData, cellPData, mul_inv_rev]
  group

end Faces

section Homotopies

variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2) [PathConnectedSpace G]

theorem faceZeroPData_baseMap {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    (faceZeroPData σ.1).baseMap = fst _ _ ≫ SSet.stdSimplex.δ 0 ≫ cellMap σ := by
  rw [← cellPData_baseMap]
  ext m p
  exact faceZeroPData_base σ.1 p

/-- The homotopy over `Δ[d + 1]` for the face `δ 0`. -/
def faceZeroH {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    ((Δ[d] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of X)) ⊗ (Δ[1] : SSet.{0}) ⟶
      fibre (bundleProj α) σ :=
  pullback.lift (reassoc _ _ ≫ (faceZeroPData σ.1).phi α hact)
    (fst _ _ ≫ fst _ _ ≫ SSet.stdSimplex.δ 0) (by
      rw [Category.assoc, PData.phi_bundleProj, faceZeroPData_baseMap]
      simp only [reassoc, Category.assoc, lift_fst_assoc])

theorem faceZeroH_fst {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    faceZeroH α hact σ ≫ fstMap (bundleProj α) σ = reassoc _ _ ≫ (faceZeroPData σ.1).phi α hact :=
  pullback.lift_fst _ _ _

theorem faceZeroH_snd {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    faceZeroH α hact σ ≫ sndMap (bundleProj α) σ = fst _ _ ≫ fst _ _ ≫ SSet.stdSimplex.δ 0 :=
  pullback.lift_snd _ _ _

theorem faceZeroPData_phiSimplex_zero {d m : ℕ} (σ : singBar G _⦋d + 1⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) (hε : ∀ k, p.2 k = 0)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (faceZeroPData σ).phiSimplex α hact p y =
      (cellPData σ).phiSimplex α hact ((SSet.stdSimplex.δ 0).app _ p.1) y := by
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex]
    congr 1
    change nullFamily _ (weight p.2 t) _ * _ = _
    rw [weight_zero_of p.2 hε, nullFamily_zero, one_mul]
    rfl
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE, faceZeroPData_base]

theorem faceZeroPData_phiSimplex_one {d m : ℕ} (σ : singBar G _⦋d + 1⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) (hε : ∀ k, p.2 k = 1)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (faceZeroPData σ).phiSimplex α hact p y =
      (cellPData ((singBar G).δ 0 σ)).phiSimplex α hact p.1 y := by
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex]
    congr 1
    change nullFamily _ (weight p.2 t) _ * _ = Hs ((singBar G).δ 0 σ) (realize p.1 t) (p.1 0)
    rw [weight_one_of p.2 hε, nullFamily_one, Hs_face, realize_δ, δ_app_apply]
    rfl
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE, faceZeroPData_base,
      cellPData_base_δ]

theorem faceZeroH_ι₀ {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    SSet.ι₀ ≫ faceZeroH α hact σ =
      SSet.stdSimplex.δ 0 ▷ TopCat.toSSet.obj (TopCat.of X) ≫ cellPhi α hact σ := by
  refine fibre_hom_ext _ σ ?_ ?_
  · rw [Category.assoc, Category.assoc, faceZeroH_fst, cellPhi_fst]
    ext m q
    induction m using Opposite.rec with | op m =>
    exact faceZeroPData_phiSimplex_zero α hact σ.1 (m := m.len) _
      (fun k => SSet.ι₀_app_snd_apply q.1 k) q.2
  · rw [Category.assoc, Category.assoc, faceZeroH_snd, cellPhi_snd,
      whiskerRight_fst, ← Category.assoc, SSet.ι₀_fst, Category.id_comp]

theorem faceZeroH_ι₁ {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1))
    (τ : (singBar G).nonDegenerate d) (hτ : τ.1 = (singBar G).δ 0 σ.1) :
    SSet.ι₁ ≫ faceZeroH α hact σ = cellPhi α hact τ ≫ fibreFaceMap (bundleProj α) σ τ 0 hτ := by
  refine fibre_hom_ext _ σ ?_ ?_
  · rw [Category.assoc, Category.assoc, faceZeroH_fst, fibreFaceMap_comp_fst,
      cellPhi_fst, hτ]
    ext m q
    induction m using Opposite.rec with | op m =>
    exact faceZeroPData_phiSimplex_one α hact σ.1 (m := m.len) _
      (fun k => SSet.ι₁_app_snd_apply q.1 k) q.2
  · rw [Category.assoc, Category.assoc, faceZeroH_snd, fibreFaceMap_comp_snd,
      ← Category.assoc (cellPhi α hact τ), cellPhi_snd, ← Category.assoc, SSet.ι₁_fst,
      Category.id_comp]

/-- **Compatibility with the face `δ 0` up to a homotopy over `Δ[d + 1]`.** -/
def faceZeroOverHomotopy {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1))
    (τ : (singBar G).nonDegenerate d) (hτ : τ.1 = (singBar G).δ 0 σ.1) :
    OverHomotopy (sndMap (bundleProj α) σ) (fst _ _ ≫ SSet.stdSimplex.δ 0)
      (SSet.stdSimplex.δ 0 ▷ TopCat.toSSet.obj (TopCat.of X) ≫ cellPhi α hact σ)
      (cellPhi α hact τ ≫ fibreFaceMap (bundleProj α) σ τ 0 hτ) :=
  ⟨mkHomotopy (faceZeroH α hact σ) (faceZeroH_ι₀ α hact σ) (faceZeroH_ι₁ α hact σ τ hτ),
    faceZeroH_snd α hact σ⟩

end Homotopies

section Edge

variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2) [PathConnectedSpace G]

theorem continuous_pprod_comp {T : Type} [TopologicalSpace T] {d : ℕ} {g : T → Fin d → G}
    (hg : Continuous g) (j : Fin (d + 1)) : Continuous fun t => ActionLevel.H (g t) j := by
  change Continuous fun t => ContRightAction.pprod (g t) j
  induction j using Fin.induction with
  | zero => simpa [ContRightAction.pprod_zero] using continuous_const
  | succ k ih =>
    simp only [ContRightAction.pprod_succ]
    exact ih.mul ((continuous_apply k).comp hg)

theorem pprod_one {d : ℕ} (j : Fin (d + 1)) : ActionLevel.H (1 : Fin d → G) j = 1 := by
  change ContRightAction.pprod _ j = 1
  induction j using Fin.induction with
  | zero => exact ContRightAction.pprod_zero _
  | succ k ih => rw [ContRightAction.pprod_succ, ih, Pi.one_apply, one_mul]

/-- The datum with all partial products `1`. -/
def onePData (K : SSet.{0}) : PData G K where
  P _ _ _ := 1
  cont _ := continuous_const
  nat _ _ _ _ := rfl

/-- The inclusion `Sing X ⟶ B(G, X)` of the fibre over the vertex. -/
def fibIncl : TopCat.toSSet.obj (TopCat.of X) ⟶ α.actionCat.singNerve :=
  lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (onePData (G := G) (Δ[0] : SSet.{0})).phi α hact

theorem onePData_phiSimplex {K K' : SSet.{0}} {m : ℕ} (k : K _⦋m⦌) (k' : K' _⦋m⦌)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (onePData (G := G) K).phiSimplex α hact k y = (onePData (G := G) K').phiSimplex α hact k' y := by
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex]
    rfl
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE]
    exact bar_ext fun t => by rw [PData.labs_base, PData.labs_base]; rfl

theorem snd_fibIncl (K : SSet.{0}) :
    snd K (TopCat.toSSet.obj (TopCat.of X)) ≫ fibIncl α hact =
      (onePData (G := G) K).phi α hact := by
  ext m p
  induction m using Opposite.rec with | op m =>
  exact onePData_phiSimplex α hact (m := m.len) _ p.1 _

/-- The label family `c(u, s) = labs σ (s) · Γ(u, s)` from `labs σ` (`u = 0`) to `1` (`u = 1`). -/
def edgeLabels {d : ℕ} (σ : singBar G _⦋d⦌) (u : ℝ) (s : Simp d) : Fin d → G :=
  labs G σ s * nullFamily (G := Fin d → G) (fun s => (labs G σ s)⁻¹) u s

theorem continuous_edgeLabels {d : ℕ} (σ : singBar G _⦋d⦌) :
    Continuous fun p : ℝ × Simp d => edgeLabels σ p.1 p.2 :=
  ((continuous_labs σ).comp continuous_snd).mul
    (continuous_nullFamily ((continuous_labs σ).inv))

/-- The partial-product datum of the edge homotopy. -/
def edgePData {d : ℕ} (σ : singBar G _⦋d⦌) : PData G ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) where
  P p t j := ActionLevel.H (edgeLabels σ (1 - weight p.2 t) (realize p.1 t)) (p.1 j)
  cont p := continuous_pi fun j => continuous_pprod_comp
    ((continuous_edgeLabels σ).comp ((continuous_const.sub (continuous_weight p.2)).prodMk
      (continuous_realize p.1))) _
  nat θ p t j := by
    change ActionLevel.H (edgeLabels σ (1 - weight ((Δ[1] : SSet.{0}).map θ.op p.2) t)
      (realize ((Δ[d] : SSet.{0}).map θ.op p.1) t)) (((Δ[d] : SSet.{0}).map θ.op p.1) j) = _
    rw [weight_map, realize_map, map_apply_stdSimplex]

theorem edgePData_phiSimplex_zero {d m : ℕ} (σ : singBar G _⦋d⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) (hε : ∀ k, p.2 k = 0)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (edgePData σ).phiSimplex α hact p y = (onePData (G := G) _).phiSimplex α hact p y := by
  have hP : ∀ t j, (edgePData σ).P p t j = 1 := fun t j => by
    change ActionLevel.H (edgeLabels σ (1 - weight p.2 t) (realize p.1 t)) (p.1 j) = 1
    rw [weight_zero_of p.2 hε, sub_zero, edgeLabels, nullFamily_one, mul_inv_cancel, pprod_one]
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex, hP]
    rfl
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE]
    exact bar_ext fun t => by
      rw [PData.labs_base, PData.labs_base]
      funext i
      simp only [PData.lab, hP]
      rfl

theorem edgePData_phiSimplex_one {d m : ℕ} (σ : singBar G _⦋d⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) (hε : ∀ k, p.2 k = 1)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (edgePData σ).phiSimplex α hact p y = (cellPData σ).phiSimplex α hact p.1 y := by
  have hP : ∀ t j, (edgePData σ).P p t j = (cellPData σ).P p.1 t j := fun t j => by
    change ActionLevel.H (edgeLabels σ (1 - weight p.2 t) (realize p.1 t)) (p.1 j) =
      Hs σ (realize p.1 t) (p.1 j)
    rw [weight_one_of p.2 hε, sub_self, edgeLabels, nullFamily_zero, mul_one]
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex, hP]
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE]
    exact bar_ext fun t => by
      rw [PData.labs_base, PData.labs_base]
      funext i
      simp only [PData.lab, hP]

/-- The edge homotopy `(Δ[d] ⊗ Sing X) ⊗ Δ[1] ⟶ B(G, X)`. -/
def edgeH {d : ℕ} (σ : singBar G _⦋d⦌) :
    ((Δ[d] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of X)) ⊗ (Δ[1] : SSet.{0}) ⟶
      α.actionCat.singNerve :=
  reassoc _ _ ≫ (edgePData σ).phi α hact

theorem edgeH_ι₀ {d : ℕ} (σ : singBar G _⦋d⦌) :
    SSet.ι₀ ≫ edgeH α hact σ = snd _ _ ≫ fibIncl α hact := by
  rw [snd_fibIncl]
  ext m q
  induction m using Opposite.rec with | op m =>
  exact (edgePData_phiSimplex_zero α hact σ (m := m.len) _
    (fun k => SSet.ι₀_app_snd_apply q k) q.2).trans
    (onePData_phiSimplex α hact _ q.1 q.2)

theorem edgeH_ι₁ {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    SSet.ι₁ ≫ edgeH α hact σ.1 = cellPhi α hact σ ≫ fstMap (bundleProj α) σ := by
  rw [cellPhi_fst]
  ext m q
  induction m using Opposite.rec with | op m =>
  exact edgePData_phiSimplex_one α hact σ.1 (m := m.len) _
    (fun k => SSet.ι₁_app_snd_apply q k) q.2

end Edge

section Assembly

variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2) [PathConnectedSpace G]

/-- **The cell trivialization of `B(G, X) ⟶ B_sing G`**, for a path-connected group `G`. -/
def barCellTriv : CellTriv (bundleProj α) (TopCat.toSSet.obj (TopCat.of X)) where
  phi σ := cellPhi α hact σ
  psi σ := cellPsi α hact σ
  phi_psi σ := cellPhi_cellPsi α hact σ
  psi_phi σ := cellPsi_cellPhi α hact σ
  phi_snd σ := cellPhi_snd α hact σ
  face σ τ i hτ hi := cellPhi_face α hact σ τ i hτ hi
  face_zero σ τ hτ := ⟨faceZeroOverHomotopy α hact σ τ hτ⟩
  incl _ := fibIncl α hact
  edge σ := ⟨mkHomotopy (edgeH α hact σ.1) (edgeH_ι₀ α hact σ.1) (edgeH_ι₁ α hact σ)⟩

end Assembly

end StableAdams.ConnectiveComplexKTheory
