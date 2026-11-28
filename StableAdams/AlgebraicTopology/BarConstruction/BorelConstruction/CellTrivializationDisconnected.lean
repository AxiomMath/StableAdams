module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.CellTrivialization
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cell trivializations of action bars for groups that need not be connected

`barCellTriv` trivializes `B(G, X) ⟶ B_sing G` for a path-connected group `G`.  Path-connectedness
of `G` enters twice: in the face-`0` homotopy (a null-homotopy of the gauge `s₁⁻¹`, acting on the
fibre) and in the edge homotopy (contracting the labels).  Here:

* the face-`0` gauge only acts on the fibre coordinate, so it suffices that the action of `G` on
  `X` is the restriction, along a continuous homomorphism `ι : G →* K`, of a continuous action of
  a path-connected group `K` (`ConnAction`);
* the edge homotopy is replaced by a discrete-frame homotopy, which needs no connectedness.

The result `barCellTrivK` applies, e.g., to the monomial normalizer `N_m^c` acting on the
compactified `ℂ^m` through `U(m)`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv

namespace StableAdams.ConnectiveComplexKTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]

/-- A continuous action of a path-connected group `K` on `X` through which the `G`-action
factors. -/
structure ConnAction (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (α : ContRightAction X G) where
  K : Type
  [grp : Group K]
  [top : TopologicalSpace K]
  [tgrp : IsTopologicalGroup K]
  [conn : PathConnectedSpace K]
  ι : G →* K
  ι_cont : Continuous ι
  act : X → K → X
  cont : Continuous fun p : X × K => act p.1 p.2
  act_one : ∀ x, act x 1 = x
  act_mul : ∀ x a b, act x (a * b) = act (act x a) b
  compat : ∀ x g, α.act x g = act x (ι g)

attribute [instance] ConnAction.grp ConnAction.top ConnAction.tgrp ConnAction.conn

/-! ### The discrete-frame edge homotopy -/

section Edge

variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2)

/-- The datum with all partial products `1` (no connectedness assumed). -/
def onePData' (K : SSet.{0}) : PData G K where
  P _ _ _ := 1
  cont _ := continuous_const
  nat _ _ _ _ := rfl

/-- The inclusion `Sing X ⟶ B(G, X)` of the fibre over the vertex. -/
def fibIncl' : TopCat.toSSet.obj (TopCat.of X) ⟶ α.actionCat.singNerve :=
  lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
    (onePData' (G := G) (Δ[0] : SSet.{0})).phi α hact

theorem onePData'_phiSimplex {K K' : SSet.{0}} {m : ℕ} (k : K _⦋m⦌) (k' : K' _⦋m⦌)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (onePData' (G := G) K).phiSimplex α hact k y =
      (onePData' (G := G) K').phiSimplex α hact k' y := by
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex]
    rfl
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE]
    exact bar_ext fun t => by rw [PData.labs_base, PData.labs_base]; rfl

theorem snd_fibIncl' (K : SSet.{0}) :
    snd K (TopCat.toSSet.obj (TopCat.of X)) ≫ fibIncl' α hact =
      (onePData' (G := G) K).phi α hact := by
  ext m p
  induction m using Opposite.rec with | op m =>
  exact onePData'_phiSimplex α hact (m := m.len) _ p.1 _

open Classical in
/-- The frame datum: `P_j = H^σ_{α j}` at the vertices with `ε j = 1`, and `1` elsewhere. -/
def frameEdgePData {d : ℕ} (σ : singBar G _⦋d⦌) :
    PData G ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) where
  P p t j := if p.2 j = 1 then Hs σ (realize p.1 t) (p.1 j) else 1
  cont p := continuous_pi fun j => by
    split_ifs
    · exact (continuous_Hs σ _).comp (continuous_realize _)
    · exact continuous_const
  nat θ p t j := by
    change (if ((Δ[1] : SSet.{0}).map θ.op p.2) j = 1 then
      Hs σ (realize ((Δ[d] : SSet.{0}).map θ.op p.1) t) (((Δ[d] : SSet.{0}).map θ.op p.1) j)
        else 1) = _
    rw [realize_map, map_apply_stdSimplex, map_apply_stdSimplex]

theorem frameEdgePData_phiSimplex_zero {d m : ℕ} (σ : singBar G _⦋d⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) (hε : ∀ k, p.2 k = 0)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (frameEdgePData σ).phiSimplex α hact p y = (onePData' (G := G) _).phiSimplex α hact p y := by
  have hP : ∀ t j, (frameEdgePData σ).P p t j = 1 := fun t j => by
    change (if p.2 j = 1 then _ else _) = _
    rw [ite_eq_right (by rw [hε j]; decide)]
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

theorem frameEdgePData_phiSimplex_one {d m : ℕ} (σ : singBar G _⦋d⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) (hε : ∀ k, p.2 k = 1)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (frameEdgePData σ).phiSimplex α hact p y = (cellPData σ).phiSimplex α hact p.1 y := by
  have hP : ∀ t j, (frameEdgePData σ).P p t j = (cellPData σ).P p.1 t j := fun t j => by
    change (if p.2 j = 1 then _ else _) = _
    rw [ite_eq_left (hε j)]
    rfl
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex, hP]
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE]
    exact bar_ext fun t => by
      rw [PData.labs_base, PData.labs_base]
      funext i
      simp only [PData.lab, hP]

/-- The frame edge homotopy `(Δ[d] ⊗ Sing X) ⊗ Δ[1] ⟶ B(G, X)`. -/
def frameEdgeH {d : ℕ} (σ : singBar G _⦋d⦌) :
    ((Δ[d] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of X)) ⊗ (Δ[1] : SSet.{0}) ⟶
      α.actionCat.singNerve :=
  reassoc _ _ ≫ (frameEdgePData σ).phi α hact

theorem frameEdgeH_ι₀ {d : ℕ} (σ : singBar G _⦋d⦌) :
    SSet.ι₀ ≫ frameEdgeH α hact σ = snd _ _ ≫ fibIncl' α hact := by
  rw [snd_fibIncl']
  ext m q
  induction m using Opposite.rec with | op m =>
  exact (frameEdgePData_phiSimplex_zero α hact σ (m := m.len) _
    (fun k => SSet.ι₀_app_snd_apply q k) q.2).trans
    (onePData'_phiSimplex α hact _ q.1 q.2)

theorem frameEdgeH_ι₁ {d : ℕ} (σ : (singBar G).nonDegenerate d) :
    SSet.ι₁ ≫ frameEdgeH α hact σ.1 = cellPhi α hact σ ≫ fstMap (bundleProj α) σ := by
  rw [cellPhi_fst]
  ext m q
  induction m using Opposite.rec with | op m =>
  exact frameEdgePData_phiSimplex_one α hact σ.1 (m := m.len) _
    (fun k => SSet.ι₁_app_snd_apply q k) q.2

end Edge

/-! ### The face-`0` homotopy through a connecting group -/

section FaceZero

variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2) (C : ConnAction G X α)

/-- The untwisted datum of the face `δ 0`: `P_j = H^σ_{δ⁰ α j}`. -/
def faceZeroQ {d : ℕ} (σ : singBar G _⦋d + 1⦌) :
    PData G ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) where
  P p t j := Hs σ (realize ((SSet.stdSimplex.δ 0).app _ p.1) t) (((SSet.stdSimplex.δ 0).app _ p.1) j)
  cont p := continuous_pi fun j => (continuous_Hs σ _).comp (continuous_realize _)
  nat θ p t j := by
    have e : (SSet.stdSimplex.δ 0).app _ ((Δ[d] : SSet.{0}).map θ.op p.1) =
        (Δ[d + 1] : SSet.{0}).map θ.op ((SSet.stdSimplex.δ 0).app _ p.1) :=
      (NatTrans.naturality_apply (SSet.stdSimplex.δ 0) θ.op p.1).symm
    change Hs σ (realize ((SSet.stdSimplex.δ 0).app _ ((Δ[d] : SSet.{0}).map θ.op p.1)) t)
        (((SSet.stdSimplex.δ 0).app _ ((Δ[d] : SSet.{0}).map θ.op p.1)) j) = _
    rw [e, realize_map, map_apply_stdSimplex]

theorem faceZeroQ_base {d m : ℕ} (σ : singBar G _⦋d + 1⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) :
    (faceZeroQ σ).base p = (cellPData σ).base ((SSet.stdSimplex.δ 0).app _ p.1) :=
  rfl

theorem faceZeroQ_baseMap {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    (faceZeroQ σ.1).baseMap = fst _ _ ≫ SSet.stdSimplex.δ 0 ≫ cellMap σ := by
  rw [← cellPData_baseMap]
  ext m p
  exact faceZeroQ_base σ.1 p

/-- The twist `c(p, t) ∈ K`, a path from `1` to `ι(H^σ_1)⁻¹`. -/
def twistK {d m : ℕ} (σ : singBar G _⦋d + 1⦌) (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌)
    (t : Simp m) : C.K :=
  nullFamily (G := C.K) (fun s => (C.ι (Hs σ s 1))⁻¹) (weight p.2 t)
    (realize ((SSet.stdSimplex.δ 0).app _ p.1) t)

theorem continuous_twistK {d m : ℕ} (σ : singBar G _⦋d + 1⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) : Continuous (twistK α C σ p) :=
  (continuous_nullFamily ((C.ι_cont.comp (continuous_Hs σ 1)).inv)).comp
    ((continuous_weight p.2).prodMk (continuous_realize _))

theorem twistK_map {d m m' : ℕ} (σ : singBar G _⦋d + 1⦌) (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) (t : Simp m') :
    twistK α C σ (((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).map θ.op p) t =
      twistK α C σ p (stdSimplex.map θ t) := by
  have e : (SSet.stdSimplex.δ 0).app _ ((Δ[d] : SSet.{0}).map θ.op p.1) =
      (Δ[d + 1] : SSet.{0}).map θ.op ((SSet.stdSimplex.δ 0).app _ p.1) :=
    (NatTrans.naturality_apply (SSet.stdSimplex.δ 0) θ.op p.1).symm
  change nullFamily _ (weight ((Δ[1] : SSet.{0}).map θ.op p.2) t)
      (realize ((SSet.stdSimplex.δ 0).app _ ((Δ[d] : SSet.{0}).map θ.op p.1)) t) = _
  rw [e, weight_map, realize_map]
  rfl

/-- The twisted path `t ↦ y(t) · c(p, t)`. -/
def twistPath {d m : ℕ} (σ : singBar G _⦋d + 1⦌) (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌)
    (y : C(Simp m, X)) : C(Simp m, X) :=
  ⟨fun t => C.act (y t) (twistK α C σ p t), C.cont.comp (y.continuous.prodMk (continuous_twistK α C σ p))⟩

/-- The twist of the fibre coordinate. -/
def twistF {d : ℕ} (σ : singBar G _⦋d + 1⦌) :
    ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) ⊗ TopCat.toSSet.obj (TopCat.of X) ⟶
      TopCat.toSSet.obj (TopCat.of X) where
  app m := ↾fun q => (PData.singEquiv X m.unop.len).symm
    (twistPath α C σ (m := m.unop.len) q.1 (PData.singEquiv X _ q.2))
  naturality {m m'} θ := by
    induction m using Opposite.rec with | op m =>
    induction m' using Opposite.rec with | op m' =>
    obtain ⟨n⟩ := m
    obtain ⟨n'⟩ := m'
    obtain ⟨θ⟩ := θ
    ext q
    apply (PData.singEquiv X n').injective
    refine ContinuousMap.ext fun t => ?_
    change (PData.singEquiv X n') ((PData.singEquiv X n').symm
        (twistPath α C σ (((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).map θ.op q.1)
          (PData.singEquiv X n' ((TopCat.toSSet.obj (TopCat.of X)).map θ.op q.2)))) t =
      (PData.singEquiv X n') ((TopCat.toSSet.obj (TopCat.of X)).map θ.op
        ((PData.singEquiv X n).symm (twistPath α C σ q.1 (PData.singEquiv X n q.2)))) t
    rw [Equiv.apply_symm_apply]
    erw [TopCat.toSSetObjEquivSet_naturality_apply]
    rw [Equiv.apply_symm_apply]
    change C.act _ (twistK α C σ (((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).map θ.op q.1) t) =
      C.act _ (twistK α C σ q.1 _)
    rw [twistK_map α C σ θ q.1 t]
    congr 1
    exact TopCat.toSSetObjEquivSet_naturality_apply θ q.2 t

/-- The twist `(p, y) ↦ (p, y · c)`. -/
def twistMap {d : ℕ} (σ : singBar G _⦋d + 1⦌) :
    ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) ⊗ TopCat.toSSet.obj (TopCat.of X) ⟶
      ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) ⊗ TopCat.toSSet.obj (TopCat.of X) :=
  lift (fst _ _) (twistF α C σ)

/-- **The face-`0` homotopy over `Δ[d + 1]`, through `K`.** -/
def faceZeroHK {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    ((Δ[d] : SSet.{0}) ⊗ TopCat.toSSet.obj (TopCat.of X)) ⊗ (Δ[1] : SSet.{0}) ⟶
      fibre (bundleProj α) σ :=
  pullback.lift (reassoc _ _ ≫ twistMap α C σ.1 ≫ (faceZeroQ σ.1).phi α hact)
    (fst _ _ ≫ fst _ _ ≫ SSet.stdSimplex.δ 0) (by
      rw [Category.assoc, Category.assoc, PData.phi_bundleProj, faceZeroQ_baseMap]
      simp only [twistMap, reassoc, Category.assoc, lift_fst_assoc])

theorem faceZeroHK_fst {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    faceZeroHK α hact C σ ≫ fstMap (bundleProj α) σ =
      reassoc _ _ ≫ twistMap α C σ.1 ≫ (faceZeroQ σ.1).phi α hact :=
  pullback.lift_fst _ _ _

theorem faceZeroHK_snd {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    faceZeroHK α hact C σ ≫ sndMap (bundleProj α) σ = fst _ _ ≫ fst _ _ ≫ SSet.stdSimplex.δ 0 :=
  pullback.lift_snd _ _ _

theorem faceZeroQ_phiSimplex_zero {d m : ℕ} (σ : singBar G _⦋d + 1⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) (hε : ∀ k, p.2 k = 0)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (faceZeroQ σ).phiSimplex α hact p ((PData.singEquiv X m).symm
        (twistPath α C σ p (PData.singEquiv X m y))) =
      (cellPData σ).phiSimplex α hact ((SSet.stdSimplex.δ 0).app _ p.1) y := by
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex, Equiv.apply_symm_apply]
    change α.act (C.act _ (nullFamily _ (weight p.2 t) _)) _ = _
    rw [weight_zero_of p.2 hε, nullFamily_zero, C.act_one]
    rfl
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE, faceZeroQ_base]

theorem faceZeroQ_phiSimplex_one {d m : ℕ} (σ : singBar G _⦋d + 1⦌)
    (p : ((Δ[d] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})) _⦋m⦌) (hε : ∀ k, p.2 k = 1)
    (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) :
    (faceZeroQ σ).phiSimplex α hact p ((PData.singEquiv X m).symm
        (twistPath α C σ p (PData.singEquiv X m y))) =
      (cellPData ((singBar G).δ 0 σ)).phiSimplex α hact p.1 y := by
  refine action_ext ?_ ?_
  · ext t
    rw [PData.x0_phiSimplex, PData.x0_phiSimplex, Equiv.apply_symm_apply]
    change α.act (C.act _ (nullFamily _ (weight p.2 t) _)) (Hs σ _ _) =
      α.act _ (Hs ((singBar G).δ 0 σ) (realize p.1 t) (p.1 0))
    rw [weight_one_of p.2 hε, nullFamily_one, C.compat, C.compat, ← C.act_mul, ← map_inv,
      ← map_mul, Hs_face, realize_δ, δ_app_apply]
    rfl
  · rw [PData.phiSimplex, PData.phiSimplex, bundleProj_mkE, bundleProj_mkE, faceZeroQ_base,
      cellPData_base_δ]

theorem faceZeroHK_ι₀ {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1)) :
    SSet.ι₀ ≫ faceZeroHK α hact C σ =
      SSet.stdSimplex.δ 0 ▷ TopCat.toSSet.obj (TopCat.of X) ≫ cellPhi α hact σ := by
  refine fibre_hom_ext _ σ ?_ ?_
  · rw [Category.assoc, Category.assoc, faceZeroHK_fst, cellPhi_fst]
    ext m q
    induction m using Opposite.rec with | op m =>
    exact faceZeroQ_phiSimplex_zero α hact C σ.1 (m := m.len) _
      (fun k => SSet.ι₀_app_snd_apply q.1 k) q.2
  · rw [Category.assoc, Category.assoc, faceZeroHK_snd, cellPhi_snd,
      whiskerRight_fst, ← Category.assoc, SSet.ι₀_fst, Category.id_comp]

theorem faceZeroHK_ι₁ {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1))
    (τ : (singBar G).nonDegenerate d) (hτ : τ.1 = (singBar G).δ 0 σ.1) :
    SSet.ι₁ ≫ faceZeroHK α hact C σ = cellPhi α hact τ ≫ fibreFaceMap (bundleProj α) σ τ 0 hτ := by
  refine fibre_hom_ext _ σ ?_ ?_
  · rw [Category.assoc, Category.assoc, faceZeroHK_fst, fibreFaceMap_comp_fst,
      cellPhi_fst, hτ]
    ext m q
    induction m using Opposite.rec with | op m =>
    exact faceZeroQ_phiSimplex_one α hact C σ.1 (m := m.len) _
      (fun k => SSet.ι₁_app_snd_apply q.1 k) q.2
  · rw [Category.assoc, Category.assoc, faceZeroHK_snd, fibreFaceMap_comp_snd,
      ← Category.assoc (cellPhi α hact τ), cellPhi_snd, ← Category.assoc, SSet.ι₁_fst,
      Category.id_comp]

/-- **Compatibility with the face `δ 0` up to a homotopy over `Δ[d + 1]`**, for any `G`. -/
def faceZeroOverHomotopyK {d : ℕ} (σ : (singBar G).nonDegenerate (d + 1))
    (τ : (singBar G).nonDegenerate d) (hτ : τ.1 = (singBar G).δ 0 σ.1) :
    OverHomotopy (sndMap (bundleProj α) σ) (fst _ _ ≫ SSet.stdSimplex.δ 0)
      (SSet.stdSimplex.δ 0 ▷ TopCat.toSSet.obj (TopCat.of X) ≫ cellPhi α hact σ)
      (cellPhi α hact τ ≫ fibreFaceMap (bundleProj α) σ τ 0 hτ) :=
  ⟨mkHomotopy (faceZeroHK α hact C σ) (faceZeroHK_ι₀ α hact C σ) (faceZeroHK_ι₁ α hact C σ τ hτ),
    faceZeroHK_snd α hact C σ⟩

/-- **The cell trivialization of `B(G, X) ⟶ B_sing G`**, for any `G` whose action on `X` extends
to a path-connected group. -/
def barCellTrivK : CellTriv (bundleProj α) (TopCat.toSSet.obj (TopCat.of X)) where
  phi σ := cellPhi α hact σ
  psi σ := cellPsi α hact σ
  phi_psi σ := cellPhi_cellPsi α hact σ
  psi_phi σ := cellPsi_cellPhi α hact σ
  phi_snd σ := cellPhi_snd α hact σ
  face σ τ i hτ hi := cellPhi_face α hact σ τ i hτ hi
  face_zero σ τ hτ := ⟨faceZeroOverHomotopyK α hact C σ τ hτ⟩
  incl _ := fibIncl' α hact
  edge σ := ⟨mkHomotopy (frameEdgeH α hact σ.1) (frameEdgeH_ι₀ α hact σ.1)
    (frameEdgeH_ι₁ α hact σ)⟩

end FaceZero

end StableAdams.ConnectiveComplexKTheory
