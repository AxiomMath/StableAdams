module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.HomologySphereFiber
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.CoordinateSphere
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Euler class detected by a subgroup

Let a path-connected group `G` act on a homology `m`-sphere `X`, and let `H ⊆ G` be a
path-connected subgroup.  The inclusion induces a map of bar bundles
`B(H, X) ⟶ B(G, X)` over `B_sing H ⟶ B_sing G`, which is the identity on the fibre over the vertex.
By naturality of the transgression `E²_{m+1,0} → E²_{0,m}`, if `H_m(B(H, X)) = 0` then some class
of `H_{m+1}(B_sing H)` has image in `H_{m+1}(B_sing G)` outside the image of
`H_{m+1}(B(G, X))` (`exists_not_mem_range_bundleProj`).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

namespace StableAdams.ConnectiveComplexKTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]

/-! ### The fibre over the vertex -/

theorem pprod_one_fun {n : ℕ} (j : Fin (n + 1)) : ActionLevel.H (fun _ : Fin n => (1 : G)) j = 1 := by
  induction j using Fin.induction with
  | zero => exact ContRightAction.pprod_zero _
  | succ i ih =>
    change ContRightAction.pprod _ i.succ = 1
    rw [ContRightAction.pprod_succ]
    change ContRightAction.pprod _ i.castSucc * 1 = 1
    rw [mul_one]
    exact ih

theorem labs_map_vertex {m : ℕ} (s : ⦋m⦌ ⟶ ⦋0⦌) (τ : singBar G _⦋0⦌) (t : Simp m) :
    labs G ((singBar G).map s.op τ) t = fun _ => 1 := by
  refine PData.labels_eq_of_pprod fun k => ?_
  haveI : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [pprod_labs_map, pprod_one_fun, Subsingleton.elim (s.toOrderHom 0) 0,
    Subsingleton.elim (s.toOrderHom k) 0, inv_mul_cancel]

/-- The vertex of `B_sing G`. -/
def barVertex (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SequentialSpace G] [T2Space G] : singBar G _⦋0⦌ :=
  (sEquiv (barCat G) 0).symm (ContinuousMap.const _ ((pointAction G).toLevel (PUnit.unit, fun i => i.elim0)))

variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)

theorem mem_fil_one_iff {m : ℕ} (e : α.actionCat.singNerve _⦋m⦌) :
    e ∈ (fil (bundleProj α) 1).obj (op ⦋m⦌) ↔ ∀ t, labs G ((bundleProj α).app _ e) t = fun _ => 1 := by
  rw [mem_fil_iff_exists]
  constructor
  · rintro ⟨e', he', s, τ, h⟩ t
    obtain rfl : e' = 0 := by omega
    rw [← h]
    exact labs_map_vertex s τ t
  · intro h
    refine ⟨0, zero_lt_one, SimplexCategory.const _ _ 0, barVertex G, ?_⟩
    exact bar_ext fun t => by rw [labs_map_vertex, h]

/-! ### The subgroup square -/

variable (hact : Continuous fun p : X × G => α.act p.1 p.2) (H : Subgroup G) [SequentialSpace H]

/-- The map `B(H, X) ⟶ B(G, X)` induced by the inclusion. -/
abbrev subMap : (subAction α hact H).actionCat.singNerve ⟶ α.actionCat.singNerve :=
  actMap (subAction α hact H) α id continuous_id H.subtype continuous_subtype_val (fun _ _ => rfl)

theorem subMap_sq : subMap α hact H ≫ bundleProj α =
    bundleProj (subAction α hact H) ≫ singBarMap H.subtype continuous_subtype_val := rfl

theorem labs_subMap {m : ℕ} (e : (subAction α hact H).actionCat.singNerve _⦋m⦌) (t : Simp m) :
    labs G ((bundleProj α).app _ ((subMap α hact H).app _ e)) t =
      fun i => (labs H ((bundleProj (subAction α hact H)).app _ e) t i : G) := rfl

theorem subMap_injective {m : ℕ} :
    Function.Injective ((subMap α hact H).app (op ⦋m⦌)) := by
  intro e e' h
  refine action_ext ?_ (bar_ext fun t => funext fun i => Subtype.ext ?_)
  · ext t
    have := congrArg (fun z => x0 z t) h
    exact this
  · have := congrArg (fun z => labs G ((bundleProj α).app _ z) t i) h
    simpa only [labs_subMap] using this

/-- The `0`-th stage of a skeletal filtration is empty. -/
theorem fil_zero_empty {A B : SSet.{0}} (f : A ⟶ B) (n : SimplexCategoryᵒᵖ)
    (x : ((fil f 0 : A.Subcomplex) : SSet).obj n) : False := by
  obtain ⟨y, hy⟩ := x
  rw [fil_zero] at hy
  exact hy

theorem isIso_of_bijective_app {A B : SSet.{0}} (f : A ⟶ B)
    (h : ∀ n, Function.Bijective (f.app n)) : IsIso f := by
  have : ∀ n, IsIso (f.app n) := fun n => (isIso_iff_bijective (f.app n)).2 (h n)
  exact NatIso.isIso_of_isIso_app f

theorem isIso_filMap_zero :
    IsIso (filMap (subMap α hact H) (fil_le_preimage_fil (bundleProj (subAction α hact H))
      (bundleProj α) (subMap α hact H) (singBarMap H.subtype continuous_subtype_val)
        (subMap_sq α hact H)) 0) := by
  refine isIso_of_bijective_app _ fun n => ⟨fun x => (fil_zero_empty _ n x).elim,
    fun y => (fil_zero_empty _ n y).elim⟩

theorem isIso_filMap_one :
    IsIso (filMap (subMap α hact H) (fil_le_preimage_fil (bundleProj (subAction α hact H))
      (bundleProj α) (subMap α hact H) (singBarMap H.subtype continuous_subtype_val)
        (subMap_sq α hact H)) 1) := by
  refine isIso_of_bijective_app _ fun n => ?_
  induction n using Opposite.rec with | op n =>
  obtain ⟨m⟩ := n
  refine ⟨fun x y h => Subtype.ext (subMap_injective α hact H
    (congrArg Subtype.val h)), fun y => ?_⟩
  have hy := (mem_fil_one_iff α y.1).1 y.2
  let b : singBar H _⦋m⦌ := (singBar H).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op (barVertex H)
  let e : (subAction α hact H).actionCat.singNerve _⦋m⦌ := mkE (x0 y.1) b
  have he : (subMap α hact H).app _ e = y.1 := by
    refine action_ext ?_ (bar_ext fun t => ?_)
    · ext t
      change x0 e t = _
      rw [x0_mkE]
    · rw [labs_subMap, bundleProj_mkE, hy t, labs_map_vertex]
      rfl
  refine ⟨⟨e, (mem_fil_one_iff _ e).2 fun t => ?_⟩, Subtype.ext he⟩
  rw [bundleProj_mkE, labs_map_vertex]

/-! ### Column `0` and row `0` of the map of spectral sequences -/

theorem E2Map_congr {X₁ X₂ : SSet.{0}} {φ₁ φ₂ : X₁ ⟶ X₂} (h : φ₁ = φ₂)
    {fil₁ : ℕ → X₁.Subcomplex} {fil₂ : ℕ → X₂.Subcomplex} (hm₁ : Monotone fil₁)
    (hm₂ : Monotone fil₂) (h₁ : ∀ d, fil₁ d ≤ (fil₂ d).preimage φ₁)
    (h₂ : ∀ d, fil₁ d ≤ (fil₂ d).preimage φ₂) (p q : ℕ) :
    E2Map ratCoeff φ₁ hm₁ hm₂ h₁ p q = E2Map ratCoeff φ₂ hm₁ hm₂ h₂ p q := by
  subst h; rfl

section Square

variable [PathConnectedSpace G] [PathConnectedSpace H]

theorem isIso_stagePairMap_zero :
    IsIso (stagePairMap (hmono := fil_mono (bundleProj (subAction α hact H)))
      (hmono' := fil_mono (bundleProj α)) (subMap α hact H)
      (fil_le_preimage_fil (bundleProj (subAction α hact H)) (bundleProj α) (subMap α hact H)
        (singBarMap H.subtype continuous_subtype_val) (subMap_sq α hact H)) 0) := by
  let l := filMap (subMap α hact H) (fil_le_preimage_fil (bundleProj (subAction α hact H))
    (bundleProj α) (subMap α hact H) (singBarMap H.subtype continuous_subtype_val)
      (subMap_sq α hact H)) 0
  let r := filMap (subMap α hact H) (fil_le_preimage_fil (bundleProj (subAction α hact H))
    (bundleProj α) (subMap α hact H) (singBarMap H.subtype continuous_subtype_val)
      (subMap_sq α hact H)) 1
  have h0 : IsIso l := isIso_filMap_zero α hact H
  have h1 : IsIso r := isIso_filMap_one α hact H
  have hw := homOfLE_filMap_comm (subMap α hact H) (fil_le_preimage_fil
    (bundleProj (subAction α hact H)) (bundleProj α) (subMap α hact H)
      (singBarMap H.subtype continuous_subtype_val) (subMap_sq α hact H))
    (fil_mono (bundleProj (subAction α hact H))) (fil_mono (bundleProj α)) (Nat.le_succ 0)
  refine ⟨SSetPair.homMk (@inv _ _ _ _ l h0) (@inv _ _ _ _ r h1) ?_, ?_, ?_⟩
  · change @inv _ _ _ _ l h0 ≫ SSet.Subcomplex.homOfLE (fil_mono _ (Nat.le_succ 0)) =
      SSet.Subcomplex.homOfLE (fil_mono _ (Nat.le_succ 0)) ≫ @inv _ _ _ _ r h1
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← hw, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · exact MorphismProperty.Arrow.Hom.ext (IsIso.hom_inv_id l) (IsIso.hom_inv_id r)
  · exact MorphismProperty.Arrow.Hom.ext (IsIso.inv_hom_id l) (IsIso.inv_hom_id r)

theorem E2MapSquare_zero_surjective (q : ℕ) :
    Function.Surjective (E2MapSquare ratCoeff (bundleProj (subAction α hact H)) (bundleProj α)
      (subMap α hact H) (singBarMap H.subtype continuous_subtype_val) (subMap_sq α hact H)
        0 q).hom := by
  have hi := isIso_stagePairMap_zero α hact H
  let φE := ExactCouple.ofSSetHomSquare ratCoeff (bundleProj (subAction α hact H)) (bundleProj α)
    (subMap α hact H) (singBarMap H.subtype continuous_subtype_val) (subMap_sq α hact H)
  have hf : IsIso (φE.fE 0 (0 + q)) :=
    (SSetPair.homologyFunctor ratCoeff (0 + q)).map_isIso _
  intro w
  obtain ⟨z, rfl⟩ := cycleClass_surjective _ w
  refine ⟨cycleClass _ ⟨inv (φE.fE 0 (0 + q)) z.1, LinearMap.mem_ker.2 rfl⟩, ?_⟩
  refine (φE.E2map_cycleClass 0 q _).trans (cycleClass_congr _ ?_)
  change (inv (φE.fE 0 (0 + q)) ≫ φE.fE 0 (0 + q)) z.1 = z.1
  rw [IsIso.inv_hom_id]
  rfl

variable [hF0 : IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet X))
  ratCoeff 0)]

theorem E2MapSquare_row0 (p : ℕ) :
    E2MapSquare ratCoeff (bundleProj (subAction α hact H)) (bundleProj α) (subMap α hact H)
        (singBarMap H.subtype continuous_subtype_val) (subMap_sq α hact H) p 0 ≫
        ((barCellTriv α hact).row0Iso ratCoeff p).hom =
      ((barCellTriv (subAction α hact H) (continuous_subAction α hact H)).row0Iso
        ratCoeff p).hom ≫ SSet.homologyMap (singBarMap H.subtype continuous_subtype_val) ratCoeff p := by
  let fH := bundleProj (subAction α hact H)
  let fG := bundleProj α
  let ψ := singBarMap H.subtype continuous_subtype_val
  have hnat := edgeBase_E2MapSquare ratCoeff (𝟙 (singBar H)) (𝟙 (singBar G)) ψ ψ rfl p
  have hnat' : (skelEdgeBaseIso ratCoeff (singBar H) p).hom ≫
      E2MapSquare ratCoeff (𝟙 (singBar H)) (𝟙 (singBar G)) ψ ψ rfl p 0 =
        SSet.homologyMap ψ ratCoeff p ≫ (skelEdgeBaseIso ratCoeff (singBar G) p).hom := by
    rw [skelEdgeBaseIso_hom, skelEdgeBaseIso_hom]
    exact hnat.symm
  have e1 := (E2Map_comp ratCoeff (subMap α hact H) (fil_mono fH) (fil_mono fG)
    (fil_le_preimage_fil fH fG (subMap α hact H) ψ (subMap_sq α hact H)) (fil_mono (𝟙 _)) fG
    (fil_le_preimage_fil fG (𝟙 _) fG (𝟙 _) rfl)
    (fil_le_preimage_fil fH (𝟙 _) (subMap α hact H ≫ fG) ψ (by rw [subMap_sq]; rfl)) p 0).symm
  have e2 := E2Map_congr (subMap_sq α hact H) (fil_mono fH) (fil_mono (𝟙 (singBar G)))
    (fil_le_preimage_fil fH (𝟙 _) (subMap α hact H ≫ fG) ψ (by rw [subMap_sq]; rfl))
    (fil_le_preimage_fil fH (𝟙 _) (fH ≫ ψ) ψ rfl) p 0
  have e3 := E2Map_comp ratCoeff fH (fil_mono fH) (fil_mono (𝟙 (singBar H)))
    (fil_le_preimage_fil fH (𝟙 _) fH (𝟙 _) rfl) (fil_mono (𝟙 (singBar G))) ψ
    (fil_le_preimage_fil (𝟙 _) (𝟙 _) ψ ψ rfl) (fil_le_preimage_fil fH (𝟙 _) (fH ≫ ψ) ψ rfl) p 0
  have e4 : E2MapSquare ratCoeff (𝟙 (singBar H)) (𝟙 (singBar G)) ψ ψ rfl p 0 ≫
      (skelEdgeBaseIso ratCoeff (singBar G) p).inv =
        (skelEdgeBaseIso ratCoeff (singBar H) p).inv ≫ SSet.homologyMap ψ ratCoeff p := by
    rw [Iso.eq_inv_comp, ← Category.assoc, hnat', Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [CellTriv.row0Iso, Iso.trans_hom, asIso_hom, Iso.symm_hom]
  calc _ = (E2MapSquare ratCoeff fH fG (subMap α hact H) ψ (subMap_sq α hact H) p 0 ≫
        E2MapSquare ratCoeff fG (𝟙 _) fG (𝟙 _) rfl p 0) ≫
          (skelEdgeBaseIso ratCoeff (singBar G) p).inv := by rw [Category.assoc]
    _ = (E2MapSquare ratCoeff fH (𝟙 _) fH (𝟙 _) rfl p 0 ≫
        E2MapSquare ratCoeff (𝟙 (singBar H)) (𝟙 (singBar G)) ψ ψ rfl p 0) ≫
          (skelEdgeBaseIso ratCoeff (singBar G) p).inv := by
      congr 1
      exact e1.trans (e2.trans e3)
    _ = _ := by rw [Category.assoc, e4, Category.assoc]

end Square

/-! ### Connectedness of selected bars -/

section Connected

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [SequentialSpace K]
  [T2Space K]

instance : Subsingleton (singBar K _⦋0⦌) :=
  ⟨fun b b' => bar_ext fun _ => funext fun i => i.elim0⟩

instance isConnected_singBar : (singBar K).IsConnected := by
  rw [SSet.isConnected_iff]
  refine ⟨⟨fun a b => ?_⟩, ⟨barVertex K⟩⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  rw [Subsingleton.elim x y]

/-- `H_0(B_sing K; ℚ) ≅ ℚ`. -/
def homologyZeroIso : (singBar K).homology ratCoeff 0 ≅ ratCoeff :=
  asIso ((singBar K).homology₀ε ratCoeff)

end Connected

/-! ### The Euler class -/

section EulerClass

variable [PathConnectedSpace G] [PathConnectedSpace H]
  [hF0 : IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet X))
    ratCoeff 0)]
  (n : ℕ) (hz : ∀ q, q ≠ 0 → q ≠ n + 1 → IsZero ((fibreSSet X).homology ratCoeff q))
  (hm : (fibreSSet X).homology ratCoeff (n + 1) ≅ ratCoeff)

include hz in
theorem transV {Y : Type} [TopologicalSpace Y] {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [SequentialSpace K] [T2Space K] [PathConnectedSpace K]
    (β : ContRightAction X K) (hβ : Continuous fun p : X × K => β.act p.1 p.2) :
    ∀ p s, p + s = n + 1 + 1 → 2 ≤ p → p ≤ n + 1 →
      IsZero (E2 ratCoeff (fil (bundleProj β)) (fil_mono (bundleProj β)) p s) :=
  fun p s hps hp hp' => isZero_bE2 β hβ s (hz s (by omega) (by omega)) p

include hz in
theorem transV' {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [SequentialSpace K] [T2Space K] [PathConnectedSpace K]
    (β : ContRightAction X K) (hβ : Continuous fun p : X × K => β.act p.1 p.2) :
    ∀ a b, a + b = n + 1 → 1 ≤ a → 1 ≤ b →
      IsZero (E2 ratCoeff (fil (bundleProj β)) (fil_mono (bundleProj β)) a b) :=
  fun a b hab ha hb => isZero_bE2 β hβ b (hz b (by omega) (by omega)) a

include hz hm hF0 in
/-- **The Euler class is detected by the subgroup.**  If `H_{n+1}(B(H, X)) = 0`, then the image of
`H_{n+2}(B_sing H) → H_{n+2}(B_sing G)` is not contained in the image of
`H_{n+2}(B(G, X)) → H_{n+2}(B_sing G)`. -/
theorem exists_not_mem_range_bundleProj
    (hE : IsZero ((subAction α hact H).actionCat.singNerve.homology ratCoeff (n + 1))) :
    ∃ x : ratH (singBar H) (n + 1 + 1),
      ∀ z : ratH α.actionCat.singNerve (n + 1 + 1),
        SSet.homologyMap (bundleProj α) ratCoeff (n + 1 + 1) z ≠
          SSet.homologyMap (singBarMap H.subtype continuous_subtype_val) ratCoeff (n + 1 + 1) x := by
  let β := subAction α hact H
  have hβ := continuous_subAction α hact H
  let fH := bundleProj β
  let fG := bundleProj α
  let φ := subMap α hact H
  let ψ := singBarMap H.subtype continuous_subtype_val
  have hsq : φ ≫ fG = fH ≫ ψ := subMap_sq α hact H
  let CH := FilteredCouple.ofSSet ratCoeff (fil fH) (fil_mono fH) (fil_zero fH) (fil_hfil fH)
  let CG := FilteredCouple.ofSSet ratCoeff (fil fG) (fil_mono fG) (fil_zero fG) (fil_hfil fG)
  have hV := transV n hz (Y := X) β hβ
  have hV' := transV' n hz β hβ
  have hW := transV n hz (Y := X) α hact
  have hW' := transV' n hz α hact
  let τH := CH.transgression n hV hV'
  let τG := CG.transgression n hW hW'
  -- `τH` is onto the nonzero line `E²_{0,n+1}`
  have hrange : LinearMap.range τH.hom = ⊤ := by
    rw [CH.range_transgression n hV hV', LinearMap.ker_eq_top]
    haveI : Subsingleton (CH.H (n + 1)) := ModuleCat.subsingleton_of_isZero hE
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  let eH := bE2Iso β hβ (n + 1) hm 0 ≪≫ homologyZeroIso H
  let eG := bE2Iso α hact (n + 1) hm 0 ≪≫ homologyZeroIso G
  have hnt : ∃ w : CH.E2 0 (n + 1), w ≠ 0 := by
    refine ⟨eH.inv (1 : ℚ), fun h => one_ne_zero (α := ℚ) ?_⟩
    have h1 : eH.hom (eH.inv (1 : ℚ)) = (1 : ℚ) := by simp
    rw [h] at h1
    exact h1.symm.trans (map_zero eH.hom.hom)
  obtain ⟨w, hw⟩ := hnt
  obtain ⟨y, hy⟩ : ∃ y, τH y = w := by
    have : w ∈ LinearMap.range τH.hom := hrange ▸ Submodule.mem_top
    exact this
  -- the map on the line `E²_{0,n+1}` is injective
  let M0 := E2MapSquare ratCoeff fH fG φ ψ hsq 0 (n + 1)
  have hM0surj : Function.Surjective M0.hom := E2MapSquare_zero_surjective α hact H (n + 1)
  have hM0inj : Function.Injective M0.hom := by
    have h1 : Module.finrank ℚ (CH.E2 0 (n + 1)) = Module.finrank ℚ (CG.E2 0 (n + 1)) :=
      eH.toLinearEquiv.finrank_eq.trans eG.toLinearEquiv.finrank_eq.symm
    have : FiniteDimensional ℚ (CH.E2 0 (n + 1)) :=
      Module.Finite.equiv eH.symm.toLinearEquiv
    have : FiniteDimensional ℚ (CG.E2 0 (n + 1)) :=
      Module.Finite.equiv eG.symm.toLinearEquiv
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1).2 hM0surj
  let MN := E2MapSquare ratCoeff fH fG φ ψ hsq (n + 1 + 1) 0
  have hnat := transgression_E2Map ratCoeff φ (fil_mono fH) (fil_mono fG)
    (fil_le_preimage_fil fH fG φ ψ hsq) (fil_zero fH) (fil_zero fG) (fil_hfil fH) (fil_hfil fG) n
    hV hV' hW hW'
  have hτ : τG (MN y) ≠ 0 := by
    have := congrArg (fun f => f y) (congrArg ConcreteCategory.hom hnat)
    change τG (MN y) = M0 (τH y) at this
    rw [this, hy]
    intro h0
    exact hw (hM0inj (h0.trans (map_zero M0.hom).symm))
  refine ⟨((barCellTriv β hβ).row0Iso ratCoeff (n + 1 + 1)).hom y, fun z hz' => hτ ?_⟩
  -- `MN y` lies in the image of the edge map, which is the kernel of `τG`
  have hrow := E2MapSquare_row0 α hact H (n + 1 + 1)
  have hedge := (barCellTriv α hact).edgeBase_comp_row0Iso_hom ratCoeff (n + 1 + 1)
  have hMN : MN y = edgeBase ratCoeff (fil fG) (fil_mono fG) (fil_zero fG) (fil_hfil fG)
      (n + 1 + 1) z := by
    apply ((barCellTriv α hact).row0Iso ratCoeff (n + 1 + 1)).toLinearEquiv.injective
    change (MN ≫ ((barCellTriv α hact).row0Iso ratCoeff (n + 1 + 1)).hom) y =
      (edgeBase ratCoeff (fil fG) (fil_mono fG) (fil_zero fG) (fil_hfil fG) (n + 1 + 1) ≫
        ((barCellTriv α hact).row0Iso ratCoeff (n + 1 + 1)).hom) z
    rw [hedge, hrow]
    exact hz'.symm
  have hker : MN y ∈ LinearMap.ker τG.hom := by
    rw [CG.ker_transgression n hW hW', hMN]
    exact ⟨z, rfl⟩
  exact hker

end EulerClass

end StableAdams.ConnectiveComplexKTheory
