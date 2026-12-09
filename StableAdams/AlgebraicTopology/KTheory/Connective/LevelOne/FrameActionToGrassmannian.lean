module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.MappingCategory
public import StableAdams.Topology.Grassmannian.Infinite
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CommaNerveCriterion
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.FrameActionToBar
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.Quasicategory.Core.Components
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The right leg `W_n → Sing G∞(n)` of the classifying comparison

* `idCat Y`: the identity internal category of a CGWH space `Y` (objects and arrows `Y`, every arrow an identity);
  its strings are constant (`idCat_obj_eq`), each level is homeomorphic to `Y` (`idLevelHomeo`), and its singular
  nerve is `Sing Y` (**`idSingIso`**, natural in all simplicial operators);
* `qFunctor n`: the continuous internal functor `F∞(n) ⋊ U(n) → idCat G∞(n)` induced by `q∞`;
* `exists_transition`: two continuous lifts of the same map `Δᵐ → G∞(n)` differ by a unique continuous
  `Δᵐ → U(n)` (via a common finite stage and `transition`); `actInf_unique` (freeness);
* the comma category of `mapFun (qFunctor n)` over every object has a terminal object (a chosen lift, by
  `exists_liftInf_simplex`), so its nerve is weakly contractible (`nerve_terminal_weak`), hence each row map
  is a weak equivalence (Theorem A, `comma_nerve_weak_equivalence_criterion`, and the row isomorphisms
  `rowIso`), hence **`isWeakEquivalence_rightLeg`**: `(qFunctor n).singNerveMap` is a Kan–Quillen weak equivalence
  (diagonal invariance `diag_weakEquivalence_of_levelwise_inner`);
* **`classifyingComparison n`**: the zigzag `singBar U(n) ← W_n → Sing G∞(n)` with both legs weak equivalences.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology TopologicalSpace StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.ContArrowCat Matrix

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### The identity internal category of a space -/

section IdCat

variable (Y : Type) [TopologicalSpace Y] [UCompactlyGeneratedSpace.{0} Y] [T2Space Y]

/-- **The identity internal category** of `Y`. -/
def idCat : ContArrowCat.{0} where
  Ob := Y
  Mor := Y
  src := id
  tgt := id
  ident := id
  comp f _ _ := f
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ h := h
  ident_comp _ := rfl
  comp_ident _ := rfl
  assoc _ _ _ _ _ := rfl
  cgOb := inferInstance
  cgMor := inferInstance
  whOb := isWeakHausdorff_of_t2 _
  whMor := isWeakHausdorff_of_t2 _
  continuous_src := continuous_id
  continuous_tgt := continuous_id
  continuous_ident := continuous_id
  continuous_comp := by
    have h1 : Continuous fun p : {p : Y × Y // p.1 = p.2} => p.1.1 := continuous_fst.comp continuous_subtype_val
    exact @Continuous.comp _ _ _ (compactlyGenerated.{0} _) _ _ id (fun p : {p : Y × Y // p.1 = p.2} => p.1.1) h1
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit _)

variable {Y}

theorem idCat_obj_eq {k : ℕ} (F : (idCat Y).Level k) (i : Fin (k + 1)) : (F.obj i : Y) = F.obj 0 := by
  have h := (F.map (homOfLE (Fin.zero_le i)) : ArrowCat.Hom _ _ _)
  exact h.tgt_eq.symm.trans h.src_eq

theorem idCat_level_eq {k : ℕ} (F : (idCat Y).Level k) : F = (idCat Y).constString (F.obj 0) k := by
  apply (idCat Y).coords_injective k
  refine Prod.ext (funext fun i => idCat_obj_eq F i) (funext fun i => ?_)
  change ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = F.obj 0
  exact (((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq).trans (idCat_obj_eq F _)

theorem continuous_constString (k : ℕ) : Continuous fun y : Y => (idCat Y).constString y k := by
  rw [continuous_toLevel_iff]
  exact (continuous_pi fun _ => continuous_id).prodMk (continuous_pi fun _ => continuous_id)

/-- **Each level of the identity category is `Y`.** -/
def idLevelHomeo (k : ℕ) : (idCat Y).Level k ≃ₜ Y where
  toFun F := F.obj 0
  invFun y := (idCat Y).constString y k
  left_inv F := (idCat_level_eq F).symm
  right_inv _ := rfl
  continuous_toFun := continuous_obj 0
  continuous_invFun := continuous_constString k

/-- The level equivalence `Sing_m(N_m idCat Y) ≃ Sing_m Y`. -/
def idSingEquiv (Δ : SimplexCategoryᵒᵖ) :
    (idCat Y).singNerve.obj Δ ≃ (TopCat.toSSet.obj (TopCat.of Y)).obj Δ :=
  (TopCat.toSSetObjEquiv _ Δ).trans
    (((Homeomorph.refl _).continuousMapCongr (idLevelHomeo (Y := Y) Δ.unop.len)).trans
      (TopCat.toSSetObjEquiv (TopCat.of Y) Δ).symm)

/-- **The singular nerve of the identity category is `Sing Y`.** -/
def idSingIso : (idCat Y).singNerve ≅ TopCat.toSSet.obj (TopCat.of Y) :=
  NatIso.ofComponents (fun Δ => (idSingEquiv Δ).toIso) fun {Δ Δ'} θ => by
    ext σ
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) Δ').injective
    apply ContinuousMap.ext
    intro t
    exact idCat_obj_eq (Y := Y) _ _

end IdCat

/-! ### Freeness and continuous transitions on `F∞(n)` -/

variable {n : ℕ}

theorem stgF_injective (n N : ℕ) : Function.Injective (stgF n N) := fun _ _ h =>
  padF_injective n N (congrArg Subtype.val h)

theorem stgG_injective (n N : ℕ) : Function.Injective (stgG n N) := fun _ _ h =>
  padG_injective n N (congrArg Subtype.val h)

/-- **The action on `F∞(n)` is free.** -/
theorem actInf_unique (V : Finf n) (u v : UG (Fin n)) (h : actInf V u = actInf V v) : u = v := by
  obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
  rw [actInf_stg, actInf_stg] at h
  exact act_unique W u v (stgF_injective n N h)

/-- Two compact families of infinite frames lie in a common stage. -/
theorem exists_liftF₂ {K : Type} [TopologicalSpace K] [CompactSpace K] (L L' : C(K, Finf n)) :
    ∃ (N : ℕ) (g g' : C(K, Frame n N)), (∀ t, stgF n N (g t) = L t) ∧ ∀ t, stgF n N (g' t) = L' t := by
  obtain ⟨N₁, g₁, h₁⟩ := exists_liftF_of_compact L
  obtain ⟨N₂, g₂, h₂⟩ := exists_liftF_of_compact L'
  have hit : ∀ (N k : ℕ) (V : Frame n N), stgF n (N + k) (Union.aIt (fun N => (aF : Frame n N → Frame n (N + 1))) N k V) =
      stgF n N V := fun N k V => Subtype.ext (Union.pad_aIt (X := fun N => ↥(Frame n N))
    (fun N => (aF : Frame n N → Frame n (N + 1))) (fun N V => padF_aF V) N k V)
  have hc : ∀ N k, Continuous (Union.aIt (fun N => (aF : Frame n N → Frame n (N + 1))) N k) := fun N k =>
    (Union.isClosedEmbedding_aIt (X := fun N => ↥(Frame n N)) (fun N => (aF : Frame n N → Frame n (N + 1)))
      (fun N => isClosedEmbedding_aF) N k).continuous
  rcases le_total N₁ N₂ with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨N₁ + k, ⟨_, (hc N₁ k).comp g₁.continuous⟩, g₂, fun t => (hit _ _ _).trans (h₁ t), h₂⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨N₂ + k, g₁, ⟨_, (hc N₂ k).comp g₂.continuous⟩, h₁, fun t => (hit _ _ _).trans (h₂ t)⟩

/-- **Continuous transitions**: two continuous lifts of the same compact family differ by a continuous family of
unitaries. -/
theorem exists_transition {K : Type} [TopologicalSpace K] [CompactSpace K] (L L' : C(K, Finf n))
    (h : ∀ t, qInf (L t) = qInf (L' t)) : ∃ u : C(K, UG (Fin n)), ∀ t, actInf (L t) (u t) = L' t := by
  obtain ⟨N, g, g', hg, hg'⟩ := exists_liftF₂ L L'
  have hq : ∀ t, q (g t) = q (g' t) := fun t => stgG_injective n N (by
    rw [← qInf_stg, ← qInf_stg, hg, hg']; exact h t)
  refine ⟨⟨fun t => transition (g t) (g' t) (hq t), ?_⟩, fun t => ?_⟩
  · change Continuous fun t => (⟨(g t).1ᴴ * (g' t).1, transition_mem _ _ (hq t)⟩ : UG (Fin n))
    exact ((continuous_subtype_val.comp g.continuous).matrix_conjTranspose.matrix_mul
      (continuous_subtype_val.comp g'.continuous)).subtype_mk _
  · change actInf (L t) (transition (g t) (g' t) (hq t)) = L' t
    rw [← hg, actInf_stg, act_transition, hg']

/-! ### The internal functor induced by `q∞` -/

/-- **The internal functor `F∞(n) ⋊ U(n) → idCat G∞(n)` induced by `q∞`.** -/
def qFunctor (n : ℕ) : ContArrowFunctor (frameAction n).actionCat (idCat (Ginf n)) where
  obMap := qInf
  morMap p := qInf (show Finf n × UG (Fin n) from p).1
  continuous_obMap := continuous_qInf
  continuous_morMap := continuous_qInf.comp (continuous_fst.comp continuous_kspace_val)
  src_morMap _ := rfl
  tgt_morMap p := (qInf_actInf _ _).symm
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-! ### The comma categories -/

section Comma

variable (n : ℕ) (m : ℕ)

instance subsingleton_idHom (a b : MapObj (idCat (Ginf n)) (Dm m)) : Subsingleton (a ⟶ b) :=
  ⟨fun g h => mapHom_ext fun t => (g.src_eq t).trans (h.src_eq t).symm⟩

theorem idHom_val (a b : MapObj (idCat (Ginf n)) (Dm m)) (g : a ⟶ b) (t : Dm m) :
    a.f t = b.f t :=
  ((MapHom.src_eq g t).symm).trans (MapHom.tgt_eq g t)

/-- The functor of mapping categories induced by `q∞`. -/
abbrev qMapFun : MapObj (frameAction n).actionCat (Dm m) ⥤ MapObj (idCat (Ginf n)) (Dm m) :=
  mapFun (qFunctor n)

/-- A chosen lift of an object of the target mapping category. -/
theorem exists_lift_obj (b : MapObj (idCat (Ginf n)) (Dm m)) :
    ∃ L : C(Dm m, Finf n), ∀ t, qInf (L t) = b.f t :=
  exists_liftInf_simplex b.f

/-- The arrow `(L, u) : L ⟶ L u` of the mapping category of the action category. -/
def actArrow (L L' : C(Dm m, Finf n)) (u : C(Dm m, UG (Fin n))) (hu : ∀ t, actInf (L t) (u t) = L' t) :
    (⟨L⟩ : MapObj (frameAction n).actionCat (Dm m)) ⟶ ⟨L'⟩ :=
  ⟨⟨fun t => (show KSpace (Finf n × UG (Fin n)) from (L t, u t)),
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (Dm m) (Finf n × UG (Fin n)) _).1 (L.continuous.prodMk u.continuous)⟩,
    fun _ => rfl, hu⟩

theorem terminal_comma (b : MapObj (idCat (Ginf n)) (Dm m)) :
    ∃ T : CostructuredArrow (qMapFun n m) b, Nonempty (IsTerminal T) := by
  obtain ⟨L₀, hL₀⟩ := exists_lift_obj n m b
  let h₀ : (qMapFun n m).obj ⟨L₀⟩ ⟶ b := ⟨b.f, fun t => (hL₀ t).symm, fun _ => rfl⟩
  refine ⟨CostructuredArrow.mk h₀, ⟨IsTerminal.ofUniqueHom (fun X => ?_) (fun X φ => ?_)⟩⟩
  · have hX : ∀ t, qInf (X.left.f t) = qInf (L₀ t) := fun t =>
      (idHom_val n m _ _ X.hom t).trans (hL₀ t).symm
    let u := Classical.choose (exists_transition X.left.f L₀ hX)
    have hu := Classical.choose_spec (exists_transition X.left.f L₀ hX)
    exact CostructuredArrow.homMk (actArrow n m X.left.f L₀ u hu) (Subsingleton.elim _ _)
  · apply CostructuredArrow.hom_ext
    apply mapHom_ext
    intro t
    have hX : ∀ t, qInf (X.left.f t) = qInf (L₀ t) := fun t =>
      (idHom_val n m _ _ X.hom t).trans (hL₀ t).symm
    have hu := Classical.choose_spec (exists_transition X.left.f L₀ hX)
    -- both arrows have source coordinate `X.left t`; their unitary coordinates agree by freeness
    set p := (φ.left : MapHom _ _ _ _).val t
    have hsrc : (show Finf n × UG (Fin n) from p).1 = X.left.f t := (φ.left : MapHom _ _ _ _).src_eq t
    have htgt : actInf (show Finf n × UG (Fin n) from p).1 (show Finf n × UG (Fin n) from p).2 = L₀ t :=
      (φ.left : MapHom _ _ _ _).tgt_eq t
    rw [hsrc] at htgt
    have := actInf_unique (X.left.f t) _ _ (htgt.trans (hu t).symm)
    change (show Finf n × UG (Fin n) from p) = (X.left.f t, Classical.choose (exists_transition X.left.f L₀ hX) t)
    exact Prod.ext hsrc this

/-- **Each comma category has a weakly contractible nerve.** -/
theorem comma_weak (b : MapObj (idCat (Ginf n)) (Dm m)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (CostructuredArrow (qMapFun n m) b))) := by
  obtain ⟨T, ⟨hT⟩⟩ := terminal_comma n m b
  have h := StableAdams.SectionedFibrationClassification.Core.nerve_terminal_weak hT
  convert h using 1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Each row map is a weak equivalence.** -/
theorem isWeakEquivalence_rowMap : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rowMap m (qFunctor n)) := by
  have hN : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (nerveMap (qMapFun n m)) :=
    StableAdams.ArithmeticFractureSquare.CommaNerve.comma_nerve_weak_equivalence_criterion _ (comma_weak n m)
  have e : rowMap m (qFunctor n) = (rowIso _ m).hom ≫ nerveMap (qMapFun n m) ≫ (rowIso _ m).inv := by
    rw [← Category.assoc, ← rowIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    (hN.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

end Comma

/-- **The right leg `W_n → Sing_nerve(idCat G∞(n))` is a Kan–Quillen weak equivalence.** -/
theorem isWeakEquivalence_rightLeg (n : ℕ) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (qFunctor n).singNerveMap := by
  rw [singNerveMap_eq_gammaDiag]
  refine StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise_inner _ fun m => ?_
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ p =>
  exact isWeakEquivalence_rowMap n p

/-- The right leg followed by the singular-nerve identification `Sing_nerve(idCat G∞(n)) ≅ Sing G∞(n)`. -/
def rightLeg (n : ℕ) : (frameAction n).actionCat.singNerve ⟶ TopCat.toSSet.obj (TopCat.of (Ginf n)) :=
  (qFunctor n).singNerveMap ≫ idSingIso.hom

theorem isWeakEquivalence_rightLeg' (n : ℕ) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rightLeg n) :=
  (isWeakEquivalence_rightLeg n).comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

/-- **The classifying comparison** `singBar U(n) ← W_n → Sing G∞(n)`, both legs Kan–Quillen weak equivalences. -/
theorem classifyingComparison (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (bundleProj (frameAction n)) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rightLeg n) :=
  ⟨isWeakEquivalence_bundleProj_frame n, isWeakEquivalence_rightLeg' n⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
