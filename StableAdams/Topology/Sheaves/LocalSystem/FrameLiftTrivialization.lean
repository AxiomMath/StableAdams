/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ConstantSheaf.ContinuousMapDiscreteGroup
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Trivialization of `F|_O` along any frame lift

Let `X` be a space and `σ : X ⟶ Tot(isoFrames G)` a continuous map into the isomorphism-frame
covering, with `p = σ ≫ q : X ⟶ O`. The unit `F|_O ⟶ q_* C(-, G)` followed by precomposition with `σ`
(**`precompSh`**) is a morphism `F|_O ⟶ p_* C(-, G)` (**`liftUnit`**), `x ↦ [w ↦ (σ w).2⁻¹ x_(p w)]`. Its adjunct

`liftTriv σ : p^* (F|_O) ⟶ C(-, G)`

is an **isomorphism** for discrete `G` (**`isIso_liftTriv`**): its stalk at `w` is the bijection
`F_(p w) ≅ C(-, G)_w` (**`bijective_liftStalk`**). No local-homeomorphism hypothesis on `σ` is needed: both sides
are locally constant near `w`. With `C(-, G) ≅` Mathlib's constant sheaf: **`liftIsoConst`**.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section precomp

variable {X Z : TopCat.{0}} (σ : X ⟶ Z) (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- **Precomposition with `σ`**, `C(-, G)_Z ⟶ σ_* C(-, G)_X`. -/
def precompSh : contGSh Z G ⟶ (oPush σ).obj (contGSh X G) :=
  ObjectProperty.homMk
    { app := fun _ => AddCommGrpCat.ofHom (ContinuousMap.compAddMonoidHom'
        ⟨fun w => ⟨σ w.1, w.2⟩, (σ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      naturality := fun _ _ _ => rfl }

end precomp

section generic

variable {Y : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} Y) (O : Opens Y) (Bs : Set (Opens Y))
  (hBs : ∀ U ∈ Bs, U ≤ O ∧ (U : Set Y).Nonempty)
  (hbasis : ∀ y ∈ O, ∀ W : Opens Y, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
  (S : Opens Y → Type) [∀ U, AddCommGroup (S U)] (φ : ∀ U, S U → F.1.obj (op U))
  (res : ∀ {U U' : Opens Y}, U' ≤ U → S U → S U')
  (hnat : ∀ (U U' : Opens Y) (h : U' ≤ U) (s : S U), φ U' (res h s) = F.1.map (homOfLE h).op (φ U s))
  (hbij : ∀ U ∈ Bs, ∀ (y : Y) (hy : y ∈ U), Function.Bijective (fun s => F.presheaf.germ U y hy (φ U s)))
  (hadd : ∀ U (a b : S U), φ U (a + b) = φ U a + φ U b)
  (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  {X : TopCat.{0}} (σ : X ⟶ (TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot))

/-- The restriction of `σ` to `p⁻¹ V ⟶ q⁻¹ V`. -/
def liftRes (V : Opens (TopCat.of O)) :
    C(((Opens.map (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G))).obj V : Set X), ((Opens.map (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)).obj V : Set (TopCat.of (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).Tot))) :=
  ⟨fun w' => ⟨σ w'.1, w'.2⟩, (σ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **The unit along a frame lift**, `F|_O ⟶ p_* C(-, G)` with `p = σ ≫ q`. -/
def liftUnit : traceTgt F O ⟶ (oPush (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G))).obj (contGSh X G) :=
  unitSheafMorph F O Bs hBs hbasis S φ res hnat hbij hadd G ≫ (oPush (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)).map (precompSh σ G)

/-- **The trivializing morphism along a frame lift**, `p^* (F|_O) ⟶ C(-, G)`. -/
def liftTriv : (oPull (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G))).obj (traceTgt F O) ⟶ contGSh X G :=
  ((oAdj (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G))).homEquiv _ _).symm (liftUnit F O Bs hBs hbasis S φ res hnat hbij hadd G σ)

/-- The stalk of `liftUnit` followed by `stalkPushforward`. -/
def liftStalk (w : X) :
    TopCat.Presheaf.stalk (traceTgt F O).obj ((σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) w) ⟶ TopCat.Presheaf.stalk (contGSh X G).obj w :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) w)).map (liftUnit F O Bs hBs hbasis S φ res hnat hbij hadd G σ).hom ≫
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) (contGSh X G).obj w

lemma liftStalk_germ (w : X) (V : Opens (TopCat.of O)) (hw : (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) w ∈ V) (x : F.1.obj (op (upOpen O V))) :
    liftStalk F O Bs hBs hbasis S φ res hnat hbij hadd G σ w (TopCat.Presheaf.germ (traceTgt F O).obj V ((σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) w) hw x) =
      (contGPresheaf X G).germ ((Opens.map (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G))).obj V) w hw ((unitCont F O Bs hBs hbasis S φ res hnat hbij hadd G V x).comp (liftRes F O Bs hBs hbasis S φ res hnat hbij hadd G σ V)) := by
  have h := ((reassoc_of% (TopCat.Presheaf.stalkFunctor_map_germ V ((σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) w) hw (liftUnit F O Bs hBs hbasis S φ res hnat hbij hadd G σ).hom))
    (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) (contGSh X G).obj w)).trans
    (congrArg ((liftUnit F O Bs hBs hbasis S φ res hnat hbij hadd G σ).hom.app (op V) ≫ ·)
      (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) (contGSh X G).obj V w hw))
  exact ConcreteCategory.congr_hom h x

variable [DiscreteTopology G]

/-- **The stalk of the unit along a frame lift is bijective**: `F_(p w) ≅ C(-, G)_w`. -/
theorem bijective_liftStalk (w : X) : Function.Bijective (liftStalk F O Bs hBs hbasis S φ res hnat hbij hadd G σ w).hom := by
  let e₁ : G ≃+ F.presheaf.stalk (σ w).1.1 := (σ w).2
  constructor
  · rw [injective_iff_map_eq_zero]
    intro γ hγ
    obtain ⟨V, hzV, x, rfl⟩ := TopCat.Presheaf.exists_germ_eq (traceTgt F O).obj γ
    have hγ' := (liftStalk_germ F O Bs hBs hbasis S φ res hnat hbij hadd G σ w V hzV x).symm.trans hγ
    have hzV' : w ∈ (Opens.map (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G))).obj V := hzV
    obtain ⟨W, hzW, iU, iV, he⟩ := (contGPresheaf X G).germ_eq w hzV' hzV' _ 0 (hγ'.trans (map_zero _).symm)
    have hval : ((unitCont F O Bs hBs hbasis S φ res hnat hbij hadd G V x).comp (liftRes F O Bs hBs hbasis S φ res hnat hbij hadd G σ V)) ⟨w, hzV⟩ = 0 := by
      have h1 := ContinuousMap.congr_fun (show (show C(W, G) from (contGPresheaf X G).map iU.op
          ((unitCont F O Bs hBs hbasis S φ res hnat hbij hadd G V x).comp (liftRes F O Bs hBs hbasis S φ res hnat hbij hadd G σ V))) =
        (show C(W, G) from (contGPresheaf X G).map iV.op 0) from he) ⟨w, hzW⟩
      rw [map_zero] at h1
      exact h1
    change e₁.symm (F.presheaf.germ (upOpen O V) (σ w).1.1 (mem_upOpen O V hzV) x) = 0 at hval
    have hg0 : F.presheaf.germ (upOpen O V) (σ w).1.1 (mem_upOpen O V hzV) x = 0 :=
      e₁.symm.map_eq_zero_iff.1 hval
    obtain ⟨W₁, hvW₁, i₁, i₂, he₁⟩ := F.presheaf.germ_eq (σ w).1.1 (mem_upOpen O V hzV) (mem_upOpen O V hzV) x 0
      (hg0.trans (map_zero _).symm)
    let W' : Opens (TopCat.of O) := ⟨Subtype.val ⁻¹' (W₁ : Set Y), W₁.isOpen.preimage continuous_subtype_val⟩ ⊓ V
    have hvW' : (σ w).1 ∈ W' := ⟨hvW₁, hzV⟩
    have hle : upOpen O W' ≤ W₁ := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw.1
    have h0 : (O.isOpenEmbedding.isOpenMap.functor.op ⋙ F.1).map (homOfLE inf_le_right : W' ⟶ V).op x = 0 := by
      change F.1.map (O.isOpenEmbedding.isOpenMap.functor.map (homOfLE inf_le_right : W' ⟶ V)).op x = 0
      have hc : F.1.map (O.isOpenEmbedding.isOpenMap.functor.map (homOfLE inf_le_right : W' ⟶ V)).op x =
          F.1.map (homOfLE hle).op (F.1.map i₁.op x) := by
        erw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
        rfl
      erw [hc]
      change F.1.map (homOfLE hle).op (F.presheaf.map i₁.op x) = 0
      rw [he₁, map_zero, map_zero]
    refine (TopCat.Presheaf.germ_res_apply (O.isOpenEmbedding.isOpenMap.functor.op ⋙ F.1)
      (homOfLE inf_le_right : W' ⟶ V) (σ w).1 hvW' x).symm.trans ?_
    erw [h0, map_zero]
    rfl
  · intro γ
    obtain ⟨W, hzW, f, rfl⟩ := (contGPresheaf X G).exists_germ_eq γ
    let f' : C(W, G) := f
    let g0 : G := f' ⟨w, hzW⟩
    obtain ⟨N, hN, hvN, -⟩ := (locSysF F O Bs hBs hbasis S φ res hnat hbij).basis (σ w).1 Set.univ isOpen_univ (Set.mem_univ _)
    let y : F.presheaf.stalk (σ w).1.1 := e₁ g0
    let s : S (preOpen O Bs ⟨N, hN⟩) := ((locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ ⟨N, hN⟩ (σ w).1 hvN).symm y
    let V : Opens (TopCat.of O) :=
      ⟨Subtype.val ⁻¹' (preOpen O Bs ⟨N, hN⟩ : Set Y), (preOpen O Bs ⟨N, hN⟩).isOpen.preimage continuous_subtype_val⟩
    have hVle : upOpen O V ≤ preOpen O Bs ⟨N, hN⟩ := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    have hvV : (σ w).1 ∈ V := mem_preOpen O Bs hvN
    let x : F.1.obj (op (upOpen O V)) := F.1.map (homOfLE hVle).op (φ _ s)
    refine ⟨TopCat.Presheaf.germ (traceTgt F O).obj V ((σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) w) hvV x, ?_⟩
    refine Eq.trans (liftStalk_germ F O Bs hBs hbasis S φ res hnat hbij hadd G σ w V hvV x) ?_
    let E₀ := ((isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).ρ ⟨N, hN⟩ (σ w).1 hvN).symm (σ w).2
    obtain ⟨t, ht, hteq⟩ := isOpen_induced_iff.1 ((isOpen_discrete ({g0} : Set G)).preimage f'.continuous)
    let T : Opens X := ⟨σ ⁻¹' (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).sheet ⟨N, hN⟩ E₀ ∩ ((Opens.map (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G))).obj V : Set _) ∩ (W : Set _) ∩ t,
      (((((isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).isOpen_sheet _ _).preimage σ.hom.continuous).inter ((Opens.map (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G))).obj V).isOpen).inter
        W.isOpen).inter ht⟩
    have hzt : (⟨w, hzW⟩ : W) ∈ Subtype.val ⁻¹' t := by
      rw [hteq]
      rfl
    have hzT : w ∈ T := ⟨⟨⟨(isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).mem_sheet_self ⟨N, hN⟩ (σ w).1 hvN (σ w).2, hvV⟩, hzW⟩, hzt⟩
    refine TopCat.Presheaf.germ_ext _ T hzT (homOfLE fun _ h => h.1.1.2) (homOfLE fun _ h => h.1.2) ?_
    apply ContinuousMap.ext
    rintro ⟨w', hT⟩
    obtain ⟨⟨⟨⟨hwN, hsh⟩, hwV⟩, hwW⟩, hwt⟩ := hT
    have hf : f' ⟨w', hwW⟩ = g0 := by
      have : (⟨w', hwW⟩ : W) ∈ Subtype.val ⁻¹' t := hwt
      rw [hteq] at this
      exact this
    change (σ w').2.symm (F.presheaf.germ (upOpen O V) (σ w').1.1 (mem_upOpen O V hwV) x) = f' ⟨w', hwW⟩
    rw [hf, TopCat.Presheaf.germ_res_apply]
    change (σ w').2 = (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).ρ ⟨N, hN⟩ (σ w').1 hwN E₀ at hsh
    rw [hsh]
    change (E₀.trans (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd ⟨N, hN⟩ (σ w').1 hwN)).symm
      (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd ⟨N, hN⟩ (σ w').1 hwN s) = g0
    refine (congrArg E₀.symm ((rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd ⟨N, hN⟩ (σ w').1
      hwN).symm_apply_apply s)).trans ?_
    change e₁.symm (rhoAddEquiv F O Bs hBs hbasis S φ res hnat hbij hadd ⟨N, hN⟩ (σ w).1 hvN s) = g0
    exact (congrArg e₁.symm (((locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ ⟨N, hN⟩ (σ w).1 hvN).apply_symm_apply y)).trans (e₁.symm_apply_apply g0)

/-- **Trivialization along any frame lift**: `liftTriv σ : p^* (F|_O) ⟶ C(-, G)` is an isomorphism. -/
theorem isIso_liftTriv : IsIso (liftTriv F O Bs hBs hbasis S φ res hnat hbij hadd G σ) := by
  have hs : ∀ w, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} w).map (liftTriv F O Bs hBs hbasis S φ res hnat hbij hadd G σ).hom) := by
    intro w
    have hk := uStalkTop_homEquiv_symm (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) (traceTgt F O) (contGSh X G) (liftUnit F O Bs hBs hbasis S φ res hnat hbij hadd G σ) w
    have hb : IsIso (liftStalk F O Bs hBs hbasis S φ res hnat hbij hadd G σ w) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_liftStalk F O Bs hBs hbasis S φ res hnat hbij hadd G σ w)
    have he : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} w).map (liftTriv F O Bs hBs hbasis S φ res hnat hbij hadd G σ).hom =
        (uStalkTopIso (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G)) (traceTgt F O) w).inv ≫ liftStalk F O Bs hBs hbasis S φ res hnat hbij hadd G σ w :=
      (Iso.eq_inv_comp _).2 hk
    rw [he]
    exact IsIso.comp_isIso' (Iso.isIso_inv _) hb
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (liftTriv F O Bs hBs hbasis S φ res hnat hbij hadd G σ)

/-- **The pullback of `F|_O` along `p = σ ≫ q` is the constant sheaf `G`.** -/
def liftIsoConst : (oPull (σ ≫ (isoCov F O Bs hBs hbasis S φ res hnat hbij hadd G))).obj (traceTgt F O) ≅
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G) :=
  have := isIso_liftTriv F O Bs hBs hbasis S φ res hnat hbij hadd G σ
  asIso (liftTriv F O Bs hBs hbasis S φ res hnat hbij hadd G σ) ≪≫ (constantSheafIsoContG X G).symm

end generic

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
