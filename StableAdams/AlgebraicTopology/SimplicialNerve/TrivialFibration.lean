module

public import StableAdams.AlgebraicTopology.SimplicialNerve.BoundaryCubeMap
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.ConstantEnrichment
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubicalHorn
import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.Naturality
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherent nerves of object-bijective homwise trivial fibrations

For a simplicial (`SSet`-enriched) functor `p : E → B` which is surjective on objects and whose every
hom map `E(a, b) → B(pa, pb)` is a trivial Kan fibration (lifts against all monomorphisms), the
coherent nerve map `N_hc p` lifts against every boundary inclusion `∂Δ[m] ⊆ Δ[m]`, hence against
every monomorphism: it is an actual trivial Kan fibration.

The proof is a cube calculation: for `m ≥ 2` all proper interval maps of the
filler are forced by the boundary, and the remaining cube map `(Δ[1])^{(0,m)} → E(x_0, x_m)` is a
lift, through the hom trivial fibration, of the cube-boundary map prescribed by the boundary
(`gB`) against the base simplex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits
  MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTrivialFibration.CohBd

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CoherentHorn

universe v u

variable {E B : Type u} [EnrichedCategory SSet.{v} E] [EnrichedCategory SSet.{v} B]
  (p : EnrichedFunctor SSet.{v} E B)

/-- `tmap` and postcomposition with an enriched functor. -/
lemma tmap_comp_functor {A : Type*} [EnrichedCategory SSet.{v} A] (G : EnrichedFunctor SSet.{v} A E)
    (y : A → E) (e : ∀ i, G.obj i = y i) (i j : A) :
    tmap (G.comp SSet.{v} p) (fun t => p.obj (y t)) (fun t => congrArg p.obj (e t)) i j =
      tmap G y e i j ≫ p.map (y i) (y j) := by
  obtain rfl : y = G.obj := (funext e).symm
  simp only [tmap, eqToHom_refl, Category.comp_id]
  rfl

/-- **Enriched functors out of `T[0]` are determined by their object.** -/
lemma T0_ext {O : Type u} [EnrichedCategory SSet.{v} O] (F G : EnrichedFunctor SSet.{v} (T.{v} 0) O)
    (h : F.obj ⟨ULift.up 0⟩ = G.obj ⟨ULift.up 0⟩) : F = G := by
  have hT : ∀ t : T.{v} 0, t = ⟨ULift.up 0⟩ := fun t => by
    obtain ⟨⟨t⟩⟩ := t; rw [Fin.fin_one_eq_zero t]
  refine eq_of_tmap (fun _ => F.obj ⟨ULift.up 0⟩) (fun t => congrArg F.obj (hT t)) (fun t => (congrArg G.obj (hT t)).trans h.symm)
    fun i j => ?_
  obtain rfl := hT i
  obtain rfl := hT j
  have hab : (⟨ULift.up 0⟩ : T.{v} 0).as ≤ (⟨ULift.up 0⟩ : T.{v} 0).as := le_rfl
  rw [← cancel_epi (cubeIso hab).inv]
  have e1 : (cubeIso hab).inv ≫ F.map ⟨ULift.up 0⟩ ⟨ULift.up 0⟩ = toUnit _ ≫ eId SSet.{v} _ :=
    (toData _ O F).f_id _
  have e2 : (cubeIso hab).inv ≫ G.map ⟨ULift.up 0⟩ ⟨ULift.up 0⟩ = toUnit _ ≫ eId SSet.{v} _ :=
    (toData _ O G).f_id _
  unfold tmap
  rw [← Category.assoc, ← Category.assoc, e1, e2, Category.assoc, Category.assoc, eId_eqToHom (rfl : F.obj ⟨ULift.up 0⟩ = F.obj ⟨ULift.up 0⟩), eId_eqToHom h.symm]

lemma iso_hom_inv_apply {X Y : SSet.{v}} (e : X ≅ Y) (U : SimplexCategoryᵒᵖ) (z : X.obj U) :
    e.inv.app U (e.hom.app U z) = z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id U) z

section Rel

variable {n : ℕ} (b : (boundary.{max u v} (n + 2) : SSet.{max u v}) ⟶ hcNerve.{v, u} E)
  (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} B)
  (sq : b ≫ DiscreteHc.hcMap p = (boundary.{max u v} (n + 2)).ι ≫ σ)

/-- The base simplex as a coherent simplex. -/
noncomputable def Gσ : EnrichedFunctor SSet.{v} (T.{v} (n + 2)) B := SSet.yonedaEquiv σ

include sq in
lemma Fφ_comp_p (k : Fin (n + 3)) {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) :
    (Fφ (hk b k) φ hφ).comp SSet.{v} p = (SimplicialThickening.functor φ.toOrderHom.uliftMap).comp SSet.{v} (Gσ σ) := by
  change (DiscreteHc.hcMap p).app _ (SSet.yonedaEquiv (hσ φ hφ ≫ hk b k)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, sq, ← Category.assoc, ← Category.assoc,
    show (hσ.{max u v} φ hφ ≫ Subcomplex.homOfLE (horn_le_bd.{max u v} k)) ≫ (boundary.{max u v} (n + 2)).ι =
      SSet.stdSimplex.map φ from rfl, ← SSet.yonedaEquiv_naturality]
  rfl

include sq in
lemma objE (t : T.{v} (n + 2)) : (Gσ σ).obj t = p.obj (xb b t.as.down) :=
  (congrArg (fun F : EnrichedFunctor SSet.{v} (T.{v} 0) B => F.obj ⟨ULift.up 0⟩)
    (Fφ_comp_p p b σ sq 1 (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ t.as.down) (adm_any 1 _))).symm

/-- The cube maps of the base simplex, with the objects of the boundary. -/
noncomputable def Gt (a c : Fin (n + 3)) (h : a ≤ c) :
    Cube (Int (ULift.up.{v} a) (ULift.up c)) ⟶
      EnrichedCategory.Hom (V := SSet.{v}) (p.obj (xb b a)) (p.obj (xb b c)) :=
  (cubeIso (show ULift.up.{v} a ≤ ULift.up c from h)).inv ≫
    tmap (Gσ σ) (fun t => p.obj (xb b t.as.down)) (objE p b σ sq) ⟨ULift.up a⟩ ⟨ULift.up c⟩

lemma Gt_comp (a c d : Fin (n + 3)) (h₁ : a ≤ c) (h₂ : c ≤ d) :
    glue (ULift.up.{v} a) (ULift.up c) (ULift.up d) ≫ Gt p b σ sq a d (h₁.trans h₂) =
      (Gt p b σ sq a c h₁ ⊗ₘ Gt p b σ sq c d h₂) ≫ eComp SSet.{v} _ _ _ := by
  unfold Gt
  rw [← Category.assoc, glue_cubeIso_inv (⟨ULift.up a⟩ : T.{v} (n + 2)) ⟨ULift.up c⟩ ⟨ULift.up d⟩ h₁ h₂,
    Category.assoc, show EnrichedCategory.comp (V := SSet.{v}) (⟨ULift.up a⟩ : T.{v} (n + 2)) ⟨ULift.up c⟩
      ⟨ULift.up d⟩ = eComp SSet.{v} _ _ _ from rfl, tmap_comp, ← Category.assoc, tensorHom_comp_tensorHom]

include sq in
/-- **The key computation**: a canonical interval map of the boundary, followed by `p`, is the
corresponding cube map of the base simplex on every cube point vanishing off the face. -/
lemma canG_p0 (k : Fin (n + 3)) (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))
    {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (hm : StrictMono φ.toOrderHom) (a' c' : Fin (q + 1))
    (hac : a' ≤ c') {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int (ULift.up.{v} (φ.toOrderHom a')) (ULift.up (φ.toOrderHom c')))).obj U)
    (hx : ∀ s : Int (ULift.up.{v} (φ.toOrderHom a')) (ULift.up (φ.toOrderHom c')),
      (∀ s'', φ.toOrderHom s'' ≠ s.1.down) → cv x s = cst 0 U) :
    (p.map (xb b (φ.toOrderHom a')) (xb b (φ.toOrderHom c'))).app U
      ((canG (hk b k) hv φ hφ hm (φ.toOrderHom a') (φ.toOrderHom c') a' c' rfl rfl hac).app U x) =
      (Gt p b σ sq (φ.toOrderHom a') (φ.toOrderHom c') (hm.monotone hac)).app U x := by
  have t1 : tF (hk b k) hv φ hφ ⟨ULift.up a'⟩ ⟨ULift.up c'⟩ ≫
      p.map (xb b (φ.toOrderHom a')) (xb b (φ.toOrderHom c')) =
      nerveMap (SimplicialThickening.functorMap φ.toOrderHom.uliftMap ⟨ULift.up a'⟩ ⟨ULift.up c'⟩) ≫
        tmap (Gσ σ) (fun t => p.obj (xb b t.as.down)) (objE p b σ sq)
          ⟨φ.toOrderHom.uliftMap (ULift.up.{v} a')⟩ ⟨φ.toOrderHom.uliftMap (ULift.up.{v} c')⟩ := by
    have h1 := tmap_comp_functor p (Fφ (hk b k) φ hφ) (fun t => xo (hk b k) hv (φ.toOrderHom t.as.down))
      (Fφ_obj (hk b k) hv φ hφ) ⟨ULift.up a'⟩ ⟨ULift.up c'⟩
    refine h1.symm.trans ?_
    refine (tmap_eq_of_eq (Fφ_comp_p p b σ sq k φ hφ) (fun t => p.obj (xo (hk b k) hv (φ.toOrderHom t.as.down))) _
      (fun t => objE p b σ sq _) _ _).trans ?_
    exact tmap_functor_comp φ.toOrderHom.uliftMap (Gσ σ) (fun t => p.obj (xb b t.as.down)) (objE p b σ sq) _ _
  have key : ∀ y, (p.map (xb b (φ.toOrderHom a')) (xb b (φ.toOrderHom c'))).app U
      ((cf (hk b k) hv φ hφ ⟨ULift.up a'⟩ ⟨ULift.up c'⟩ hac).app U y) =
      (Gt p b σ sq (φ.toOrderHom a') (φ.toOrderHom c') (hm.monotone hac)).app U
        ((dir φ.toOrderHom.uliftMap ⟨ULift.up a'⟩ ⟨ULift.up c'⟩ hac).app U y) := fun y => by
    have hac' : ULift.up.{v} a' ≤ ULift.up c' := hac
    have hmo : ULift.up.{v} (φ.toOrderHom a') ≤ ULift.up (φ.toOrderHom c') := hm.monotone hac
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app t1 U) ((cubeIso hac').inv.app U y)
    refine h.trans ?_
    change _ = (tmap (Gσ σ) (fun t => p.obj (xb b t.as.down)) (objE p b σ sq) _ _).app U
      ((cubeIso hmo).inv.app U ((cubeIso hmo).hom.app U
        ((nerveMap (SimplicialThickening.functorMap φ.toOrderHom.uliftMap ⟨ULift.up a'⟩ ⟨ULift.up c'⟩)).app U
          ((cubeIso hac').inv.app U y))))
    erw [iso_hom_inv_apply]
    rfl
  have e2 := key ((rxG φ hm (φ.toOrderHom a') (φ.toOrderHom c') a' c' rfl rfl).app U x)
  refine e2.trans ?_
  change (Gt p b σ sq _ _ _).app U ((dir φ.toOrderHom.uliftMap ⟨ULift.up a'⟩ ⟨ULift.up c'⟩ hac).app U
    ((rd φ hm (φ.toOrderHom a') (φ.toOrderHom c') a' c' rfl rfl).app U x)) = _
  rw [dir_rd_of_vanish φ hm a' c' hac x hx]

include sq in
lemma canG_p (k : Fin (n + 3)) (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))
    {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) (hm : StrictMono φ.toOrderHom) (a c : Fin (n + 3))
    (a' c' : Fin (q + 1)) (ha : φ.toOrderHom a' = a) (hc : φ.toOrderHom c' = c) (hac : a' ≤ c') (hle : a ≤ c)
    {U : SimplexCategoryᵒᵖ} (x : (Cube (Int (ULift.up.{v} a) (ULift.up c))).obj U)
    (hx : ∀ s : Int (ULift.up.{v} a) (ULift.up c), (∀ s'', φ.toOrderHom s'' ≠ s.1.down) → cv x s = cst 0 U) :
    (p.map (xb b a) (xb b c)).app U ((canG (hk b k) hv φ hφ hm a c a' c' ha hc hac).app U x) =
      (Gt p b σ sq a c hle).app U x := by
  subst ha hc
  exact canG_p0 p b σ sq k hv φ hφ hm a' c' hac x hx

include sq in
/-- **Proper interval maps** of the boundary, followed by `p`, are the cube maps of the base simplex. -/
lemma fP_p (a c : Fin (n + 3)) (hac : a ≤ c) (hp : Proper a c) :
    fP (hk b 1) zero_lt_one' one_lt_last a c hac hp ≫ p.map (xb b a) (xb b c) = Gt p b σ sq a c hac := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine canG_p p b σ sq 1 (adm_const zero_lt_one' one_lt_last) (SimplexCategory.δ (j₀ a))
    (adm_δ _ (j₀_ne_k zero_lt_one' one_lt_last a)) (strictMono_δ _) a c _ _ (pre_spec _ _ _) (pre_spec _ _ _)
    (pre_le _ _ _ _ _ hac) hac x (fun s hs => ?_)
  exfalso
  have hne : s.1.down ≠ j₀ a := fun e => j₀_not_inside a c ⟨e ▸ s.2.1, e ▸ s.2.2⟩
  obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hne
  exact hs t ht

lemma map_comp_app {a c d : E} {U : SimplexCategoryᵒᵖ} (f : (EnrichedCategory.Hom (V := SSet.{v}) a c).obj U)
    (g : (EnrichedCategory.Hom (V := SSet.{v}) c d).obj U) :
    (p.map a d).app U ((eComp SSet.{v} a c d).app U (f, g)) =
      (eComp SSet.{v} _ _ _).app U ((p.map a c).app U f, (p.map c d).app U g) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (p.map_comp a c d) U)
    ((f, g) : ((EnrichedCategory.Hom (V := SSet.{v}) a c) ⊗ (EnrichedCategory.Hom (V := SSet.{v}) c d) : SSet.{v}).obj U)

lemma Gt_glue_app (a c d : Fin (n + 3)) (h₁ : a ≤ c) (h₂ : c ≤ d) {U : SimplexCategoryᵒᵖ}
    (y : (Cube (Int (ULift.up.{v} a) (ULift.up c))).obj U) (z : (Cube (Int (ULift.up.{v} c) (ULift.up d))).obj U) :
    (Gt p b σ sq a d (h₁.trans h₂)).app U ((glue (ULift.up.{v} a) (ULift.up c) (ULift.up d)).app U
      ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up d)) : SSet.{v}).obj U)) =
      (eComp SSet.{v} _ _ _).app U ((Gt p b σ sq a c h₁).app U y, (Gt p b σ sq c d h₂).app U z) := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (Gt_comp p b σ sq a c d h₁ h₂) U)
    ((y, z) : (Cube (Int (ULift.up.{v} a) (ULift.up c)) ⊗ Cube (Int (ULift.up.{v} c) (ULift.up d)) : SSet.{v}).obj U)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, tensorHom_app_apply] at e
  exact e

include sq in
/-- **The cube-boundary map of the boundary, followed by `p`, is the restriction of the base cube
map.** -/
lemma gB_p {U : SimplexCategoryᵒᵖ} (x : ((bd (Co.{v} n) : (Qc.{v} n).Subcomplex) : SSet.{v}).obj U) :
    (p.map (xb b 0) (xb b (Fin.last (n + 2)))).app U ((gB b).app U x) =
      (Gt p b σ sq 0 (Fin.last (n + 2)) (Fin.zero_le _)).app U x.1 := by
  obtain ⟨pc, hp⟩ := (mem_bd_iff_piece x.1).1 x.2
  rw [gB_app b pc x hp]
  rcases pc with c | w
  · change (p.map (xb b 0) (xb b (Fin.last (n + 2)))).app U
      ((Mp (hk b 1) zero_lt_one' one_lt_last 0 c.1.down (Fin.last (n + 2)) c.2.1 c.2.2 (proper_zero c)
        (proper_top c)).app U x.1) = _
    rw [Mp_app]
    erw [map_comp_app p]
    have e1 := ConcreteCategory.congr_hom (NatTrans.congr_app (fP_p p b σ sq 0 c.1.down c.2.1.le (proper_zero c)) U)
      ((rdL _ _ _ (show ULift.up.{v} c.1.down < ULift.up (Fin.last (n + 2)) from c.2.2)).app U x.1)
    have e2 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (fP_p p b σ sq c.1.down (Fin.last (n + 2)) c.2.2.le (proper_top c)) U)
      ((rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up c.1.down from c.2.1)).app U x.1)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e1 e2
    erw [e1, e2]
    rw [← Gt_glue_app p b σ sq 0 c.1.down (Fin.last (n + 2)) c.2.1.le c.2.2.le]
    congr 1
    exact glue_split _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up c.1.down from c.2.1)
      (show ULift.up.{v} c.1.down < ULift.up (Fin.last (n + 2)) from c.2.2) x.1 hp
  · exact canG_p p b σ sq 0 (adm_any 0) (SimplexCategory.δ w.1.down) (adm_δ _ (co_ne_zero w)) (strictMono_δ _)
      0 (Fin.last (n + 2)) _ _ (pre_spec _ _ _) (pre_spec _ _ _) (pre_le _ _ _ _ _ (Fin.zero_le _)) (Fin.zero_le _)
      x.1 (fun s hs => by
        have hsw : s.1.down = w.1.down := by
          by_contra hne
          obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hne
          exact hs t ht
        have : s = w := Subtype.ext (ULift.ext hsw)
        rw [this]; exact hp)

include sq in
/-- **Boundary lifting in dimension `m ≥ 2`.** -/
theorem lift_bd_ge_two (hhom : ∀ a c : E, (monomorphisms SSet.{v}).rlp (p.map a c)) :
    ∃ τ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} E,
      (boundary.{max u v} (n + 2)).ι ≫ τ = b ∧ τ ≫ DiscreteHc.hcMap p = σ := by
  have sqL : gB b ≫ p.map (xb b 0) (xb b (Fin.last (n + 2))) =
      (bd (Co.{v} n)).ι ≫ Gt p b σ sq 0 (Fin.last (n + 2)) (Fin.zero_le _) :=
    NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => gB_p p b σ sq x)
  have hlp : HasLiftingProperty (bd (Co.{v} n)).ι (p.map (xb b 0) (xb b (Fin.last (n + 2)))) :=
    hhom _ _ _ (show Mono _ from inferInstance)
  have csq : CommSq (gB b) (bd (Co.{v} n)).ι (p.map (xb b 0) (xb b (Fin.last (n + 2))))
      (Gt p b σ sq 0 (Fin.last (n + 2)) (Fin.zero_le _)) := ⟨sqL⟩
  let L := csq.lift
  have hL : (bd (Co.{v} n)).ι ≫ L = gB b := csq.fac_left
  have hLp : L ≫ p.map (xb b 0) (xb b (Fin.last (n + 2))) = Gt p b σ sq 0 (Fin.last (n + 2)) (Fin.zero_le _) :=
    csq.fac_right
  refine ⟨fillerS b L hL, fillerB_spec b L hL, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_fillerS]
  change (fillerB b L hL).comp SSet.{v} p = Gσ σ
  refine eq_of_tmap (fun t => p.obj (xb b t.as.down)) (fun t => rfl) (objE p b σ sq) fun i j => ?_
  by_cases hij : i.as ≤ j.as
  · rw [← cancel_epi (cubeIso hij).inv]
    obtain ⟨⟨a⟩⟩ := i
    obtain ⟨⟨c⟩⟩ := j
    change (cubeIso hij).inv ≫ ((fillerB b L hL).map _ _ ≫ p.map _ _) ≫ 𝟙 _ = Gt p b σ sq a c hij
    rw [Category.comp_id, ← Category.assoc]
    have e2 := toData_ofData_f (fillData (hk b 1) zero_lt_one' one_lt_last L (hL_horn b L hL))
      ⟨ULift.up a⟩ ⟨ULift.up c⟩ hij
    change (toData _ E (fillerB b L hL)).f ⟨ULift.up a⟩ ⟨ULift.up c⟩ hij ≫ p.map _ _ = _
    erw [e2]
    classical
    by_cases hp : Proper a c
    · dsimp only [fillData]
      rw [dite_eq_left hp]
      exact fP_p p b σ sq a c hij hp
    · dsimp only [fillData]
      rw [dite_eq_right hp]
      obtain ⟨h0, hT⟩ := not_proper hp
      subst h0 hT
      have hc : castQ (n := n) (⟨ULift.up 0⟩ : T.{v} (n + 2)) ⟨ULift.up (Fin.last (n + 2))⟩ rfl rfl = 𝟙 _ := rfl
      rw [hc, Category.id_comp, eqToHom_refl, Category.comp_id]
      exact hLp
  · exact hom_ext_of_empty (nerve_path_empty hij) _ _

end Rel

/-! ### Dimension one -/

section One

variable (b : (boundary.{max u v} 1 : SSet.{max u v}) ⟶ hcNerve.{v, u} E)
  (σ : (Δ[1] : SSet.{max u v}) ⟶ hcNerve.{v, u} B)
  (sq : b ≫ DiscreteHc.hcMap p = (boundary.{max u v} 1).ι ≫ σ)

/-- The vertices of a boundary of dimension one, as coherent `0`-simplices. -/
noncomputable def vtx (i : Fin 2) : EnrichedFunctor SSet.{v} (T.{v} 0) E :=
  SSet.yonedaEquiv (boundary.ι i ≫ b)

/-- The objects: vertex `0` is the face `δ_1`, vertex `1` the face `δ_0`. -/
noncomputable def x01 (t : SimplicialThickening (ULift.{v} (Fin 2))) : E :=
  Fin.cases (motive := fun _ => E) ((vtx b 1).obj ⟨ULift.up 0⟩) (fun _ => (vtx b 0).obj ⟨ULift.up 0⟩) t.as.down

/-- The base simplex. -/
noncomputable def Gσ1 : EnrichedFunctor SSet.{v} (T.{v} 1) B := SSet.yonedaEquiv σ

include sq in
lemma vtx_comp_p (i : Fin 2) :
    (vtx b i).comp SSet.{v} p = (SimplicialThickening.functor (SimplexCategory.δ i).toOrderHom.uliftMap).comp
      SSet.{v} (Gσ1 σ) := by
  change (DiscreteHc.hcMap p).app _ (SSet.yonedaEquiv (boundary.ι i ≫ b)) = _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, sq, ← Category.assoc, boundary.ι_ι,
    show SSet.stdSimplex.δ i = SSet.stdSimplex.map (SimplexCategory.δ i) from rfl, ← SSet.yonedaEquiv_naturality]
  rfl

include sq in
lemma objE1 (t : T.{v} 1) : (Gσ1 σ).obj t = p.obj (x01 b t) := by
  obtain ⟨⟨t⟩⟩ := t
  fin_cases t
  · exact (congrArg (fun F : EnrichedFunctor SSet.{v} (T.{v} 0) B => F.obj ⟨ULift.up 0⟩) (vtx_comp_p p b σ sq 1)).symm
  · exact (congrArg (fun F : EnrichedFunctor SSet.{v} (T.{v} 0) B => F.obj ⟨ULift.up 0⟩) (vtx_comp_p p b σ sq 0)).symm

lemma fin2_le_ne {a c : SimplicialThickening (ULift.{v} (Fin 2))} (h : a.as ≤ c.as) (hne : a ≠ c) :
    a = ⟨ULift.up 0⟩ ∧ c = ⟨ULift.up 1⟩ := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨c⟩⟩ := c
  have h' : a ≤ c := h
  have hne' : a ≠ c := fun e => hne (by rw [e])
  fin_cases a <;> fin_cases c <;> simp_all

lemma int_empty {a c : SimplicialThickening (ULift.{v} (Fin 2))} : IsEmpty (Int a.as c.as) := by
  constructor
  rintro ⟨⟨w⟩, h1, h2⟩
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨c⟩⟩ := c
  have h1' : a < w := h1
  have h2' : w < c := h2
  omega

/-- The map between empty cubes. -/
def cubeEmpty (ι ι' : Type v) [IsEmpty ι'] : Cube ι ⟶ Cube ι' where
  app _ := ↾fun _ => fun w => isEmptyElim w
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => funext fun w => isEmptyElim w

lemma cubeEmpty_self (ι : Type v) [IsEmpty ι] : cubeEmpty ι ι = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun w => isEmptyElim w)

open scoped Classical in
/-- The cube data of the one-simplex with a prescribed arrow cube map `L`. -/
noncomputable def data1 (L : Cube (Int (ULift.up.{v} (0 : Fin 2)) (ULift.up 1)) ⟶
    EnrichedCategory.Hom (V := SSet.{v}) (x01 b ⟨ULift.up 0⟩) (x01 b ⟨ULift.up 1⟩)) :
    CubeData (ULift.{v} (Fin 2)) E where
  x := x01 b
  f a c h := if hac : a = c then (toUnit _ ≫ eId SSet.{v} (x01 b a)) ≫ eqToHom (by rw [hac]) else
    haveI := int_empty.{v} (a := ⟨ULift.up 0⟩) (c := ⟨ULift.up 1⟩)
    cubeEmpty _ _ ≫ L ≫ eqToHom (by rw [(fin2_le_ne h hac).1, (fin2_le_ne h hac).2])
  f_id a := by rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
  comp a c d h₁ h₂ := by
    exfalso
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨c⟩⟩ := c
    obtain ⟨⟨d⟩⟩ := d
    have h₁' : a < c := h₁
    have h₂' : c < d := h₂
    omega

include sq in
/-- **Boundary lifting in dimension one.** -/
theorem lift_bd_one (hhom : ∀ a c : E, (monomorphisms SSet.{v}).rlp (p.map a c)) :
    ∃ τ : (Δ[1] : SSet.{max u v}) ⟶ hcNerve.{v, u} E,
      (boundary.{max u v} 1).ι ≫ τ = b ∧ τ ≫ DiscreteHc.hcMap p = σ := by
  classical
  let G01 : Cube (Int (ULift.up.{v} (0 : Fin 2)) (ULift.up 1)) ⟶
      EnrichedCategory.Hom (V := SSet.{v}) (p.obj (x01 b ⟨ULift.up 0⟩)) (p.obj (x01 b ⟨ULift.up 1⟩)) :=
    (cubeIso (show ULift.up.{v} (0 : Fin 2) ≤ ULift.up 1 from Fin.zero_le _)).inv ≫
      tmap (Gσ1 σ) (fun t => p.obj (x01 b t)) (objE1 p b σ sq) ⟨ULift.up 0⟩ ⟨ULift.up 1⟩
  let Bot : (Cube (Int (ULift.up.{v} (0 : Fin 2)) (ULift.up 1))).Subcomplex := ⊥
  have hlp : HasLiftingProperty Bot.ι (p.map (x01 b ⟨ULift.up 0⟩) (x01 b ⟨ULift.up 1⟩)) :=
    hhom _ _ _ (show Mono _ from inferInstance)
  have csq : CommSq (Subcomplex.isInitialBot.to _) Bot.ι (p.map (x01 b ⟨ULift.up 0⟩) (x01 b ⟨ULift.up 1⟩)) G01 :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let L := csq.lift
  have hLp : L ≫ p.map _ _ = G01 := csq.fac_right
  let F := ofData _ E (data1 b L)
  obtain ⟨τ, hτ⟩ : ∃ τ : (Δ[1] : SSet.{max u v}) ⟶ hcNerve.{v, u} E, SSet.yonedaEquiv τ = F :=
    ⟨SSet.yonedaEquiv.symm F, Equiv.apply_symm_apply _ _⟩
  refine ⟨τ, ?_, ?_⟩
  · apply boundary.hom_ext
    intro i
    apply SSet.yonedaEquiv.injective
    rw [boundary.ι_ι_assoc, show SSet.stdSimplex.δ i = SSet.stdSimplex.map (SimplexCategory.δ i) from rfl,
      ← SSet.yonedaEquiv_naturality, hτ]
    change _ = vtx b i
    refine T0_ext _ _ ?_
    fin_cases i
    · rfl
    · rfl
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, hτ]
    change F.comp SSet.{v} p = Gσ1 σ
    refine eq_of_tmap (fun t => p.obj (x01 b t)) (fun t => rfl) (objE1 p b σ sq) fun i j => ?_
    by_cases hij : i.as ≤ j.as
    · rw [← cancel_epi (cubeIso hij).inv]
      change (cubeIso hij).inv ≫ (F.map _ _ ≫ p.map _ _) ≫ 𝟙 _ = _
      rw [Category.comp_id, ← Category.assoc]
      change (toData _ E F).f i j hij ≫ p.map _ _ = _
      erw [toData_ofData_f (data1 b L) i j hij]
      by_cases he : i = j
      · subst he
        dsimp only [data1]
        rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
        change (toUnit _ ≫ eId SSet.{v} (x01 b i)) ≫ p.map (x01 b i) (x01 b i) = _
        rw [Category.assoc, p.map_id]
        unfold tmap
        rw [← Category.assoc, show (cubeIso hij).inv ≫ (Gσ1 σ).map i i = toUnit _ ≫ eId SSet.{v} _ from
          (toData _ B (Gσ1 σ)).f_id i, Category.assoc, eId_eqToHom (objE1 p b σ sq i)]
      · obtain ⟨rfl, rfl⟩ := fin2_le_ne hij he
        dsimp only [data1]
        rw [dite_eq_right he, cubeEmpty_self, Category.id_comp, eqToHom_refl, Category.comp_id]
        exact hLp
    · exact hom_ext_of_empty (nerve_path_empty hij) _ _

end One

/-! ### Dimension zero and the theorem -/

/-- **Boundary lifting in dimension zero**: lift the vertex. -/
theorem lift_bd_zero (hobj : Function.Surjective p.obj)
    (b : (boundary.{max u v} 0 : SSet.{max u v}) ⟶ hcNerve.{v, u} E)
    (σ : (Δ[0] : SSet.{max u v}) ⟶ hcNerve.{v, u} B) :
    ∃ τ : (Δ[0] : SSet.{max u v}) ⟶ hcNerve.{v, u} E,
      (boundary.{max u v} 0).ι ≫ τ = b ∧ τ ≫ DiscreteHc.hcMap p = σ := by
  let G : EnrichedFunctor SSet.{v} (T.{v} 0) B := SSet.yonedaEquiv σ
  obtain ⟨e, he⟩ := hobj (G.obj ⟨ULift.up 0⟩)
  obtain ⟨τ, hτ⟩ : ∃ τ : (Δ[0] : SSet.{max u v}) ⟶ hcNerve.{v, u} E,
      SSet.yonedaEquiv τ = FreeChain.constSimplex e 0 := ⟨_, Equiv.apply_symm_apply _ _⟩
  refine ⟨τ, boundary.hom_ext₀, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, hτ]
  exact T0_ext _ G he

/-- **Every boundary lifting problem** against `N_hc p` has a solution. -/
theorem lift_bd (hobj : Function.Surjective p.obj) (hhom : ∀ a c : E, (monomorphisms SSet.{v}).rlp (p.map a c))
    (m : ℕ) (b : (boundary.{max u v} m : SSet.{max u v}) ⟶ hcNerve.{v, u} E)
    (σ : (Δ[m] : SSet.{max u v}) ⟶ hcNerve.{v, u} B)
    (sq : b ≫ DiscreteHc.hcMap p = (boundary.{max u v} m).ι ≫ σ) :
    ∃ τ : (Δ[m] : SSet.{max u v}) ⟶ hcNerve.{v, u} E,
      (boundary.{max u v} m).ι ≫ τ = b ∧ τ ≫ DiscreteHc.hcMap p = σ := by
  match m with
  | 0 => exact lift_bd_zero p hobj b σ
  | 1 => exact lift_bd_one p b σ sq hhom
  | n + 2 => exact lift_bd_ge_two p b σ sq hhom

/-- **The coherent nerve of an object-surjective, homwise trivial fibration lifts against every
monomorphism.** -/
theorem hcMap_rlp_mono (hobj : Function.Surjective p.obj)
    (hhom : ∀ a c : E, (monomorphisms SSet.{v}).rlp (p.map a c)) :
    (monomorphisms SSet.{max u v}).rlp (DiscreteHc.hcMap p) := by
  rw [StableAdams.SectionedFibrationClassification.KQ.rlp_mono_iff]
  rintro _ _ _ ⟨m⟩
  constructor
  intro b σ sq
  obtain ⟨τ, h1, h2⟩ := lift_bd p hobj hhom m b σ sq.w
  exact ⟨⟨⟨τ, h1, h2⟩⟩⟩

/-- Let `p : E → B` be a simplicial functor
(an `SSet.{v}`-enriched functor between categories with objects in `Type u`), bijective on objects,
whose every hom map is a trivial Kan fibration (lifts against all monomorphisms). Then the coherent
nerve map `N_hc p : N_hc E → N_hc B` (in the inclusion-ordered thickening model) lifts against every
monomorphism, i.e. it is an actual Kan–Quillen trivial fibration: a Kan fibration and a weak
equivalence. No model structure on simplicial categories is used; lifting against every
monomorphism gives all parameter pullbacks and prescribed boundaries. -/
theorem coherent_nerve_object_bijective_trivial_fibrations (hobj : Function.Bijective p.obj)
    (hhom : ∀ a c : E, (monomorphisms SSet.{v}).rlp (p.map a c)) :
    (monomorphisms SSet.{max u v}).rlp (DiscreteHc.hcMap p) ∧
      (∀ m : ℕ, HasLiftingProperty (boundary.{max u v} m).ι (DiscreteHc.hcMap p)) ∧
      (SSet.modelCategoryQuillen.J.rlp (DiscreteHc.hcMap p) ∧
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (DiscreteHc.hcMap p)) := by
  have h := hcMap_rlp_mono p hobj.2 hhom
  exact ⟨h, fun m => h _ (show Mono _ from inferInstance), (StableAdams.SectionedFibrationClassification.KQ.trivialFibration_iff _).2 h⟩

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTrivialFibration.CohBd
