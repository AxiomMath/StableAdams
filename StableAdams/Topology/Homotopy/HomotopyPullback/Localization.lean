module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.UnitHomologyEquivalence
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationHomologyEquiv
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Localization of homotopy pullbacks with a split leg

Generic topological input for the FS-image clause (3) square. Let `r : Y → B ← C : l` be a cospan,
`r' : Y' → B' ← C' : l'` a cospan of `SP p`-local spaces, and `(a, b, c)` a strict map of cospans.
Let `P` (resp. `P'`) be a strict square over the first (resp. second) cospan and `η : P → P'` a map
over `(a, c)`. Suppose that `l` and `l'` have sections, the first comparison `P → Y ×^h_B C` is
bijective on higher homotopy, `a, b, c, η` are `SP p`-localizations on higher homotopy,
`Y', B', C', P'` are `SP p`-local, `Y', B', C'` are path connected with trivial `π₁` and `P'` is
simply connected. Then the second comparison `P' → Y' ×^h_{B'} C'` is a weak homotopy equivalence
(**`isWeakHomotopyEquivalence_hoLift_of_sLoc`**).

No localization functor is assumed to preserve homotopy pullbacks: the statement is proved from the
Mayer–Vietoris identification of `π_*` of a homotopy pullback with the fibre product of homotopy
groups (`ArithmeticFracture.ho_injective`, `ho_pullback`, `ho_square`).
-/

open CategoryTheory
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open scoped Topology Topology.Homotopy

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

variable (p : ℕ) [Fact p.Prime]

section Mult

variable {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K]

/-- Multiplicative form of `SLoc`. -/
def SLocM (φ : G →* H) : Prop :=
  (∀ a, φ a = 1 → ∃ s ∈ ArithmeticFracture.SP p, a ^ s = 1) ∧
    ∀ b, ∃ s ∈ ArithmeticFracture.SP p, ∃ a, b ^ s = φ a

theorem sLoc_toAdditive_iff (φ : G →* H) : SLoc p (MonoidHom.toAdditive φ) ↔ SLocM p φ := Iff.rfl

/-- An `SP p`-localization precomposed with a bijection is one. -/
theorem SLocM.comp_bijective {φ : H →* K} {ψ : G →* H} (hφ : SLocM p φ) (hψ : Function.Bijective ψ) :
    SLocM p (φ.comp ψ) := by
  refine ⟨fun a ha => ?_, fun c => ?_⟩
  · obtain ⟨s, hs, has⟩ := hφ.1 (ψ a) ha
    refine ⟨s, hs, hψ.1 ?_⟩
    rw [map_zpow, has, map_one]
  · obtain ⟨s, hs, b, hb⟩ := hφ.2 c
    obtain ⟨a, rfl⟩ := hψ.2 b
    exact ⟨s, hs, a, hb⟩

/-- Comparison of localizations, multiplicative form. -/
theorem bijective_of_sLocM (u : G →* H) (f : G →* K) (g : H →* K) (hgu : ∀ a, g (u a) = f a)
    (hu : SLocM p u) (hf : SLocM p f)
    (hH : StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p) H)
    (hK : StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p) K) : Function.Bijective g := by
  have := bijective_of_sLoc p (MonoidHom.toAdditive u) (MonoidHom.toAdditive f) (MonoidHom.toAdditive g)
    hgu hu hf ((StrictLocalizationFiber.isLocalMul_iff _ _).1 hH)
    ((StrictLocalizationFiber.isLocalMul_iff _ _).1 hK)
  exact this

end Mult

section HoPb

variable {Y B C Y' B' C' : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']
  {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}
  (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r) (h2 : l'.comp c = b.comp l)

theorem hoFst_hoPbMap : (hoFst r' l').comp (ModP.hoPbMap a b c h1 h2) = c.comp (hoFst r l) := rfl

theorem hoY_hoPbMap : (hoY r' l').comp (ModP.hoPbMap a b c h1 h2) = a.comp (hoY r l) := rfl

/-- **Strict naturality of the comparison.** -/
theorem hoPbMap_hoLift {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    (pY : C(P, Y)) (pC : C(P, C)) (hP : r.comp pY = l.comp pC)
    (pY' : C(P', Y')) (pC' : C(P', C')) (hP' : r'.comp pY' = l'.comp pC')
    (η : C(P, P')) (hη1 : pY'.comp η = a.comp pY) (hη2 : pC'.comp η = c.comp pC) :
    (ModP.hoPbMap a b c h1 h2).comp (hoLift r l pY pC hP) = (hoLift r' l' pY' pC' hP').comp η := by
  ext z
  · exact (DFunLike.congr_fun hη2 z).symm
  · exact (DFunLike.congr_fun hη1 z).symm
  · rename_i t
    change b (r (pY z)) = r' (pY' (η z))
    rw [show pY' (η z) = a (pY z) from DFunLike.congr_fun hη1 z]
    exact (DFunLike.congr_fun h1 (pY z)).symm

end HoPb

section Groups

/-- Two composites agreeing as maps agree on homotopy groups. -/
theorem mapHom_comp_eq {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] {N : Type*} [DecidableEq N] [Nonempty N] (g : C(Y, Z)) (f : C(X, Y))
    (g' : C(W, Z)) (f' : C(X, W)) (h : g.comp f = g'.comp f') {x : X} {y : Y} {z : Z} {w : W}
    (hf : f x = y) (hg : g y = z) (hf' : f' x = w) (hg' : g' w = z) (t : HomotopyGroup N X x) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom g hg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom f hf t) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom g' hg' (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom f' hf' t) := by
  simp only [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply]
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
  exact StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr h _ _ t

variable {Y B C Y' B' C' : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']
  (r : C(Y, B)) (l : C(C, B)) (r' : C(Y', B')) (l' : C(C', B'))

/-- Surjectivity of `π_n Y × π_n C → π_n B` at a basepoint. -/
def MVSurj (n : ℕ) {y₀ : Y} {c₀ : C} (h₀ : r y₀ = l c₀) : Prop :=
  ∀ w : HomotopyGroup (Fin (n + 2)) B (l c₀), ∃ (y : HomotopyGroup (Fin (n + 2)) Y y₀)
    (c : HomotopyGroup (Fin (n + 2)) C c₀),
    w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r h₀ y * StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l rfl c

/-- **Locality of the homotopy groups of a homotopy pullback of local spaces.** -/
theorem isLocalMul_hoPullback (k : ℕ) {y₀ : Y'} {c₀ : C'} (h₀ : r' y₀ = l' c₀)
    (hs : MVSurj r' l' (k + 1) h₀)
    (hY : StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p) (HomotopyGroup (Fin (k + 2)) Y' y₀))
    (hC : StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p) (HomotopyGroup (Fin (k + 2)) C' c₀))
    (hB : StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p) (HomotopyGroup (Fin (k + 2)) B' (l' c₀))) :
    StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p)
      (HomotopyGroup (Fin (k + 2)) (hoPullback r' l') (hoPoint r' l' c₀ y₀ h₀)) := by
  let φY : HomotopyGroup (Fin (k + 2)) (hoPullback r' l') (hoPoint r' l' c₀ y₀ h₀) →*
      HomotopyGroup (Fin (k + 2)) Y' y₀ :=
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (hoY r' l') rfl
  let φC : HomotopyGroup (Fin (k + 2)) (hoPullback r' l') (hoPoint r' l' c₀ y₀ h₀) →*
      HomotopyGroup (Fin (k + 2)) C' c₀ :=
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (hoFst r' l') rfl
  have inj : ∀ z, φY z = 1 → φC z = 1 → z = 1 := fun z hy hc =>
    ho_injective r' l' h₀ (k + 1) hs z hy hc
  intro s hs'
  refine ⟨fun z z' hzz => ?_, fun z => ?_⟩
  · have hq : (z * z'⁻¹) ^ s = 1 := by
      simp only at hzz
      rw [mul_zpow, inv_zpow, hzz, mul_inv_cancel]
    have e1 : φY (z * z'⁻¹) = 1 := (hY s hs').1
      (show φY (z * z'⁻¹) ^ s = 1 ^ s by rw [← map_zpow, hq, map_one, one_zpow])
    have e2 : φC (z * z'⁻¹) = 1 := (hC s hs').1
      (show φC (z * z'⁻¹) ^ s = 1 ^ s by rw [← map_zpow, hq, map_one, one_zpow])
    exact mul_inv_eq_one.1 (inj _ e1 e2)
  · obtain ⟨y₁, hy₁⟩ := (hY s hs').2 (φY z)
    obtain ⟨x₁, hx₁⟩ := (hC s hs').2 (φC z)
    simp only at hy₁ hx₁
    have hsq := ho_square r' l' h₀ (k + 2) z
    have e : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r' h₀ y₁ = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l' rfl x₁ := by
      apply (hB s hs').1
      show (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r' h₀ y₁) ^ s = (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l' rfl x₁) ^ s
      rw [← map_zpow, ← map_zpow, hy₁, hx₁]
      exact hsq
    obtain ⟨z₁, hz1, hz2⟩ := ho_pullback r' l' h₀ (k + 1) y₁ x₁
      (by simpa only [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply] using e)
    have hz1' : φY z₁ = y₁ := hz1
    have hz2' : φC z₁ = x₁ := hz2
    refine ⟨z₁, mul_inv_eq_one.1 (inj _ ?_ ?_)⟩
    · rw [map_mul, map_inv, map_zpow, hz1', hy₁, mul_inv_cancel]
    · rw [map_mul, map_inv, map_zpow, hz2', hx₁, mul_inv_cancel]

variable {r l r' l'} (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r)
  (h2 : l'.comp c = b.comp l)

/-- **The induced map of homotopy pullbacks is an `SP p`-localization on `π_{k+2}`.** -/
theorem sLocM_hoPbMap (k : ℕ) {y₀ : Y} {c₀ : C} (h₀ : r y₀ = l c₀) {y₀' : Y'} {c₀' : C'}
    (h₀' : r' y₀' = l' c₀') (ha : a y₀ = y₀') (hc : c c₀ = c₀') (hb : b (l c₀) = l' c₀')
    (HX : ModP.hoPbMap a b c h1 h2 (hoPoint r l c₀ y₀ h₀) = hoPoint r' l' c₀' y₀' h₀')
    (hs : MVSurj r l (k + 1) h₀) (hs' : MVSurj r' l' (k + 1) h₀')
    (haL : SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) a ha))
    (hcL : SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) c hc))
    (hbL : SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) b hb)) :
    SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (ModP.hoPbMap a b c h1 h2) HX) := by
  let H := ModP.hoPbMap a b c h1 h2
  let Hm := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) H HX
  let φY : HomotopyGroup (Fin (k + 2)) (hoPullback r l) (hoPoint r l c₀ y₀ h₀) →*
      HomotopyGroup (Fin (k + 2)) Y y₀ := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (hoY r l) rfl
  let φC : HomotopyGroup (Fin (k + 2)) (hoPullback r l) (hoPoint r l c₀ y₀ h₀) →*
      HomotopyGroup (Fin (k + 2)) C c₀ := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (hoFst r l) rfl
  let φY' : HomotopyGroup (Fin (k + 2)) (hoPullback r' l') (hoPoint r' l' c₀' y₀' h₀') →*
      HomotopyGroup (Fin (k + 2)) Y' y₀' := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (hoY r' l') rfl
  let φC' : HomotopyGroup (Fin (k + 2)) (hoPullback r' l') (hoPoint r' l' c₀' y₀' h₀') →*
      HomotopyGroup (Fin (k + 2)) C' c₀' := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (hoFst r' l') rfl
  let aM := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) a ha
  let cM := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) c hc
  let bM := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) b hb
  let rM := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) r h₀
  let lM := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) l (rfl : l c₀ = l c₀)
  let rM' := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) r' h₀'
  let lM' := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) l' (rfl : l' c₀' = l' c₀')
  have inj : ∀ z, φY z = 1 → φC z = 1 → z = 1 := fun z hy hc =>
    ho_injective r l h₀ (k + 1) hs z hy hc
  have inj' : ∀ z, φY' z = 1 → φC' z = 1 → z = 1 := fun z hy hc =>
    ho_injective r' l' h₀' (k + 1) hs' z hy hc
  have cY : ∀ z, φY' (Hm z) = aM (φY z) := fun z =>
    mapHom_comp_eq _ _ _ _ (hoY_hoPbMap a b c h1 h2) HX rfl rfl ha z
  have cC : ∀ z, φC' (Hm z) = cM (φC z) := fun z =>
    mapHom_comp_eq _ _ _ _ (hoFst_hoPbMap a b c h1 h2) HX rfl rfl hc z
  have cr : ∀ y, bM (rM y) = rM' (aM y) := fun y =>
    mapHom_comp_eq _ _ _ _ h1.symm h₀ hb ha h₀' y
  have cl : ∀ x, bM (lM x) = lM' (cM x) := fun x =>
    mapHom_comp_eq _ _ _ _ h2.symm rfl hb hc rfl x
  have sq' : ∀ z, rM' (φY' z) = lM' (φC' z) := fun z => ho_square r' l' h₀' (k + 2) z
  refine ⟨fun z hz => ?_, fun z' => ?_⟩
  · obtain ⟨s, hs1, hsy⟩ := haL.1 (φY z) (by rw [← cY, hz, map_one])
    obtain ⟨t, ht1, htc⟩ := hcL.1 (φC z) (by rw [← cC, hz, map_one])
    refine ⟨s * t, Submonoid.mul_mem _ hs1 ht1, inj _ ?_ ?_⟩
    · rw [map_zpow, zpow_mul, hsy, one_zpow]
    · rw [map_zpow, mul_comm, zpow_mul, htc, one_zpow]
  · obtain ⟨s, hs1, y, hy⟩ := haL.2 (φY' z')
    obtain ⟨t, ht1, x, hx⟩ := hcL.2 (φC' z')
    let e := (rM y) ^ t * ((lM x) ^ s)⁻¹
    have he : bM e = 1 := by
      simp only [e, map_mul, map_inv, map_zpow, cr, cl]
      rw [← hy, ← hx, map_zpow, map_zpow, sq', ← zpow_mul, ← zpow_mul, mul_comm s t, mul_inv_cancel]
    obtain ⟨w, hw1, hwe⟩ := hbL.1 e he
    have hpb : rM (y ^ (t * w)) = lM (x ^ (s * w)) := by
      have : (rM y) ^ (t * w) * ((lM x) ^ (s * w))⁻¹ = 1 := by
        rw [zpow_mul, zpow_mul, ← inv_zpow, ← mul_zpow]
        exact hwe
      rw [map_zpow, map_zpow]
      exact mul_inv_eq_one.1 this
    obtain ⟨z, hz1, hz2⟩ := ho_pullback r l h₀ (k + 1) (y ^ (t * w)) (x ^ (s * w)) hpb
    have hz1' : φY z = y ^ (t * w) := hz1
    have hz2' : φC z = x ^ (s * w) := hz2
    refine ⟨s * t * w, Submonoid.mul_mem _ (Submonoid.mul_mem _ hs1 ht1) hw1, z, ?_⟩
    symm
    refine mul_inv_eq_one.1 (inj' _ ?_ ?_)
    · rw [map_mul, map_inv, cY, hz1', map_zpow, map_zpow, ← hy, ← zpow_mul, mul_inv_eq_one,
        show s * (t * w) = s * t * w by ring]
    · rw [map_mul, map_inv, cC, hz2', map_zpow, map_zpow, ← hx, ← zpow_mul, mul_inv_eq_one,
        show t * (s * w) = s * t * w by ring]

end Groups

section Square

theorem SLocM.congr {G H : Type*} [CommGroup G] [CommGroup H] {φ ψ : G →* H} (h : ∀ a, φ a = ψ a)
    (hφ : SLocM p φ) : SLocM p ψ := by
  have : φ = ψ := MonoidHom.ext h
  subst this
  exact hφ

theorem SLocM.of_comp_bijective {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K] {φ : H →* K}
    {g : G →* H} (hφ : Function.Bijective φ) (h : SLocM p (φ.comp g)) : SLocM p g := by
  refine ⟨fun a ha => h.1 a (by rw [MonoidHom.comp_apply, ha, map_one]), fun b => ?_⟩
  obtain ⟨s, hs, a, ha⟩ := h.2 (φ b)
  exact ⟨s, hs, a, hφ.1 (by rw [map_zpow]; exact ha)⟩

variable {P Y B C P' Y' B' C' : Type*} [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace P'] [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']
  {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}

/-- A section of the right leg gives the Mayer–Vietoris surjectivity. -/
theorem mvSurj_of_section (σ : C(B, C)) (hσ : l.comp σ = ContinuousMap.id B) {y₀ : Y} {c₀ : C}
    (h₀ : r y₀ = l c₀) (hc₀ : σ (l c₀) = c₀) (n : ℕ) : MVSurj r l n h₀ := by
  intro w
  refine ⟨1, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom σ hc₀ w, ?_⟩
  rw [map_one, one_mul, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply,
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
  exact ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr hσ _ rfl w).trans (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply w)).symm

theorem section_fix (σ : C(B, C)) (hσ : l.comp σ = ContinuousMap.id B) {c₀ : C} (h : ∃ z, σ z = c₀) :
    σ (l c₀) = c₀ := by
  obtain ⟨z, rfl⟩ := h
  exact congrArg σ (DFunLike.congr_fun hσ z)

variable {pY : C(P, Y)} {pC : C(P, C)} (hP : r.comp pY = l.comp pC)
  {pY' : C(P', Y')} {pC' : C(P', C')} (hP' : r'.comp pY' = l'.comp pC')
  (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r) (h2 : l'.comp c = b.comp l)
  (η : C(P, P')) (hη1 : pY'.comp η = a.comp pY) (hη2 : pC'.comp η = c.comp pC)

include h1 h2 in
/-- **Localization of homotopy-cartesian squares with split right legs.** -/
theorem isWeakHomotopyEquivalence_hoLift_of_sLoc (x₀ : P)
    [PathConnectedSpace P'] [SimplyConnectedSpace P']
    [PathConnectedSpace Y'] [PathConnectedSpace B'] [PathConnectedSpace C']
    (hY1 : ∀ y : Y', Subsingleton (HomotopyGroup (Fin 1) Y' y))
    (hB1 : ∀ z : B', Subsingleton (HomotopyGroup (Fin 1) B' z))
    (hC1 : ∀ z : C', Subsingleton (HomotopyGroup (Fin 1) C' z))
    (σ : C(B, C)) (hσ : l.comp σ = ContinuousMap.id B) (hc₀ : σ (l (pC x₀)) = pC x₀)
    (σ' : C(B', C')) (hσ' : l'.comp σ' = ContinuousMap.id B') (hc₀' : σ' (l' (pC' (η x₀))) = pC' (η x₀))
    (hbase : ∀ k : ℕ, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
      (hoLift r l pY pC hP) (rfl : hoLift r l pY pC hP x₀ = hoLift r l pY pC hP x₀)))
    (hηL : ∀ k, SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) η (rfl : η x₀ = η x₀)))
    (haL : ∀ k, SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) a
      (DFunLike.congr_fun hη1 x₀).symm))
    (hcL : ∀ k, SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) c
      (DFunLike.congr_fun hη2 x₀).symm))
    (hb : b (l (pC x₀)) = l' (pC' (η x₀)))
    (hbL : ∀ k, SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) b hb))
    (hlocP : ∀ k, StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p)
      (HomotopyGroup (Fin (k + 2)) P' (η x₀)))
    (hlocY : ∀ k, StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p)
      (HomotopyGroup (Fin (k + 2)) Y' (pY' (η x₀))))
    (hlocC : ∀ k, StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p)
      (HomotopyGroup (Fin (k + 2)) C' (pC' (η x₀))))
    (hlocB : ∀ k, StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p)
      (HomotopyGroup (Fin (k + 2)) B' (l' (pC' (η x₀))))) :
    (hoLift r' l' pY' pC' hP').IsWeakHomotopyEquivalence := by
  have h₀ : r (pY x₀) = l (pC x₀) := DFunLike.congr_fun hP x₀
  have h₀' : r' (pY' (η x₀)) = l' (pC' (η x₀)) := DFunLike.congr_fun hP' (η x₀)
  have hs := fun n => mvSurj_of_section σ hσ h₀ hc₀ n
  have hs' := fun n => mvSurj_of_section σ' hσ' h₀' hc₀' n
  let H := ModP.hoPbMap a b c h1 h2
  have hHc : H.comp (hoLift r l pY pC hP) = (hoLift r' l' pY' pC' hP').comp η :=
    hoPbMap_hoLift a b c h1 h2 pY pC hP pY' pC' hP' η hη1 hη2
  have HX : H (hoPoint r l (pC x₀) (pY x₀) h₀) = hoPoint r' l' (pC' (η x₀)) (pY' (η x₀)) h₀' :=
    DFunLike.congr_fun hHc x₀
  have hHL := fun k => sLocM_hoPbMap p a b c h1 h2 k h₀ h₀' (DFunLike.congr_fun hη1 x₀).symm
    (DFunLike.congr_fun hη2 x₀).symm hb HX (hs (k + 1)) (hs' (k + 1)) (haL k) (hcL k) (hbL k)
  have hk : ∀ k, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
      (hoLift r' l' pY' pC' hP') (rfl : hoLift r' l' pY' pC' hP' (η x₀) = _)) := by
    intro k
    refine bijective_of_sLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) η rfl)
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) H HX).comp
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (hoLift r l pY pC hP) rfl))
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (hoLift r' l' pY' pC' hP') rfl)
      (fun t => mapHom_comp_eq _ _ _ _ hHc.symm rfl rfl rfl HX t) (hηL k)
      (SLocM.comp_bijective p (hHL k) (hbase k)) (hlocP k) ?_
    exact isLocalMul_hoPullback p r' l' k h₀' (hs' (k + 1)) (hlocY k) (hlocC k) (hlocB k)
  have hsc : SimplyConnectedSpace (hoPullback r' l') :=
    ho_simplyConnected r' l' h₀' hY1 hB1 hC1 (hs' 0)
  refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective (η x₀)).2 fun n => ?_
  rcases n with _ | _ | k
  · have : Subsingleton (HomotopyGroup (Fin 0) P' (η x₀)) :=
      StableAdams.ArithmeticFractureSquare.BKCompleteness.subsingleton_homotopyGroup_zero_of_pathConnected _
    have : Subsingleton (HomotopyGroup (Fin 0) (hoPullback r' l') (hoLift r' l' pY' pC' hP' (η x₀))) :=
      StableAdams.ArithmeticFractureSquare.BKCompleteness.subsingleton_homotopyGroup_zero_of_pathConnected _
    exact StableAdams.ArithmeticFractureSquare.BKCompleteness.bijective_of_subsingleton _
  · have : Subsingleton (HomotopyGroup (Fin 1) P' (η x₀)) :=
      SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    have : Subsingleton (HomotopyGroup (Fin 1) (hoPullback r' l') (hoLift r' l' pY' pC' hP' (η x₀))) :=
      SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    exact StableAdams.ArithmeticFractureSquare.BKCompleteness.bijective_of_subsingleton _
  · have e : (HomotopyGroup.map (N := Fin (k + 2)) (x := η x₀) (hoLift r' l' pY' pC' hP') rfl) =
        ⇑(StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (x := η x₀) (hoLift r' l' pY' pC' hP') rfl) :=
      funext fun t => (sffc_map_eq (x := η x₀) _ rfl t).symm
    rw [e]
    exact hk k

end Square

end StableAdams.ArithmeticFractureSquare.SerreLocal
