module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.BarEdge
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.GammaSpace
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UniversalProperty
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.ComponentsGroupCompletion
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.Reduction
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level one on `π₁`: the bar edge is natural

* **`barEdge_natural`**: for a Γ-map `φ : B ⟶ B'`, the bar edge `π₀ B(𝟏) → π₁ |∇(B)₁|` (canonical `barEdge`)
  intertwines `π₀(φ(𝟏))` and `π₁ |∇(φ)₁|`;
* **`barEdge_eq_unit`**, **`barEdge_mul`**, **`pi1_mul_comm`**: the bar edge is the canonical completion unit on
  components (through the canonical `gasPiZeroMulEquiv`, `oneIsoPi`), hence multiplicative, and `π₁ |∇(B)₁|` is
  commutative;
* **`barEdge_bijective`**: for grouplike `B` the bar edge is bijective (`realAdjoint_nabla_zero_weak`);
* **`pi1_bijective_of_pi0_groupCompletion`** (generic, any universe): if `φ : A ⟶ B` is a map of special Γ-spaces,
  `B` grouplike, and `π₀ φ(𝟏)` is the group completion, then `π₁ |∇(φ)₁|` is bijective;
* **`pi1_unit_bijective`**: for the actual unit `unitΓ : KGeom ⟶ sGamma`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.Spectrum

/-! ### Generic: the bar edge is the canonical completion unit on components -/

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Pi1Gen

universe u

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
  StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion PtSSet Spectrum

/-- **The bar edge is the canonical unit on components**, through `π₀ G^s_B(𝟏) ≃* π₁ |∇(B_𝟏)₁| ≃* π₁ |∇(B)₁|`. -/
theorem barEdge_eq_unit (B : GammaSpace.{u}) (hB : B.IsSpecial) (c : (lev (srcSp B hB) 1).π₀) :
    barEdge B c = oneIsoPi B (gasPiZeroMulEquiv B hB (unitPi0Hom B hB c)) := by
  induction c using SSet.π₀.rec with | mk y => ?_
  let y' : (toSSet.obj ((nablaFunctor.obj (shift B (FinPt.of 1))).E 0)) _⦋0⦌ :=
    B.act (oneSmash (FinPt.of 1)).inv (op ⦋0⦌) y
  let z : (lev (srcSp B hB) 1) _⦋0⦌ := B.act smashRightInv (op ⦋0⦌) y'
  have hy : B.act (oneSmash (FinPt.of 1)).hom (op ⦋0⦌) y' = y :=
    (B.act_comp _ _ _ y).symm.trans
      ((congrArg (fun g => B.act g (op ⦋0⦌) y) (oneSmash (FinPt.of 1)).inv_hom_id).trans (B.act_id _ y))
  have hz : B.act (FinPt.smashRight (FinPt.of 1) (FinPt.of 1) 1) (op ⦋0⦌) z = y' :=
    (B.act_comp _ _ _ y').symm.trans
      ((congrArg (fun g => B.act g (op ⦋0⦌) y') smashRightInv_comp).trans (B.act_id _ y'))
  have hzy : z = y :=
    (B.act_comp _ _ _ y).symm.trans
      ((congrArg (fun g => B.act g (op ⦋0⦌) y) oneSmash_inv_smashRightInv).trans (B.act_id _ y))
  have h1 : barEdge B (SSet.π₀.mk y) =
      oneIsoPi B (piZeroToPiOne (nablaFunctor.obj (shift B (FinPt.of 1))) (SSet.π₀.mk y')) := by
    rw [← barEdge_oneIso, hy]
  have h2 : piZeroToPiOne (nablaFunctor.obj (shift B (FinPt.of 1))) (SSet.π₀.mk y') =
      gasPiZeroMulEquiv B hB (unitPi0Hom B hB (SSet.π₀.mk z)) := by
    rw [gas_unit_mk, hz]
  refine h1.trans ?_
  rw [h2, hzy]

/-- **The bar edge is natural** in Γ-maps. -/
theorem barEdge_natural {B B' : GammaSpace.{u}} (φ : B ⟶ B') (a : (toSSet.obj (B.obj.obj (FinPt.of 1))).π₀) :
    barEdge B' (SSet.mapπ₀ (toSSet.map (φ.hom.app (FinPt.of 1))) a) =
      PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap (rl (nablaFunctor.map φ) 1) (rl_pt (nablaFunctor.map φ) 1) (barEdge B a) := by
  unfold barEdge
  rw [← piZeroToPiOne_naturality]
  congr 1
  induction a using SSet.π₀.rec with | mk x => ?_
  have h := congrArg (fun g => (g.app (op ⦋0⦌)).toFun x) (nablaZeroIso_inv_naturality φ)
  exact congrArg SSet.π₀.mk h.symm

/-- **The bar edge is multiplicative.** -/
theorem barEdge_mul (B : GammaSpace.{u}) (hB : B.IsSpecial) (a b : (lev (srcSp B hB) 1).π₀) :
    barEdge B (a * b) = barEdge B a * barEdge B b := by
  rw [barEdge_eq_unit B hB, barEdge_eq_unit B hB a, barEdge_eq_unit B hB b, map_mul, map_mul, map_mul]

/-- **`π₁ |∇(B)₁|` is commutative** for special `B`: it is `π₀ G^s_B(𝟏)`. -/
theorem pi1_mul_comm (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (x y : HomotopyGroup (Fin 1) (|toSSet.obj ((nablaFunctor.obj B).E 1)|) ((nablaFunctor.obj B).rb 1)) :
    x * y = y * x := by
  let e := (gasPiZeroMulEquiv B hB).trans (oneIsoPi B)
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, mul_comm]

section Crit

variable {A B : GammaSpace.{u}} (hA : A.IsSpecial) (hB : B.IsSpecial) (φ : A ⟶ B)

/-- A Γ-map on components, for the canonical component monoids. -/
def pi0Can : (lev (srcSp A hA) 1).π₀ →* (lev (srcSp B hB) 1).π₀ where
  toFun := SSet.mapπ₀ (fLev (ObjectProperty.homMk φ : srcSp A hA ⟶ srcSp B hB) 1)
  map_one' := mapπ₀_fLev_one _
  map_mul' := mapπ₀_fLev_mul _

/-- `π₁ |∇(B)₁|`. -/
abbrev PiOne (B : GammaSpace.{u}) : Type u :=
  HomotopyGroup (Fin 1) (|toSSet.obj ((nablaFunctor.obj B).E 1)|) ((nablaFunctor.obj B).rb 1)

/-- `π₁ |∇(B)₁|` as a commutative group. -/
@[instance_reducible]
def piOneCommGroup : CommGroup (PiOne B) :=
  { (inferInstance : Group (PiOne B)) with mul_comm := pi1_mul_comm B hB }

/-- The bar edge as a monoid map. -/
def edgeHom : (lev (srcSp B hB) 1).π₀ →* PiOne B where
  toFun := barEdge B
  map_one' := by rw [barEdge_eq_unit B hB, map_one, map_one, map_one]
  map_mul' := barEdge_mul B hB

include hB in
theorem barEdge_bijective (hg : IsGrouplike (GrouplikeOmegaSpectrum.spB B hB)) : Function.Bijective (barEdge B) := by
  have h1 := piZeroToPiOne_bijective (nablaFunctor.obj B) (GrouplikeOmegaSpectrum.realAdjoint_nabla_zero_weak hB hg)
  let e := PtSSet.toSSet.mapIso B.nablaZeroIso
  have h2 : Function.Bijective (SSet.mapπ₀ e.inv) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨SSet.mapπ₀ e.hom, fun a => ?_, fun a => ?_⟩
    · rw [← SSet.mapπ₀_comp_apply, Iso.inv_hom_id, SSet.mapπ₀_id_apply]
    · rw [← SSet.mapπ₀_comp_apply, Iso.hom_inv_id, SSet.mapπ₀_id_apply]
  exact h1.comp h2

/-- **Recognition on `π₁` at level one.** Let `φ : A ⟶ B` be a map of special Γ-spaces with `B` grouplike, whose
component map `π₀ A(𝟏) → π₀ B(𝟏)` is the group completion. Then `π₁ |∇(φ)₁| : π₁ |∇(A)₁| → π₁ |∇(B)₁|` is
bijective. (`A` need not be grouplike.) -/
theorem pi1_bijective_of_pi0_groupCompletion (hg : IsGrouplike (GrouplikeOmegaSpectrum.spB B hB))
    (hφ : ∀ (G : Type u) [CommGroup G] (f : (lev (srcSp A hA) 1).π₀ →* G),
      ∃! g : (lev (srcSp B hB) 1).π₀ →* G, g.comp (pi0Can hA hB φ) = f) :
    Function.Bijective (hgHom (rl (nablaFunctor.map φ) 1) (rl_pt (nablaFunctor.map φ) 1)) := by
  let _ := piOneCommGroup hA
  let _ := piOneCommGroup hB
  let u1 : PiOne A →* PiOne B := hgHom (rl (nablaFunctor.map φ) 1) (rl_pt (nablaFunctor.map φ) 1)
  have nat : ∀ a, u1 (barEdge A a) = barEdge B (pi0Can hA hB φ a) := fun a =>
    (barEdge_natural φ a).symm
  have extA : ∀ (h₁ h₂ : PiOne A →* PiOne A), (∀ a, h₁ (barEdge A a) = h₂ (barEdge A a)) → h₁ = h₂ := by
    intro h₁ h₂ h
    obtain ⟨_, _, uniq⟩ := GrouplikeOmegaSpectrum.pi1_nabla_one_groupCompletion A hA (PiOne A) (h₂.comp (edgeHom hA))
    have e1 := uniq (MonoidHom.toAdditive h₁) (fun a => congrArg Additive.ofMul (h a))
    have e2 := uniq (MonoidHom.toAdditive h₂) (fun a => rfl)
    exact MonoidHom.toAdditive.injective (e1.trans e2.symm)
  obtain ⟨g, hg1, -⟩ := hφ (PiOne A) (edgeHom hA)
  let eB := MulEquiv.ofBijective (edgeHom hB) (barEdge_bijective hB hg)
  let v : PiOne B →* PiOne A := g.comp eB.symm.toMonoidHom
  have hvu : v.comp u1 = MonoidHom.id _ := extA _ _ fun a => by
    change g (eB.symm (u1 (barEdge A a))) = barEdge A a
    calc g (eB.symm (u1 (barEdge A a))) = g (eB.symm (eB (pi0Can hA hB φ a))) :=
          congrArg (fun t => g (eB.symm t)) (nat a)
      _ = g (pi0Can hA hB φ a) := by rw [MulEquiv.symm_apply_apply]
      _ = barEdge A a := congrArg (fun F : (lev (srcSp A hA) 1).π₀ →* PiOne A => F a) hg1
  have hug : u1.comp g = edgeHom hB := by
    obtain ⟨_, _, uniq⟩ := hφ (PiOne B) ((edgeHom hB).comp (pi0Can hA hB φ))
    refine (uniq (u1.comp g) ?_).trans (uniq (edgeHom hB) rfl).symm
    ext a
    change u1 (g (pi0Can hA hB φ a)) = barEdge B (pi0Can hA hB φ a)
    exact (congrArg u1 (congrArg (fun F : (lev (srcSp A hA) 1).π₀ →* PiOne A => F a) hg1)).trans (nat a)
  have huv : ∀ y, u1 (v y) = y := fun y => by
    obtain ⟨c, rfl⟩ := eB.surjective y
    change u1 (g (eB.symm (eB c))) = eB c
    rw [MulEquiv.symm_apply_apply]
    exact congrArg (fun F : (lev (srcSp B hB) 1).π₀ →* PiOne B => F c) hug
  refine ⟨fun x y hxy => ?_, fun y => ⟨v y, huv y⟩⟩
  have h := congrArg v hxy
  rwa [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hvu, MonoidHom.id_apply, MonoidHom.id_apply] at h

end Crit

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Pi1Gen

/-! ### The actual unit -/

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
  StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion PtSSet Spectrum Pi1Gen

/-- Monoid maps from the canonical component monoid to `piZeroCommMonoid` ones (same multiplication and unit). -/
def toPz {A : GammaSpace.{0}} (hA : A.IsSpecial) {G : Type} [Monoid G] (f : (lev (srcSp A hA) 1).π₀ →* G) :
    letI := A.piZeroCommMonoid hA
    (A.level 1).π₀ →* G :=
  letI := A.piZeroCommMonoid hA
  { toFun := f
    map_one' := f.map_one
    map_mul' := fun a b =>
      (congrArg f (pMul_eq_piZeroMul ⟨A, hA⟩ a b).symm).trans (f.map_mul a b) }

/-- The converse transport. -/
def ofPz {A : GammaSpace.{0}} (hA : A.IsSpecial) {G : Type} [Monoid G]
    (f : letI := A.piZeroCommMonoid hA; (A.level 1).π₀ →* G) : (lev (srcSp A hA) 1).π₀ →* G :=
  letI := A.piZeroCommMonoid hA
  { toFun := f
    map_one' := f.map_one
    map_mul' := fun a b =>
      (congrArg f (pMul_eq_piZeroMul ⟨A, hA⟩ a b)).trans (f.map_mul a b) }

/-- **The actual unit on components is the group completion**, for the canonical component monoids. -/
theorem unitPi0Can_groupCompletion (G : Type) [CommGroup G] (f : (lev (srcSp KGeom KGeom_isSpecial) 1).π₀ →* G) :
    ∃! g : (lev (srcSp sGamma sGamma_isSpecial) 1).π₀ →* G,
      g.comp (pi0Can KGeom_isSpecial sGamma_isSpecial unitΓ) = f := by
  obtain ⟨g', hg', uq⟩ := unitPi0_groupCompletion G (toPz KGeom_isSpecial f)
  refine ⟨ofPz sGamma_isSpecial g', ?_, fun g₂ hg₂ => ?_⟩
  · exact DFunLike.ext _ _ fun a => congrArg (fun F => F a) hg'
  · have h := uq (toPz sGamma_isSpecial g₂)
      (DFunLike.ext _ _ fun a => congrArg (fun F => F a) hg₂)
    exact DFunLike.ext _ _ fun s => congrArg (fun F => F s) h

/-- **`π₁ |∇(unitΓ)₁| : π₁ |∇(KGeom)₁| → π₁ |∇(sGamma)₁|` is bijective.** -/
theorem pi1_unit_bijective :
    Function.Bijective (hgHom (rl (nablaFunctor.map unitΓ) 1) (rl_pt (nablaFunctor.map unitΓ) 1)) :=
  pi1_bijective_of_pi0_groupCompletion KGeom_isSpecial sGamma_isSpecial unitΓ sSp_grouplike
    unitPi0Can_groupCompletion

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
