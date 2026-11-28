module

public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.ClosedHEPUnit
public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.FiberBundle.Join.WeakJoin
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Basic
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.FiberBundle.Join.PrincipalCharts
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.QuotientMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite CGWH products of the join bundle

Models.
* `EN G n = KPi (EJ G) n` and `BN G n = KPi (BJ G) n` (CGWH products), `N = Fin n → G` with the
  product topology (locally compact Hausdorff, hence already CGWH: `kProdHomeomorphProd`).
* The right action `actN e h = (e_i · h_i)_i`, packaged as `MulAction (Fin n → G)ᵐᵒᵖ (EN G n)`.
* `projN = (projBJ)^n : EN G n → BN G n`.
* `kPiPerm σ`: `ρ_σ(x)_i = x_{σ⁻¹ i}` on any `KPi Y n`; on the group it is `BorelGroups.wreathAction`.
* A homomorphism `φ` acts on the group coordinatewise by `MonoidHom.compLeft φ`, which commutes
  with `BorelGroups.wreathAction` (`compLeft_wreathAction`).
-/

open Set Topology StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite StableAdams.ArithmeticFractureSquare.TopJoin
  StableAdams.ArithmeticFractureSquare.SuspensionSmash

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ProductJoin

/-! ### Generic finite CGWH powers

Generic `KPi` API. -/

section Generic

variable {Y Z W : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W] (n : ℕ)

instance isGeneratedBy_kPi : IsGeneratedBy tests.{u} (KPi Y n) :=
  isGeneratedBy_of_uCompactlyGeneratedSpace _

instance t2Space_kPi' [T2Space Y] : T2Space (KPi Y n) := t2Space_kPi n

theorem continuous_kPi_apply (i : Fin n) : Continuous fun x : KPi Y n => KPi.toPi Y n x i :=
  (continuous_apply i).comp (KPi.continuous_toPi Y n)

/-- The coordinatewise map `f^n`. -/
def kPiMap (f : Y → Z) (x : KPi Y n) : KPi Z n := KPi.ofPi Z n fun i => f (KPi.toPi Y n x i)

theorem continuous_kPiMap {f : Y → Z} (hf : Continuous f) : Continuous (kPiMap n f) :=
  (KPi.continuous_iff Z n _).2 (continuous_pi fun i => hf.comp (continuous_kPi_apply n i))

theorem kPiMap_id : kPiMap n (id : Y → Y) = id := rfl

theorem kPiMap_comp (g : Z → W) (f : Y → Z) : kPiMap n (g ∘ f) = kPiMap n g ∘ kPiMap n f := rfl

/-- The coordinate permutation `ρ_σ(x)_i = x_{σ⁻¹ i}`. -/
def kPiPerm (σ : Equiv.Perm (Fin n)) (x : KPi Y n) : KPi Y n :=
  KPi.ofPi Y n fun i => KPi.toPi Y n x (σ.symm i)

theorem continuous_kPiPerm (σ : Equiv.Perm (Fin n)) : Continuous (kPiPerm (Y := Y) n σ) :=
  (KPi.continuous_iff Y n _).2 (continuous_pi fun i => continuous_kPi_apply n (σ.symm i))

theorem kPiPerm_one : kPiPerm (Y := Y) n 1 = id := rfl

theorem kPiPerm_mul (σ τ : Equiv.Perm (Fin n)) :
    kPiPerm (Y := Y) n (σ * τ) = kPiPerm n σ ∘ kPiPerm n τ := rfl

theorem kPiMap_kPiPerm (f : Y → Z) (σ : Equiv.Perm (Fin n)) (x : KPi Y n) :
    kPiMap n f (kPiPerm n σ x) = kPiPerm n σ (kPiMap n f x) := rfl

/-- **Products of contractible spaces.** A finite CGWH power of a contractible space is
contractible (the coordinatewise product of a contraction). -/
theorem contractibleSpace_kPi [ContractibleSpace Y] : ContractibleSpace (KPi Y n) := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic Y
  have : Nonempty (KPi Y n) := ⟨KPi.ofPi Y n fun _ => c⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨KPi.ofPi Y n fun _ => c, ⟨?_⟩⟩
  let F : unitInterval × KPi Y n → KPi Y n := fun p =>
    KPi.ofPi Y n fun i => H (p.1, KPi.toPi Y n p.2 i)
  have hF : Continuous F := by
    have : IsGeneratedBy tests.{u} (KPi Y n × ULift.{u} unitInterval) := isGeneratedBy_prod _
    let e : KPi Y n × ULift.{u} unitInterval ≃ₜ unitInterval × KPi Y n :=
      (Homeomorph.prodComm _ _).trans (Homeomorph.ulift.prodCongr (Homeomorph.refl _))
    have h : Continuous (F ∘ e) :=
      (KPi.continuous_iff Y n _).2 (continuous_pi fun i => H.continuous.comp
        ((continuous_uliftDown.comp continuous_snd).prodMk
          ((continuous_kPi_apply n i).comp continuous_fst)))
    have : F = (F ∘ e) ∘ e.symm := by funext p; simp
    rw [this]
    exact h.comp e.symm.continuous
  exact
    { toFun := F
      continuous_toFun := hF
      map_zero_left := fun x => by
        show (fun i => H (0, KPi.toPi Y n x i)) = KPi.toPi Y n x
        funext i; exact H.apply_zero _
      map_one_left := fun x => by
        show (fun i => H (1, KPi.toPi Y n x i)) = fun _ => c
        funext i; exact H.apply_one _ }

/-- The zero-factor model: `KPi Y 0` is a point. -/
instance unique_kPi_zero : Unique (KPi Y 0) := inferInstanceAs (Unique (Fin 0 → Y))

end Generic

/-! ### The product bundle -/

variable (G : Type u) [TopologicalSpace G] [Group G] (n : ℕ)

/-- `E_N = (E^J G)^n` (CGWH product). -/
abbrev EN : Type u := KPi (EJ G) n

/-- `B_N = (B^J G)^n` (CGWH product). -/
abbrev BN : Type u := KPi (BJ G) n

variable {G n}

/-- The coordinatewise right action `(e h)_i = e_i · h_i` of `N = G^n`. -/
def actN (e : EN G n) (h : Fin n → G) : EN G n :=
  KPi.ofPi _ n fun i => rightAct (KPi.toPi _ n e i) (h i)

theorem actN_one (e : EN G n) : actN e 1 = e := by
  show (fun i => rightAct (KPi.toPi _ n e i) 1) = KPi.toPi _ n e
  funext i; rw [rightAct, op_one, one_smul]

theorem actN_mul (e : EN G n) (h k : Fin n → G) : actN e (h * k) = actN (actN e h) k := by
  show (fun i => rightAct (KPi.toPi _ n e i) (h i * k i)) = _
  funext i; exact rightAct_mul _ _ _

/-- The right action as a `MulAction` of `Nᵐᵒᵖ`. -/
instance : MulAction (Fin n → G)ᵐᵒᵖ (EN G n) where
  smul h e := actN e h.unop
  one_smul e := actN_one e
  mul_smul a b e := by
    change actN e (b.unop * a.unop) = actN (actN e b.unop) a.unop
    exact actN_mul _ _ _

theorem op_smul_eq_actN (h : Fin n → G) (e : EN G n) : op h • e = actN e h := rfl

variable (G n) in
/-- The coordinate projection `E_N → B_N`. -/
def projN : EN G n → BN G n := kPiMap n projBJ

theorem projN_apply (e : EN G n) (i : Fin n) :
    KPi.toPi _ n (projN G n e) i = projBJ (KPi.toPi _ n e i) := rfl

theorem projN_actN (e : EN G n) (h : Fin n → G) : projN G n (actN e h) = projN G n e := by
  show (fun i => projBJ (rightAct (KPi.toPi _ n e i) (h i))) = fun i => projBJ (KPi.toPi _ n e i)
  funext i; exact projBJ_rightAct _ _

/-- **Fibers are orbits.** -/
theorem projN_eq_projN_iff {e e' : EN G n} :
    projN G n e = projN G n e' ↔ ∃ h : Fin n → G, actN e' h = e := by
  refine ⟨fun hee => ?_, fun ⟨h, hh⟩ => hh ▸ projN_actN e' h⟩
  have := fun i => projBJ_eq_projBJ_iff.1 (congrFun hee i)
  choose h hh using this
  exact ⟨h, funext hh⟩

section Topology

variable [IsTopologicalGroup G]

theorem continuous_projN : Continuous (projN G n) := continuous_kPiMap n continuous_projBJ

variable [T2Space G] [LocallyCompactSpace G]

instance : IsGeneratedBy tests.{u} (EJ G) := isGeneratedBy_join

instance : IsGeneratedBy tests.{u} (BJ G) := isGeneratedBy_BJ

instance : T2Space (BJ G) := t2Space_BJ

/-- **The projection is a quotient map** (finite `k`-products preserve quotient maps). -/
theorem isQuotientMap_projN : IsQuotientMap (projN G n) := by
  have h1 := isQuotientMap_kifyMap_piMap.{u} (A := fun _ : Fin n => EJ G)
    (B := fun _ : Fin n => BJ G)
    (q := fun _ : Fin n => (⟨projBJ, continuous_projBJ⟩ : C(EJ G, BJ G)))
    fun _ => isQuotientMap_projBJ
  exact (kifyPiHomeomorphKPi (BJ G) n).isQuotientMap.comp
    (h1.comp (kifyPiHomeomorphKPi (EJ G) n).symm.isQuotientMap)

/-- **Joint continuity of the action** `E_N × N → E_N` (ordinary product). -/
theorem continuous_actN : Continuous fun p : EN G n × (Fin n → G) => actN p.1 p.2 := by
  have : IsGeneratedBy tests.{u} (EN G n × (Fin n → G)) := isGeneratedBy_prod _
  refine (KPi.continuous_iff _ n _).2 (continuous_pi fun i => ?_)
  exact continuous_rightAct.comp (((continuous_kPi_apply n i).comp continuous_fst).prodMk
    ((continuous_apply (A := fun _ : Fin n => G) i).comp continuous_snd))

end Topology

/-! ### The orbit quotient -/

variable (G n) in
/-- The actual orbit quotient `E_N / N`. -/
abbrev OrbN : Type u := Quotient (MulAction.orbitRel (Fin n → G)ᵐᵒᵖ (EN G n))

/-! ### Coordinate permutations -/

/-- `ρ_σ(e h) = ρ_σ(e) ρ_σ(h)`. -/
theorem kPiPerm_actN (σ : Equiv.Perm (Fin n)) (e : EN G n) (h : Fin n → G) :
    kPiPerm n σ (actN e h) = actN (kPiPerm n σ e) (BorelGroups.wreathAction n G σ h) := rfl

theorem kPiPerm_projN (σ : Equiv.Perm (Fin n)) (e : EN G n) :
    kPiPerm n σ (projN G n e) = projN G n (kPiPerm n σ e) := rfl

/-! ### Coordinatewise homomorphisms -/

section Change

variable {G' G'' : Type u} [TopologicalSpace G'] [TopologicalSpace G''] [Group G'] [Group G'']

theorem compLeft_wreathAction (φ : G →* G') (σ : Equiv.Perm (Fin n)) (h : Fin n → G) :
    MonoidHom.compLeft φ (Fin n) (BorelGroups.wreathAction n G σ h) =
      BorelGroups.wreathAction n G' σ (MonoidHom.compLeft φ (Fin n) h) := rfl

end Change

end StableAdams.ArithmeticFractureSquare.ProductJoin
