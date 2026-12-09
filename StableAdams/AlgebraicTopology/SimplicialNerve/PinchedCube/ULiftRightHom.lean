module

public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULift
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Full
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.RightPinch
import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.UniverseZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fixed right-Hom objects in an arbitrary universe

For `K : SSet.{u}`, `R_{S₊} K` and `R_W K` for the fixed resolutions lifted to `SSet.{u}`
(`SPlusU = SPlus ⋙ UL`, `WFU = WF ⋙ UL`): `(R_{S₊} K)_n = Hom(Sⁿ₊, K)`, `(R_W K)_n = Hom(Wⁿ, K)` and
`ρ* : g ↦ ρ_n ≫ g`. The universe-generic label models `SpU.{u}`, `WU.{u}` are identified with the
lifted fixed models, cosimplicially and compatibly with `ρ`; hence for an `SSet.{u}`-enriched category
on objects in `Type u`, `Map^R_{N_hc C}(x, y) ≅ R_{S₊} C(x, y)` and `Map_{N_hc C}(x, y) ≅ R_W C(x, y)`,
under which the right pinch is `ρ*`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification.Univ

universe u

namespace CoherentMapResU

open SSet CubeNerve Binerve Pinched MappingSpace CoherentHorn CoherentMapRes PinchedU

section Models

variable {m n : ℕ}

/-- `ULift.down` as an order isomorphism. -/
def dnL (n : ℕ) : Lb.{u} n →o Fin (n + 1) := ⟨ULift.down, fun _ _ h => h⟩

/-- `ULift.up` as an order isomorphism. -/
def upL (n : ℕ) : Fin (n + 1) →o Lb.{u} n := ⟨ULift.up, fun _ _ h => h⟩

/-- The label flags along `ULift.down`. -/
def spHom (n : ℕ) : SpU.{u} n ⟶ SpL.{u} n where
  app _ := TypeCat.ofHom fun F => ULift.up (F.image (dnL n))
  naturality _ _ θ := by
    ext F
    exact congrArg ULift.up (Flag.image_restrict _ _ F)

/-- The label flags along `ULift.up`. -/
def spInv (n : ℕ) : SpL.{u} n ⟶ SpU.{u} n where
  app _ := TypeCat.ofHom fun F => F.down.image (upL n)
  naturality _ _ θ := by
    ext F
    exact Flag.image_restrict _ _ F.down

/-- **The universe-generic `Sⁿ₊` is the lifted fixed one.** -/
def spIsoL (n : ℕ) : SpU.{u} n ≅ SpL.{u} n where
  hom := spHom n
  inv := spInv n
  hom_inv_id := by
    ext U F
    exact image_image_id _ _ (fun _ => rfl) F
  inv_hom_id := by
    ext U F
    exact congrArg ULift.up (image_image_id _ _ (fun _ => rfl) F.down)

/-- **The identification is cosimplicial.** -/
lemma spIsoL_natural (α : ⦋m⦌ ⟶ ⦋n⦌) :
    flagMap α.toOrderHom.uliftMap ≫ (spIsoL n).hom = (spIsoL m).hom ≫ SPlusU.{u}.map α := by
  ext U F
  exact congrArg ULift.up
    (image_image_comm α.toOrderHom.uliftMap (dnL n) (dnL m) α.toOrderHom (fun _ => rfl) F)

/-- The pairs of flags along `ULift.down`. -/
def wHom (n : ℕ) : WU.{u} n ⟶ WL.{u} n where
  app _ := TypeCat.ofHom fun w => ULift.up ⟨w.P.image (dnL n), w.N.image (dnL n).dual, fun a ha b hb => by
    obtain ⟨a', ha', rfl⟩ := mem_image_flag.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image_flag.1 hb
    exact w.le a' ha' b' hb'⟩
  naturality _ _ θ := by
    ext w
    exact congrArg ULift.up (WPair.ext' (Flag.image_restrict _ _ _) (Flag.image_restrict _ _ _))

/-- The pairs of flags along `ULift.up`. -/
def wInv (n : ℕ) : WL.{u} n ⟶ WU.{u} n where
  app _ := TypeCat.ofHom fun w => ⟨w.down.P.image (upL n), w.down.N.image (upL n).dual, fun a ha b hb => by
    obtain ⟨a', ha', rfl⟩ := mem_image_flag.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image_flag.1 hb
    exact w.down.le a' ha' b' hb'⟩
  naturality _ _ θ := by
    ext w
    exact WPU.ext' (Flag.image_restrict _ _ _) (Flag.image_restrict _ _ _)

/-- **The universe-generic `Wⁿ` is the lifted fixed one.** -/
def wIsoL (n : ℕ) : WU.{u} n ≅ WL.{u} n where
  hom := wHom n
  inv := wInv n
  hom_inv_id := by
    ext U w
    exact WPU.ext' (image_image_id _ _ (fun _ => rfl) _) (image_image_id _ _ (fun _ => rfl) _)
  inv_hom_id := by
    ext U w
    exact congrArg ULift.up
      (WPair.ext' (image_image_id _ _ (fun _ => rfl) _) (image_image_id _ _ (fun _ => rfl) _))

/-- **The identification is cosimplicial.** -/
lemma wIsoL_natural (α : ⦋m⦌ ⟶ ⦋n⦌) : WMapU α ≫ (wIsoL n).hom = (wIsoL m).hom ≫ WFU.{u}.map α := by
  ext U w
  exact congrArg ULift.up
    (WPair.ext' (image_image_comm α.toOrderHom.uliftMap (dnL n) (dnL m) α.toOrderHom (fun _ => rfl) _)
      (image_image_comm α.toOrderHom.uliftMap.dual (dnL n).dual (dnL m).dual α.toOrderHom.dual
        (fun _ => rfl) _))

/-- **The identifications are compatible with `ρ`.** -/
lemma wIsoL_rho (n : ℕ) : (wIsoL n).hom ≫ rhoL n = rhoU n ≫ (spIsoL n).hom := rfl

end Models

/-! ### The fixed right-Hom objects in `SSet.{u}` -/

section FixedRHom

variable (K : SSet.{u})

/-- **`R_{S₊} K`** for the fixed pinched cubes in `SSet.{u}`: `(R_{S₊} K)_n = Hom(Sⁿ₊, K)`. -/
def RSfixU : SSet.{u} where
  obj U := ULift.{u} (SPlusU.{u}.obj U.unop ⟶ K)
  map θ := TypeCat.ofHom fun g => ULift.up (SPlusU.map θ.unop ≫ g.down)
  map_id U := by
    ext g : 3
    apply ULift.ext
    change SPlusU.map (𝟙 U.unop) ≫ g.down = g.down
    rw [SPlusU.map_id, Category.id_comp]
  map_comp θ θ' := by
    ext g : 3
    apply ULift.ext
    change SPlusU.map (θ'.unop ≫ θ.unop) ≫ g.down = SPlusU.map θ'.unop ≫ SPlusU.map θ.unop ≫ g.down
    rw [SPlusU.map_comp, Category.assoc]

/-- **`R_W K`** for the fixed prism resolution in `SSet.{u}`: `(R_W K)_n = Hom(Wⁿ, K)`. -/
def RWfixU : SSet.{u} where
  obj U := ULift.{u} (WFU.{u}.obj U.unop ⟶ K)
  map θ := TypeCat.ofHom fun g => ULift.up (WFU.map θ.unop ≫ g.down)
  map_id U := by
    ext g : 3
    apply ULift.ext
    change WFU.map (𝟙 U.unop) ≫ g.down = g.down
    rw [WFU.map_id, Category.id_comp]
  map_comp θ θ' := by
    ext g : 3
    apply ULift.ext
    change WFU.map (θ'.unop ≫ θ.unop) ≫ g.down = WFU.map θ'.unop ≫ WFU.map θ.unop ≫ g.down
    rw [WFU.map_comp, Category.assoc]

/-- **`ρ* : R_{S₊} K → R_W K`** for the fixed resolutions in `SSet.{u}`. -/
def rhoFixU : RSfixU K ⟶ RWfixU K where
  app U := TypeCat.ofHom fun g => ULift.up (rhoL _ ≫ g.down)
  naturality U V θ := by
    ext g : 3
    apply ULift.ext
    change rhoL _ ≫ SPlusU.map θ.unop ≫ g.down = WFU.map θ.unop ≫ rhoL _ ≫ g.down
    rfl

/-- **The universe-generic and fixed `R_{S₊} K` agree.** -/
noncomputable def RSIsoU : RS.{u, u} K ≅ RSfixU K :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun g => ULift.up ((spIsoL U.unop.len).inv ≫ g.down)
      invFun := fun g => ULift.up ((spIsoL U.unop.len).hom ≫ g.down)
      left_inv := fun g => ULift.ext (Iso.hom_inv_id_assoc _ _)
      right_inv := fun g => ULift.ext (Iso.inv_hom_id_assoc _ _) }) (fun {U V} θ => by
    ext g : 3
    apply ULift.ext
    change (spIsoL V.unop.len).inv ≫ flagMap θ.unop.toOrderHom.uliftMap ≫ g.down =
      SPlusU.map θ.unop ≫ (spIsoL U.unop.len).inv ≫ g.down
    have key := inv_comp_of (spIsoL V.unop.len) (spIsoL U.unop.len) _ _ (spIsoL_natural θ.unop)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.down) key).trans (Category.assoc _ _ _)))

/-- **The universe-generic and fixed `R_W K` agree.** -/
noncomputable def RWIsoU : RW.{u, u} K ≅ RWfixU K :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun g => ULift.up ((wIsoL U.unop.len).inv ≫ g.down)
      invFun := fun g => ULift.up ((wIsoL U.unop.len).hom ≫ g.down)
      left_inv := fun g => ULift.ext (Iso.hom_inv_id_assoc _ _)
      right_inv := fun g => ULift.ext (Iso.inv_hom_id_assoc _ _) }) (fun {U V} θ => by
    ext g : 3
    apply ULift.ext
    change (wIsoL V.unop.len).inv ≫ WMapU θ.unop ≫ g.down = WFU.map θ.unop ≫ (wIsoL U.unop.len).inv ≫ g.down
    have key := inv_comp_of (wIsoL V.unop.len) (wIsoL U.unop.len) _ _ (wIsoL_natural θ.unop)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.down) key).trans (Category.assoc _ _ _)))

/-- **The identifications are compatible with `ρ*`.** -/
lemma RSIsoU_rho : rhoStar.{u, u} K ≫ (RWIsoU K).hom = (RSIsoU K).hom ≫ rhoFixU K := by
  refine NatTrans.ext (funext fun U => ?_)
  ext g : 3
  apply ULift.ext
  change (wIsoL U.unop.len).inv ≫ rhoU _ ≫ g.down = rhoL _ ≫ (spIsoL U.unop.len).inv ≫ g.down
  have key := inv_comp_of (wIsoL U.unop.len) (spIsoL U.unop.len) _ _ (wIsoL_rho U.unop.len).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.down) key).trans (Category.assoc _ _ _))

/-- Postcomposition on `R_{S₊}`. -/
def RSmapU {K L : SSet.{u}} (f : K ⟶ L) : RSfixU K ⟶ RSfixU L where
  app U := TypeCat.ofHom fun g => ULift.up (g.down ≫ f)
  naturality U V θ := by
    ext g : 3
    apply ULift.ext
    change (SPlusU.map θ.unop ≫ g.down) ≫ f = SPlusU.map θ.unop ≫ g.down ≫ f
    exact Category.assoc _ _ _

end FixedRHom

section AssembledFixed

variable {O : Type u} [EnrichedCategory SSet.{u} O] (x y : (hcNerve.{u, u} O) _⦋0⦌)

/-- `Map^R_{N_hc C}(x, y) ≅ R_{S₊} C(x, y)` for the lifted fixed pinched cubes. -/
noncomputable def rightMapIsoFixU : RMap x y ≅ RSfixU (KH x y) := rightMapIso ≪≫ RSIsoU (KH x y)

/-- `Map_{N_hc C}(x, y) ≅ R_W C(x, y)` for the lifted fixed prism resolution. -/
noncomputable def fullMapIsoFixU : FMap x y ≅ RWfixU (KH x y) := fullMapIso ≪≫ RWIsoU (KH x y)

/-- **Coherent mapping spaces are the fixed pinched and prism right-Hom objects** (in `SSet.{u}`):
the right pinch is the actual `ρ*`. -/
theorem coherent_mapping_space_resolution_identification_fixed :
    rightPinch x y ≫ (fullMapIsoFixU x y).hom = (rightMapIsoFixU x y).hom ≫ rhoFixU (KH x y) := by
  unfold fullMapIsoFixU rightMapIsoFixU
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, rightPinch_eq_rhoStar, Category.assoc, RSIsoU_rho,
    Category.assoc]

end AssembledFixed

end CoherentMapResU

end StableAdams.SectionedFibrationClassification.Univ
