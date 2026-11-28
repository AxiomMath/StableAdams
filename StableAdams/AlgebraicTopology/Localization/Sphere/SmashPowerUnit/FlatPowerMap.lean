module

public import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Set

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWFlatSmashMaps

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.CWFlatSmash

variable {ι : Type} {F G H : ι → PSpace.{u}}

def map (f : ∀ i, C((F i).X, (G i).X))
    (hf : ∀ i, f i (F i).pt = (G i).pt) : Flat F → Flat G :=
  Quot.lift (fun v => Flat.mk (fun i => f i (v i))) (by
    rintro v w ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    change (∀ i, (F i).X) at v w
    exact Quot.sound ⟨⟨i, (congrArg (f i) hi).trans (hf i)⟩,
      ⟨j, (congrArg (f j) hj).trans (hf j)⟩⟩)

theorem map_mk (f : ∀ i, C((F i).X, (G i).X))
    (hf : ∀ i, f i (F i).pt = (G i).pt) (v : ∀ i, (F i).X) :
    map f hf (Flat.mk v) = Flat.mk (fun i => f i (v i)) := rfl

theorem continuous_map (f : ∀ i, C((F i).X, (G i).X))
    (hf : ∀ i, f i (F i).pt = (G i).pt) : Continuous (map f hf) :=
  continuous_quot_lift _ (Flat.continuous_mk.comp
    (continuous_kmap (continuous_pi fun i => (f i).continuous.comp (continuous_apply i))))

def mapC (f : ∀ i, C((F i).X, (G i).X))
    (hf : ∀ i, f i (F i).pt = (G i).pt) : C(Flat F, Flat G) :=
  ⟨map f hf, continuous_map f hf⟩

theorem map_base (f : ∀ i, C((F i).X, (G i).X))
    (hf : ∀ i, f i (F i).pt = (G i).pt) : map f hf (Flat.base F) = Flat.base G := by
  change Flat.mk (fun i => f i (F i).pt) = Flat.mk (fun i => (G i).pt)
  exact congrArg Flat.mk (funext hf)

def power {A B : PSpace.{u}} (f : C(A.X, B.X)) (hf : f A.pt = B.pt) (n : ℕ) :
    C(Q A n, Q B n) := mapC (fun _ => f) (fun _ => hf)

theorem power_mk {A B : PSpace.{u}} (f : C(A.X, B.X)) (hf : f A.pt = B.pt)
    (n : ℕ) (v : Fin n → A.X) :
    power f hf n (Flat.mk v) = Flat.mk (fun i => f (v i)) := rfl

theorem power_base {A B : PSpace.{u}} (f : C(A.X, B.X)) (hf : f A.pt = B.pt) (n : ℕ) :
    power f hf n (base A n) = base B n := map_base _ (fun _ => hf)

theorem power_concat {A B : PSpace.{u}} (f : C(A.X, B.X)) (hf : f A.pt = B.pt)
    (i j : ℕ) (x : Q A i) (y : Q A j) :
    power f hf (i + j) (concat A i j x y) =
      concat B i j (power f hf i x) (power f hf j y) := by
  induction x using Quot.ind with | mk v => ?_
  induction y using Quot.ind with | mk w => ?_
  change (Fin i → A.X) at v
  change (Fin j → A.X) at w
  change Flat.mk (fun k => f (Fin.append v w k)) =
    Flat.mk (Fin.append (fun k => f (v k)) (fun k => f (w k)))
  congr 1
  funext k
  induction k using Fin.addCases <;> simp

def sourcePSpace (A : SphereDegree.PtSp.{u}) : PSpace.{u} := ⟨A.carrier, A.base⟩

def transportedUnit (S : Submonoid ℤ) (A : SphereDegree.PtSp.{u}) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X (SphereDegree.LS S A) B.pt
      (SphereDegree.lsBase S A)) : C(A.carrier, B.X) := e.invFun.comp (SphereDegree.eta S A)

theorem transportedUnit_base (S : Submonoid ℤ) (A : SphereDegree.PtSp.{u}) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X (SphereDegree.LS S A) B.pt
      (SphereDegree.lsBase S A)) : transportedUnit S A e A.base = B.pt := by
  change e.invFun (SphereDegree.eta S A A.base) = B.pt
  rw [SphereDegree.eta_base, e.inv_map_base]

def transportedUnitPower (S : Submonoid ℤ) (A : SphereDegree.PtSp.{u}) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X (SphereDegree.LS S A) B.pt
      (SphereDegree.lsBase S A)) (n : ℕ) : C(Q (sourcePSpace A) n, Q B n) :=
  power (transportedUnit S A e) (transportedUnit_base S A e) n

theorem transportedUnitPower_mk (S : Submonoid ℤ) (A : SphereDegree.PtSp.{u}) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X (SphereDegree.LS S A) B.pt
      (SphereDegree.lsBase S A)) (n : ℕ) (v : Fin n → A.carrier) :
    transportedUnitPower S A e n (Flat.mk v) =
      Flat.mk (fun i => e.invFun (SphereDegree.eta S A (v i))) := rfl

end StableAdams.ArithmeticFractureSquare.CWFlatSmashMaps
