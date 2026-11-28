module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.NormalizationNaturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StageClassNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.SequentialMappingCone.OrderedStableSuspension

theorem iterPoint_map {E F : Spectrum.{u}} (f : E ⟶ F)
    (x : |toSSet.obj (E.E 0)|) (n : ℕ) :
    loopPost n (E.rb n) (F.rb n) (realMap f n).f (realMap f n).map_pt (iterPoint E x n) =
      iterPoint F ((realMap f 0).f x) n := by
  induction n with
  | zero => apply GenLoop.ext; intro t; rfl
  | succ n ih =>
    change basedLoopMap (realMap f (n+1)).f (realMap f (n+1)).map_pt
      (E.suspLoop n n (iterPoint E x n)) = _
    rw [← suspLoop_naturality]
    change F.suspLoop n n (loopPost n (E.rb n) (F.rb n) (realMap f n).f
      (realMap f n).map_pt (iterPoint E x n)) = _
    rw [ih]
    rfl

theorem iterLoop_apply (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|}
    (p : Path x x) (n : ℕ) (t : I) :
    iterLoop E p n t = iterPoint E (p t) n := by
  induction n with
  | zero => rfl
  | succ n ih => change E.suspLoop n n (iterLoop E p n t) = _; rw [ih]; rfl

theorem iterLoopClass_map {E F : Spectrum.{u}} (f : E ⟶ F)
    {x : |toSSet.obj (E.E 0)|} (p : Path x x) (n : ℕ) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map
      (loopPost n (E.rb n) (F.rb n) (realMap f n).f (realMap f n).map_pt)
      (iterPoint_map f x n) (iterLoopClass E p n) =
      iterLoopClass F (p.map (realMap f 0).f.continuous) n := by
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro t
  change loopPost n (E.rb n) (F.rb n) (realMap f n).f (realMap f n).map_pt
    (iterLoop E p n (t default)) =
    iterLoop F (p.map (realMap f 0).f.continuous) n (t default)
  rw [iterLoop_apply, iterLoop_apply, iterPoint_map]
  rfl

theorem normalizedClass_post_at {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (n : ℕ) [NeZero n] (i : Fin n) (g : C(X,Y)) (hg : g x = y)
    (a : Ω^ (Fin n) X x) (a' : Ω^ (Fin n) Y y)
    (ha : loopPost n x y g hg a = a')
    (b : HomotopyGroup (Fin 1) (Ω^ (Fin n) X x) a) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (loopPost n x y g hg) (loopPost_const x n y g hg)
      (normalizedClass n i a b) =
      normalizedClass n i a' (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (loopPost n x y g hg) ha b) := by
  subst a'
  exact normalizedClass_post n i g hg a b

theorem translatedStage_map {E F : Spectrum.{u}} (f : E ⟶ F)
    {x : |toSSet.obj (E.E 0)|} (p : Path x x) (r : ℕ) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (realMap f (r+1)).f (realMap f (r+1)).map_pt
      (translatedStage E p r) =
      translatedStage F (p.map (realMap f 0).f.continuous) r := by
  unfold translatedStage
  have h := frontShift_post (realMap f (r+1)).f (realMap f (r+1)).map_pt (r+1)
    (normalizedClass (r+1) 0 (iterPoint E x (r+1)) (iterLoopClass E p (r+1)))
  refine h.symm.trans ?_
  rw [normalizedClass_post_at (r+1) 0 (realMap f (r+1)).f (realMap f (r+1)).map_pt
    (iterPoint E x (r+1)) _ (iterPoint_map f x (r+1))]
  exact congrArg (fun v => frontShift (F.rb (r+1)) (r+1)
    (normalizedClass (r+1) 0 (iterPoint F ((realMap f 0).f x) (r+1)) v))
    (iterLoopClass_map f p (r+1))

theorem stableStage_map {E F : Spectrum.{u}} (f : E ⟶ F)
    {x : |toSSet.obj (E.E 0)|} (p : Path x x) (k : ℕ) :
    stableHomotopyGroupMap f 1 (stableStage E p k) =
      stableStage F (p.map (realMap f 0).f.continuous) k := by
  unfold stableStage
  have h := ConcreteCategory.congr_hom
    (StableAdams.TwoEdgeCircle.stageClass_natural f 1 (k+2) (k+1) (by omega))
      (Additive.ofMul (translatedStage E p (k+1)))
  change stableHomotopyGroupMap f 1 (stageClass E 1 (k+2) (k+1) (by omega) _) =
    stageClass F 1 (k+2) (k+1) (by omega) (Additive.ofMul
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (realMap f (k+2)).f (realMap f (k+2)).map_pt
        (translatedStage E p (k+1)))) at h
  rw [translatedStage_map] at h
  exact h

theorem stableTrace_map {E F : Spectrum.{u}} (f : E ⟶ F)
    {x : |toSSet.obj (E.E 0)|} (p : Path x x) :
    stableHomotopyGroupMap f 1 (stableTrace E p) =
      stableTrace F (p.map (realMap f 0).f.continuous) :=
  stableStage_map f p 0

end StableAdams.MappingTorusLoopClass
