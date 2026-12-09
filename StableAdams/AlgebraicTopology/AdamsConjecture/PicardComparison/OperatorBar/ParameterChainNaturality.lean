module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.ParameterChain
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

def mayOperatorBarAdvance {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) {i j : Fin (q + 1)} (h : i ≤ j) :
    mayOperatorBarTagAt X s i ⟶ mayOperatorBarTagAt X s j :=
  (s.map (homOfLE h)).1

theorem mayOperatorBarAdvance_comp {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i j k : Fin (q + 1)} (h : i ≤ j) (h' : j ≤ k) :
    mayOperatorBarAdvance X s (h.trans h') =
      mayOperatorBarAdvance X s h ≫ mayOperatorBarAdvance X s h' := by
  have hh : homOfLE (h.trans h') = homOfLE h ≫ homOfLE h' := Subsingleton.elim _ _
  exact congrArg (fun a : s.obj i ⟶ s.obj k ↦ a.1) ((congrArg s.map hh).trans (s.map_comp _ _))

theorem mayOperatorBarParamChain_advance {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i j : Fin (q + 1)} (h : i ≤ j) (t : simplexParameter q) :
    mayOperatorBarParamChain X s j t =
      (mayEMapAt (selfEqDiscreteFixedSmash X).toKPermCat
        (PicardOverBase.base.map (mayOperatorBarAdvance X s h))).levelMap q
          (mayOperatorBarParamChain X s i t) := by
  let d := mayOperatorBarAdvance X s h
  let Φ := mayEMapAt (selfEqDiscreteFixedSmash X).toKPermCat (PicardOverBase.base.map d)
  have h' : Φ.singNerveMap.app (op ⦋q⦌) (s.obj i).2 = (s.obj j).2 := (s.map (homOfLE h)).2
  exact congrArg (fun z ↦
    TopCat.toSSetObjEquivSet ((mayOperatorBarCategory X s j).internalNerve.obj (op ⦋q⦌)) (op ⦋q⦌) z t) h'.symm

theorem mayOperatorBarParamChain_restrict {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (r + 1)) (t : simplexParameter r) :
    mayOperatorBarParamChain X ((mayOperatorBar X).map θ.op s) i t =
      (mayOperatorBarCategory X s (θ.toOrderHom i)).levelMap θ
        (mayOperatorBarParamChain X s (θ.toOrderHom i) (stdSimplex.map θ.toOrderHom t)) :=
  TopCat.toSSetObjEquivSet_naturality_apply
    (X := (mayOperatorBarCategory X s (θ.toOrderHom i)).internalNerve.obj (op ⦋r⦌)) θ
    ((TopCat.toSSet.map ((mayOperatorBarCategory X s (θ.toOrderHom i)).internalNerve.map θ.op)).app
      (op ⦋q⦌) (s.obj (θ.toOrderHom i)).2) t

end StableAdams.EvenPicardSpectrum.MayRectification
