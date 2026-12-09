module

public import StableAdams.Topology.Homotopy.Freudenthal.MeridianCollapse
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.WellPointed

@[expose] public section
open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SuspensionSmash StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen
open scoped unitInterval
namespace StableAdams.PLocalPicardGroup.HomotopyExcision
universe w
variable (n : ℕ) [NeZero n]

private abbrev raw := coordUnion ({sphereBase n} : Set (CubeSphere n)) StableAdams.ArithmeticFractureSquare.CWHEP.intervalBoundary

private theorem raw_iff (x : CubeSphere n × I) : x ∈ raw n ↔ Susp.mk _ x ∈ poleMeridian n := by
  obtain ⟨a,t⟩ := x
  constructor
  · rintro (⟨ha,_⟩ | ⟨_,ht⟩)
    · exact ⟨t, congrArg (fun v => Susp.mk _ (v,t)) ha.symm⟩
    · rcases ht with h | h
      · change t = 0 at h
        subst t; exact ⟨0,Susp.mk_zero_eq _ _⟩
      · change t = 1 at h
        subst t; exact ⟨1,Susp.mk_one_eq _ _⟩
  · rintro ⟨s,hs⟩
    rcases Susp.mk_eq_mk_iff.mp hs with h | ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl ⟨(congrArg Prod.fst h).symm, trivial⟩
    · exact Or.inr ⟨trivial, Or.inl h⟩
    · exact Or.inr ⟨trivial, Or.inr h⟩

theorem poleMeridian_isClosedHEP : IsClosedHEP.{w} (poleMeridian n) := by
  let q : C(CubeSphere n × I, Susp (CubeSphere n)) := ⟨Susp.mk _, Susp.continuous_mk _⟩
  have hep : IsClosedHEP.{w} (raw n) :=
    ndr_prod_union (isClosedHEP_sphereBase n) StableAdams.ArithmeticFractureSquare.CWHEP.isClosedHEP_intervalBoundary
  constructor
  · apply (Susp.isQuotientMap_mk _).isClosed_preimage.mp
    rw [show Susp.mk (CubeSphere n) ⁻¹' poleMeridian n = raw n from Set.ext fun x => (raw_iff n x).symm]
    exact hep.1
  · intro Z _ g H h₀
    let r : C(raw n, poleMeridian n) := ⟨fun a => ⟨q a.val,(raw_iff n _).mp a.property⟩,
      (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let H' : C(raw n × I,Z) := H.comp (r.prodMap (ContinuousMap.id _))
    obtain ⟨G,hG₀,hGA⟩ := hep.2 Z (g.comp q) H' (fun a => h₀ (r a))
    have agree (a b : CubeSphere n × I) (h : suspRel _ a b) (t : I) : G (a,t) = G (b,t) := by
      by_cases ha : a = b
      · rw [ha]
      have hb := Susp.mk_eq_mk_iff.mpr h
      have ha' : a ∈ raw n := by
        rcases h with h | h | h
        · contradiction
        · exact Or.inr ⟨trivial, Or.inl h.1⟩
        · exact Or.inr ⟨trivial, Or.inr h.1⟩
      let a' : raw n := ⟨a,ha'⟩
      let b' : raw n := ⟨b,(raw_iff n _).mpr (hb ▸ (raw_iff n _).mp ha')⟩
      exact (hGA a' t).trans ((congrArg (fun v => H (v,t)) (Subtype.ext hb)).trans (hGA b' t).symm)
    let F : C(Susp (CubeSphere n) × I,Z) :=
      ⟨fun z => Quotient.lift (fun a => G (a,z.2)) (fun a b h => agree a b h z.2) z.1,
        (Susp.isQuotientMap_mk _).continuous_lift_prod_left G.continuous⟩
    refine ⟨F, ?_, ?_⟩
    · intro z
      obtain ⟨a,rfl⟩ := Susp.mk_surjective _ z
      exact hG₀ a
    · rintro ⟨z,hz⟩ t
      obtain ⟨a,rfl⟩ := Susp.mk_surjective _ z
      exact hGA ⟨a,(raw_iff n _).mpr hz⟩ t

private noncomputable def meridianContraction :
    (ContinuousMap.id (poleMeridian n)).Homotopy
      (ContinuousMap.const _ (poleMeridianHomeomorph n 0)) where
  toFun z := poleMeridianHomeomorph n (unitInterval.symm z.1 * (poleMeridianHomeomorph n).symm z.2)
  continuous_toFun := (poleMeridianHomeomorph n).continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).mul
      ((poleMeridianHomeomorph n).symm.continuous.comp continuous_snd))
  map_zero_left z := by simp
  map_one_left z := by simp

noncomputable def poleToCubeSphere_homotopyEquiv :
    ContinuousMap.HomotopyEquiv (Susp (CubeSphere n)) (CubeSphere (n+1)) :=
  (collapseHomotopyEquiv (poleMeridian_isClosedHEP n) (meridianContraction n)).trans
    (poleToCubeSphere_collapseHomeomorph n).toHomotopyEquiv

theorem poleToCubeSphere_homotopyEquiv_toFun :
    (poleToCubeSphere_homotopyEquiv n).toFun = poleToCubeSphere n := rfl

end StableAdams.PLocalPicardGroup.HomotopyExcision
