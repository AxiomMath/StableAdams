module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
import all StableAdams.Topology.Homotopy.RelativeHomotopyGroup.PathFiber
import all TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
import all TauCeti.Topology.Homotopy.Cube.Basic
import all TauCeti.Topology.PiCurry
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration

@[expose] public section

open CategoryTheory TauCeti StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval Topology Topology.Homotopy

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

private abbrev pointPair (P : BasedTopPair) : BasedTopPair :=
  ⟨TopPair.ofSubset (X := P.pair.fst) {P.pair.map P.basepoint}, ⟨_, rfl⟩⟩

private theorem pointPair_boundary {P : BasedTopPair} {N : Type*}
    (p : RelGenLoop N (pointPair P)) {x : I × (I^N)} (hx : x ∈ Cube.prodBoundary N) :
    p.val x = P.pair.map P.basepoint := by
  obtain ⟨s, t⟩ := x
  rcases Cube.mem_prodBoundary_iff.mp hx with (hs | hs) | ht
  · change s = _ at hs
    subst s
    obtain ⟨a, ha⟩ := RelGenLoop.apply_zero_mem_range p t
    exact ha.symm.trans a.property
  · change s = _ at hs
    subst s
    exact RelGenLoop.apply_one p t
  · exact RelGenLoop.apply_of_mem_boundary p s ht

theorem ofHomotopyGroup_point_bijective (P : BasedTopPair) (N : Type*) :
    Function.Bijective (RelHomotopyGroup.ofHomotopyGroup (N := N) (X := pointPair P)) := by
  let e := piOptionEquivProdHomeomorph (fun _ : Option N => I)
  constructor
  · intro a b eqn
    induction a using Quotient.inductionOn with | h f => ?_
    induction b using Quotient.inductionOn with | h g => ?_
    obtain ⟨H⟩ := RelHomotopyGroup.mk_eq_mk.mp eqn
    apply Quotient.sound
    refine ⟨{ toFun := fun z => H (z.1, e z.2)
              continuous_toFun := H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_
              prop' := fun s x hx => ?_ }⟩
    · rw [H.apply_zero]
      change f (e.symm (e x)) = f x
      rw [e.symm_apply_apply]
    · rw [H.apply_one]
      change g (e.symm (e x)) = g x
      rw [e.symm_apply_apply]
    · exact (pointPair_boundary (P := P) ⟨_, H.prop s⟩
          (piOptionEquivProdHomeomorph_mem_prodBoundary_iff.mpr hx)).trans (f.2 x hx).symm
  · intro a
    obtain ⟨p, rfl⟩ := RelHomotopyGroup.mk_surjective a
    let f : Ω^ (Option N) P.pair.fst (P.pair.map P.basepoint) :=
      ⟨p.val.comp e, fun _ hx => pointPair_boundary p (piOptionEquivProdHomeomorph_mem_prodBoundary_iff.mpr hx)⟩
    refine ⟨⟦f⟧, congrArg RelHomotopyGroup.mk (RelGenLoop.ext ?_)⟩
    intro x
    change p.val (e (e.symm x)) = p.val x
    rw [e.apply_symm_apply]

theorem ofHomotopyGroup_bijective_of_contractible_subspace (P : BasedTopPair)
    [ContractibleSpace P.pair.snd] (j : ℕ) :
    Function.Bijective (RelHomotopyGroup.ofHomotopyGroup (N := Fin j) (X := P)) := by
  let Q := pointPair P
  let a := ContinuousMap.const Q.pair.snd P.basepoint
  let b := ContinuousMap.id P.pair.fst
  have sq : P.pair.map.hom.comp a = b.comp Q.pair.map.hom := by
    ext z
    exact z.property.symm
  let : Nonempty Q.pair.snd := ⟨Q.basepoint⟩
  let : Subsingleton Q.pair.snd :=
    ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  have wa : IsCubicalWeakEquivalence a :=
    (isCubicalWeakEquivalence_toUnit_of_contractible P.pair.snd).of_comp
      (isCubicalWeakEquivalence_toUnit_of_contractible Q.pair.snd)
  let v := P.pair.map P.basepoint
  let fm := pathFiberMap a b sq v
  let z := pathFiberBase Q.pair.map.hom (x₀ := Q.basepoint) rfl
  let m := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) fm (x := z) rfl
  have wm : Function.Bijective m :=
    (isCubicalWeakEquivalence_pathFiberMap a b sq wa (isCubicalWeakEquivalence_id _) v).2.2 j z
  let e := relativePathFiberEquiv P (Fin j)
  let f := relativePathFiberEquiv Q (Fin j)
  have eqn : e ∘ RelHomotopyGroup.ofHomotopyGroup =
      m ∘ f ∘ RelHomotopyGroup.ofHomotopyGroup := by
    funext u
    induction u using Quotient.inductionOn with | h γ => ?_
    apply congrArg Quotient.mk''
    apply GenLoop.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun l => l.val x) (RelGenLoop.boundary_ofGenLoop (X := P) γ)
    · rfl
  exact (Function.Bijective.of_comp_iff' e.bijective _).mp
    (eqn ▸ wm.comp (f.bijective.comp (ofHomotopyGroup_point_bijective P (Fin j))))

end StableAdams.PLocalPicardGroup.HomotopyExcision
