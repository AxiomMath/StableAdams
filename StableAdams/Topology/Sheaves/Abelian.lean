module

public import Mathlib.Topology.Sheaves.Abelian

/-!
# One `Abelian` instance for sheaves on a space

Mathlib gives `Sheaf (Opens.grothendieckTopology X) C` two `Abelian` instances: `sheafIsAbelian`, for sheaves on any
site, and `TopCat.Sheaf.instAbelian`. Instance search finds the second only when `X` is a variable of type `TopCat`,
so a lemma about an arbitrary space and its application to a concrete one used different terms, and the kernel had to
unfold both each time they met. Lowering the priority of the `TopCat` instances makes every file use the general ones.
-/

attribute [instance 900] TopCat.instAbelianPresheaf TopCat.Sheaf.instAbelian
  TopCat.Sheaf.instIsGrothendieckAbelian
