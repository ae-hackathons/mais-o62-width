import O62Width

/-!
Replay check for Theorem A, the upper bound of Theorem B and Theorem D (single-frequency units,
`O62Width/Pure`). Run from this directory after `lake build O62Width`:

    lake env lean AxiomsCheck.lean

Check the exact-fit predicate shared with #94, the two width bounds and the
width-12 construction with one constant neuron at modulus seven, then Theorem D's six statements.
-/

#check @O62Width.width_lower
#check @O62Width.width_upper
#check @O62Width.fitsConst_seven
#print MAIS.O62.LowerBound.IsExactFitP
#print axioms O62Width.width_lower
#print axioms O62Width.width_upper
#print axioms O62Width.fitsConst_seven
#check @O62Width.Pure.pure_width
#check @O62Width.Pure.mixed_both_sides
#check @O62Width.Pure.mixed_of_minimal
#check @O62Width.Pure.mixed_indispensable
#check @O62Width.Pure.pure_satisfiable
#check @O62Width.Pure.pure_nontrivial
#print axioms O62Width.Pure.pure_width
#print axioms O62Width.Pure.mixed_both_sides
#print axioms O62Width.Pure.mixed_of_minimal
#print axioms O62Width.Pure.mixed_indispensable
#print axioms O62Width.Pure.pure_satisfiable
#print axioms O62Width.Pure.pure_nontrivial
