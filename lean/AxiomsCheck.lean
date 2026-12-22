import O62Width

/-!
Replay check for Theorem A and the upper bound of Theorem B. Run from this directory after
`lake build O62Width`:

    lake env lean AxiomsCheck.lean

Check the exact-fit predicate shared with #94, the two width bounds and the
width-12 construction with one constant neuron at modulus seven.
-/

#check @O62Width.width_lower
#check @O62Width.width_upper
#check @O62Width.fitsConst_seven
#print MAIS.O62.LowerBound.IsExactFitP
#print axioms O62Width.width_lower
#print axioms O62Width.width_upper
#print axioms O62Width.fitsConst_seven
