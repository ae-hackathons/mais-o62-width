import O62Width

/-!
Replay check for Theorem A and the upper bound of Theorem B. Run from this directory after
`lake build O62Width`:

    lake env lean AxiomsCheck.lean

Expected: the two statements below, Seinari's definition of an exact fit, and
`depends on axioms: [propext, Classical.choice, Quot.sound]` for both `O62Width.width_lower`
(Theorem A) and `O62Width.width_upper` (upper bound of Theorem B).
-/

#check @O62Width.width_lower
#check @O62Width.width_upper
#print MAIS.O62.LowerBound.IsExactFitP
#print axioms O62Width.width_lower
#print axioms O62Width.width_upper
