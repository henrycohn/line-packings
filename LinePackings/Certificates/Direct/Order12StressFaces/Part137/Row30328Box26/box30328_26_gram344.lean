module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram343_left.bind (run row30328Orientation.signs 5 0x72a0a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram344_run0 : Option (Grid 12) := box30328_26_gram344_run0Rows.map Grid.ofRows
private theorem box30328_26_gram344_run0_eq : (box30328_26_gram343_left.bind (run row30328Orientation.signs 5 0x72a0a1b5a0b5b2a5ba75)) = box30328_26_gram344_run0 := by decide +kernel

private theorem box30328_26_gram344_run : box30328_26_gram343_left.bind (run row30328Orientation.signs 5 0x72a0a1b5a0b5b2a5ba75) = box30328_26_gram344_run0 :=
  box30328_26_gram344_run0_eq

private def box30328_26_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram344_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram344_left : Option (Grid 12) := box30328_26_gram344_leftRows.map Grid.ofRows
private theorem box30328_26_gram344_left_eq : splitChild? row30328Orientation.signs box30328_26_gram344_run0 0 0 0 7 (106910469005980) false = box30328_26_gram344_left := by decide +kernel

private def box30328_26_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram344_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram344_right : Option (Grid 12) := box30328_26_gram344_rightRows.map Grid.ofRows
private theorem box30328_26_gram344_right_eq : splitChild? row30328Orientation.signs box30328_26_gram344_run0 0 0 0 7 (106910469005980) true = box30328_26_gram344_right := by decide +kernel

private theorem box30328_26_gram345_run : box30328_26_gram344_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram344_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram344_left

private def box30328_26_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram344_left 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram345_left : Option (Grid 12) := box30328_26_gram345_leftRows.map Grid.ofRows
private theorem box30328_26_gram345_left_eq : splitChild? row30328Orientation.signs box30328_26_gram344_left 0 0 0 5 (152183712950925) false = box30328_26_gram345_left := by decide +kernel

private def box30328_26_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram344_left 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram345_right : Option (Grid 12) := box30328_26_gram345_rightRows.map Grid.ofRows
private theorem box30328_26_gram345_right_eq : splitChild? row30328Orientation.signs box30328_26_gram344_left 0 0 0 5 (152183712950925) true = box30328_26_gram345_right := by decide +kernel

private def box30328_26_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram345_left.bind (run row30328Orientation.signs 32 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673827380738753a253a3726372b370b3105310321031703172a072b071a05171b072a0327072b5a0b571a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram346_run0 : Option (Grid 12) := box30328_26_gram346_run0Rows.map Grid.ofRows
private theorem box30328_26_gram346_run0_eq : (box30328_26_gram345_left.bind (run row30328Orientation.signs 32 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673827380738753a253a3726372b370b3105310321031703172a072b071a05171b072a0327072b5a0b571a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_26_gram346_run0 := by decide +kernel

private def box30328_26_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram346_run0.bind (run row30328Orientation.signs 32 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673827380738753a253a3726372b370b3105310321031703172a072b071a05171b072a0327072b5a0b571a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5))).map Grid.toRows)
private def box30328_26_gram346_run32 : Option (Grid 12) := box30328_26_gram346_run32Rows.map Grid.ofRows
private theorem box30328_26_gram346_run32_eq : (box30328_26_gram346_run0.bind (run row30328Orientation.signs 32 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673827380738753a253a3726372b370b3105310321031703172a072b071a05171b072a0327072b5a0b571a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5)) = box30328_26_gram346_run32 := by decide +kernel

private def box30328_26_gram346_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram346_run32.bind (run row30328Orientation.signs 32 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673))).map Grid.toRows)
private def box30328_26_gram346_run64 : Option (Grid 12) := box30328_26_gram346_run64Rows.map Grid.ofRows
private theorem box30328_26_gram346_run64_eq : (box30328_26_gram346_run32.bind (run row30328Orientation.signs 32 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673)) = box30328_26_gram346_run64 := by decide +kernel

private def box30328_26_gram346_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram346_run64.bind (run row30328Orientation.signs 17 0x70867685876565837083807353828762805260528732853286b065b072a063708250))).map Grid.toRows)
private def box30328_26_gram346_run96 : Option (Grid 12) := box30328_26_gram346_run96Rows.map Grid.ofRows
private theorem box30328_26_gram346_run96_eq : (box30328_26_gram346_run64.bind (run row30328Orientation.signs 17 0x70867685876565837083807353828762805260528732853286b065b072a063708250)) = box30328_26_gram346_run96 := by decide +kernel

private theorem box30328_26_gram346_run : box30328_26_gram345_left.bind (run row30328Orientation.signs 113 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673827380738753a253a3726372b370b3105310321031703172a072b071a05171b072a0327072b5a0b571a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_26_gram346_run96 :=
  run_from_eq row30328Orientation.signs 32 81 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673827380738753a253a3726372b370b3105310321031703172a072b071a05171b072a0327072b5a0b571a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_26_gram346_run0_eq (run_from_eq row30328Orientation.signs 32 49 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673827380738753a253a3726372b370b3105310321031703172a072b071a05171b072a0327072b5a0b571a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5 box30328_26_gram346_run32_eq (run_from_eq row30328Orientation.signs 32 17 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673 box30328_26_gram346_run64_eq (box30328_26_gram346_run96_eq)))

def box30328_26_gram346 : Tree 12 := .close 113 0x70867685876565837083807353828762805260528732853286b065b072a063708250652060b882b680b6b27586738073a07260728762b07171b086a072a063b882b6b1a5a1758673a853a2538253a672a3726372a072607271b072a063b8a8b78673827380738753a253a3726372b370b3105310321031703172a072b071a05171b072a0327072b5a0b571a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_26_gram346_checked : box30328_26_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram345_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram346_run (by decide +kernel)

private def box30328_26_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram345_right.bind (run row30328Orientation.signs 32 0x63b86587b3878765865353826532873063b882b686728052b3a0873082b68673805263b882b686738253a372823063b8867380738753b3a0531032103170a372317271b072a06370327071a5b0a56072b052b271a051a1b071b072a072b5a0b5b052a051a1b0b2a0a0b571a5b0a56372b052a051a1b0b2a03270a0b5b052a051a1b0b2a072a0a0b5b0a5b05271502150))).map Grid.toRows)
private def box30328_26_gram347_run0 : Option (Grid 12) := box30328_26_gram347_run0Rows.map Grid.ofRows
private theorem box30328_26_gram347_run0_eq : (box30328_26_gram345_right.bind (run row30328Orientation.signs 32 0x63b86587b3878765865353826532873063b882b686728052b3a0873082b68673805263b882b686738253a372823063b8867380738753b3a0531032103170a372317271b072a06370327071a5b0a56072b052b271a051a1b071b072a072b5a0b5b052a051a1b0b2a0a0b571a5b0a56372b052a051a1b0b2a03270a0b5b052a051a1b0b2a072a0a0b5b0a5b05271502150)) = box30328_26_gram347_run0 := by decide +kernel

private def box30328_26_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram347_run0.bind (run row30328Orientation.signs 32 0x63b86587b3878765865353826532873063b882b686728052b3a0873082b68673805263b882b686738253a372823063b8867380738753b3a0531032103170a372317271b072a06370327071a5b0a56072))).map Grid.toRows)
private def box30328_26_gram347_run32 : Option (Grid 12) := box30328_26_gram347_run32Rows.map Grid.ofRows
private theorem box30328_26_gram347_run32_eq : (box30328_26_gram347_run0.bind (run row30328Orientation.signs 32 0x63b86587b3878765865353826532873063b882b686728052b3a0873082b68673805263b882b686738253a372823063b8867380738753b3a0531032103170a372317271b072a06370327071a5b0a56072)) = box30328_26_gram347_run32 := by decide +kernel

private def box30328_26_gram347_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram347_run32.bind (run row30328Orientation.signs 8 0x63b86587b38787658653538265328730))).map Grid.toRows)
private def box30328_26_gram347_run64 : Option (Grid 12) := box30328_26_gram347_run64Rows.map Grid.ofRows
private theorem box30328_26_gram347_run64_eq : (box30328_26_gram347_run32.bind (run row30328Orientation.signs 8 0x63b86587b38787658653538265328730)) = box30328_26_gram347_run64 := by decide +kernel

private theorem box30328_26_gram347_run : box30328_26_gram345_right.bind (run row30328Orientation.signs 72 0x63b86587b3878765865353826532873063b882b686728052b3a0873082b68673805263b882b686738253a372823063b8867380738753b3a0531032103170a372317271b072a06370327071a5b0a56072b052b271a051a1b071b072a072b5a0b5b052a051a1b0b2a0a0b571a5b0a56372b052a051a1b0b2a03270a0b5b052a051a1b0b2a072a0a0b5b0a5b05271502150) = box30328_26_gram347_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x63b86587b3878765865353826532873063b882b686728052b3a0873082b68673805263b882b686738253a372823063b8867380738753b3a0531032103170a372317271b072a06370327071a5b0a56072b052b271a051a1b071b072a072b5a0b5b052a051a1b0b2a0a0b571a5b0a56372b052a051a1b0b2a03270a0b5b052a051a1b0b2a072a0a0b5b0a5b05271502150 box30328_26_gram347_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x63b86587b3878765865353826532873063b882b686728052b3a0873082b68673805263b882b686738253a372823063b8867380738753b3a0531032103170a372317271b072a06370327071a5b0a56072 box30328_26_gram347_run32_eq (box30328_26_gram347_run64_eq))

private def box30328_26_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram347_run64 0 0 5 7 (-157834064921689) false).map Grid.toRows)
private def box30328_26_gram347_left : Option (Grid 12) := box30328_26_gram347_leftRows.map Grid.ofRows
private theorem box30328_26_gram347_left_eq : splitChild? row30328Orientation.signs box30328_26_gram347_run64 0 0 5 7 (-157834064921689) false = box30328_26_gram347_left := by decide +kernel

private def box30328_26_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram347_run64 0 0 5 7 (-157834064921689) true).map Grid.toRows)
private def box30328_26_gram347_right : Option (Grid 12) := box30328_26_gram347_rightRows.map Grid.ofRows
private theorem box30328_26_gram347_right_eq : splitChild? row30328Orientation.signs box30328_26_gram347_run64 0 0 5 7 (-157834064921689) true = box30328_26_gram347_right := by decide +kernel

private def box30328_26_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram347_left.bind (run row30328Orientation.signs 2 0x70636052))).map Grid.toRows)
private def box30328_26_gram348_run0 : Option (Grid 12) := box30328_26_gram348_run0Rows.map Grid.ofRows
private theorem box30328_26_gram348_run0_eq : (box30328_26_gram347_left.bind (run row30328Orientation.signs 2 0x70636052)) = box30328_26_gram348_run0 := by decide +kernel

private theorem box30328_26_gram348_run : box30328_26_gram347_left.bind (run row30328Orientation.signs 2 0x70636052) = box30328_26_gram348_run0 :=
  box30328_26_gram348_run0_eq

def box30328_26_gram348 : Tree 12 := .close 2 0x70636052
private theorem box30328_26_gram348_checked : box30328_26_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram347_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram348_run (by decide +kernel)

private def box30328_26_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram347_right.bind (run row30328Orientation.signs 2 0x70636052))).map Grid.toRows)
private def box30328_26_gram349_run0 : Option (Grid 12) := box30328_26_gram349_run0Rows.map Grid.ofRows
private theorem box30328_26_gram349_run0_eq : (box30328_26_gram347_right.bind (run row30328Orientation.signs 2 0x70636052)) = box30328_26_gram349_run0 := by decide +kernel

private theorem box30328_26_gram349_run : box30328_26_gram347_right.bind (run row30328Orientation.signs 2 0x70636052) = box30328_26_gram349_run0 :=
  box30328_26_gram349_run0_eq

def box30328_26_gram349 : Tree 12 := .close 2 0x70636052
private theorem box30328_26_gram349_checked : box30328_26_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram347_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram349_run (by decide +kernel)

def box30328_26_gram347 : Tree 12 := .split 72 0x63b86587b3878765865353826532873063b882b686728052b3a0873082b68673805263b882b686738253a372823063b8867380738753b3a0531032103170a372317271b072a06370327071a5b0a56072b052b271a051a1b071b072a072b5a0b5b052a051a1b0b2a0a0b571a5b0a56372b052a051a1b0b2a03270a0b5b052a051a1b0b2a072a0a0b5b0a5b05271502150 5 7 (-157834064921689) box30328_26_gram348 box30328_26_gram349
private theorem box30328_26_gram347_checked : box30328_26_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram345_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram347_run box30328_26_gram347_left_eq box30328_26_gram347_right_eq box30328_26_gram348_checked box30328_26_gram349_checked

def box30328_26_gram345 : Tree 12 := .split 0 0x0 0 5 (152183712950925) box30328_26_gram346 box30328_26_gram347
private theorem box30328_26_gram345_checked : box30328_26_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram344_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram345_run box30328_26_gram345_left_eq box30328_26_gram345_right_eq box30328_26_gram346_checked box30328_26_gram347_checked

private def box30328_26_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram344_right.bind (run row30328Orientation.signs 7 0xa0b5b052b0a5a073637232707230))).map Grid.toRows)
private def box30328_26_gram350_run0 : Option (Grid 12) := box30328_26_gram350_run0Rows.map Grid.ofRows
private theorem box30328_26_gram350_run0_eq : (box30328_26_gram344_right.bind (run row30328Orientation.signs 7 0xa0b5b052b0a5a073637232707230)) = box30328_26_gram350_run0 := by decide +kernel

private theorem box30328_26_gram350_run : box30328_26_gram344_right.bind (run row30328Orientation.signs 7 0xa0b5b052b0a5a073637232707230) = box30328_26_gram350_run0 :=
  box30328_26_gram350_run0_eq

private def box30328_26_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram350_run0 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram350_left : Option (Grid 12) := box30328_26_gram350_leftRows.map Grid.ofRows
private theorem box30328_26_gram350_left_eq : splitChild? row30328Orientation.signs box30328_26_gram350_run0 0 0 0 5 (152183712950925) false = box30328_26_gram350_left := by decide +kernel

private def box30328_26_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram350_run0 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram350_right : Option (Grid 12) := box30328_26_gram350_rightRows.map Grid.ofRows
private theorem box30328_26_gram350_right_eq : splitChild? row30328Orientation.signs box30328_26_gram350_run0 0 0 0 5 (152183712950925) true = box30328_26_gram350_right := by decide +kernel

private def box30328_26_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram350_left.bind (run row30328Orientation.signs 32 0xa37232a0a0b5a372a172b052b271a05171b072a032a0a0b571a5b0a5a372a172b052a051a1b071b0b2a072a032a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a03120a0b5b0a5b052a051a1b0b2a07120a0b5b052b2a02150))).map Grid.toRows)
private def box30328_26_gram351_run0 : Option (Grid 12) := box30328_26_gram351_run0Rows.map Grid.ofRows
private theorem box30328_26_gram351_run0_eq : (box30328_26_gram350_left.bind (run row30328Orientation.signs 32 0xa37232a0a0b5a372a172b052b271a05171b072a032a0a0b571a5b0a5a372a172b052a051a1b071b0b2a072a032a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a03120a0b5b0a5b052a051a1b0b2a07120a0b5b052b2a02150)) = box30328_26_gram351_run0 := by decide +kernel

private def box30328_26_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram351_run0.bind (run row30328Orientation.signs 25 0xa37232a0a0b5a372a172b052b271a05171b072a032a0a0b571a5b0a5a372a172b052a051a1b071b0b2a072a032a0a0b571a5))).map Grid.toRows)
private def box30328_26_gram351_run32 : Option (Grid 12) := box30328_26_gram351_run32Rows.map Grid.ofRows
private theorem box30328_26_gram351_run32_eq : (box30328_26_gram351_run0.bind (run row30328Orientation.signs 25 0xa37232a0a0b5a372a172b052b271a05171b072a032a0a0b571a5b0a5a372a172b052a051a1b071b0b2a072a032a0a0b571a5)) = box30328_26_gram351_run32 := by decide +kernel

private theorem box30328_26_gram351_run : box30328_26_gram350_left.bind (run row30328Orientation.signs 57 0xa37232a0a0b5a372a172b052b271a05171b072a032a0a0b571a5b0a5a372a172b052a051a1b071b0b2a072a032a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a03120a0b5b0a5b052a051a1b0b2a07120a0b5b052b2a02150) = box30328_26_gram351_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0xa37232a0a0b5a372a172b052b271a05171b072a032a0a0b571a5b0a5a372a172b052a051a1b071b0b2a072a032a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a03120a0b5b0a5b052a051a1b0b2a07120a0b5b052b2a02150 box30328_26_gram351_run0_eq (box30328_26_gram351_run32_eq)

private def box30328_26_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram351_run32 0 0 5 7 (-157834064921689) false).map Grid.toRows)
private def box30328_26_gram351_left : Option (Grid 12) := box30328_26_gram351_leftRows.map Grid.ofRows
private theorem box30328_26_gram351_left_eq : splitChild? row30328Orientation.signs box30328_26_gram351_run32 0 0 5 7 (-157834064921689) false = box30328_26_gram351_left := by decide +kernel

private def box30328_26_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram351_run32 0 0 5 7 (-157834064921689) true).map Grid.toRows)
private def box30328_26_gram351_right : Option (Grid 12) := box30328_26_gram351_rightRows.map Grid.ofRows
private theorem box30328_26_gram351_right_eq : splitChild? row30328Orientation.signs box30328_26_gram351_run32 0 0 5 7 (-157834064921689) true = box30328_26_gram351_right := by decide +kernel

private def box30328_26_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram351_left.bind (run row30328Orientation.signs 32 0x827676857285867565837263825353826372873276328532653263b882b686536372653272a063b8a2b5825386a0b2a08230531032108073a853875360523170a8b7a3b753b78753a67265723172b37053b772b5a0b571a5b0a5ba75b3a0))).map Grid.toRows)
private def box30328_26_gram352_run0 : Option (Grid 12) := box30328_26_gram352_run0Rows.map Grid.ofRows
private theorem box30328_26_gram352_run0_eq : (box30328_26_gram351_left.bind (run row30328Orientation.signs 32 0x827676857285867565837263825353826372873276328532653263b882b686536372653272a063b8a2b5825386a0b2a08230531032108073a853875360523170a8b7a3b753b78753a67265723172b37053b772b5a0b571a5b0a5ba75b3a0)) = box30328_26_gram352_run0 := by decide +kernel

private def box30328_26_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram352_run0.bind (run row30328Orientation.signs 15 0x827676857285867565837263825353826372873276328532653263b882b6))).map Grid.toRows)
private def box30328_26_gram352_run32 : Option (Grid 12) := box30328_26_gram352_run32Rows.map Grid.ofRows
private theorem box30328_26_gram352_run32_eq : (box30328_26_gram352_run0.bind (run row30328Orientation.signs 15 0x827676857285867565837263825353826372873276328532653263b882b6)) = box30328_26_gram352_run32 := by decide +kernel

private theorem box30328_26_gram352_run : box30328_26_gram351_left.bind (run row30328Orientation.signs 47 0x827676857285867565837263825353826372873276328532653263b882b686536372653272a063b8a2b5825386a0b2a08230531032108073a853875360523170a8b7a3b753b78753a67265723172b37053b772b5a0b571a5b0a5ba75b3a0) = box30328_26_gram352_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x827676857285867565837263825353826372873276328532653263b882b686536372653272a063b8a2b5825386a0b2a08230531032108073a853875360523170a8b7a3b753b78753a67265723172b37053b772b5a0b571a5b0a5ba75b3a0 box30328_26_gram352_run0_eq (box30328_26_gram352_run32_eq)

def box30328_26_gram352 : Tree 12 := .close 47 0x827676857285867565837263825353826372873276328532653263b882b686536372653272a063b8a2b5825386a0b2a08230531032108073a853875360523170a8b7a3b753b78753a67265723172b37053b772b5a0b571a5b0a5ba75b3a0
private theorem box30328_26_gram352_checked : box30328_26_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram351_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram352_run (by decide +kernel)

private def box30328_26_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram351_right.bind (run row30328Orientation.signs 32 0x852082b680b6807386538762653286a072a063b853b782b6a2b5b2758673b0738073a85387538253a67263726072a8b072a0b3708230b31053103210b0738073875331705310a8b753b731b7a0b7b3a7a2b572b5b1a571a5ba75a175b3a0))).map Grid.toRows)
private def box30328_26_gram353_run0 : Option (Grid 12) := box30328_26_gram353_run0Rows.map Grid.ofRows
private theorem box30328_26_gram353_run0_eq : (box30328_26_gram351_right.bind (run row30328Orientation.signs 32 0x852082b680b6807386538762653286a072a063b853b782b6a2b5b2758673b0738073a85387538253a67263726072a8b072a0b3708230b31053103210b0738073875331705310a8b753b731b7a0b7b3a7a2b572b5b1a571a5ba75a175b3a0)) = box30328_26_gram353_run0 := by decide +kernel

private def box30328_26_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram353_run0.bind (run row30328Orientation.signs 15 0x852082b680b6807386538762653286a072a063b853b782b6a2b5b2758673))).map Grid.toRows)
private def box30328_26_gram353_run32 : Option (Grid 12) := box30328_26_gram353_run32Rows.map Grid.ofRows
private theorem box30328_26_gram353_run32_eq : (box30328_26_gram353_run0.bind (run row30328Orientation.signs 15 0x852082b680b6807386538762653286a072a063b853b782b6a2b5b2758673)) = box30328_26_gram353_run32 := by decide +kernel

private theorem box30328_26_gram353_run : box30328_26_gram351_right.bind (run row30328Orientation.signs 47 0x852082b680b6807386538762653286a072a063b853b782b6a2b5b2758673b0738073a85387538253a67263726072a8b072a0b3708230b31053103210b0738073875331705310a8b753b731b7a0b7b3a7a2b572b5b1a571a5ba75a175b3a0) = box30328_26_gram353_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x852082b680b6807386538762653286a072a063b853b782b6a2b5b2758673b0738073a85387538253a67263726072a8b072a0b3708230b31053103210b0738073875331705310a8b753b731b7a0b7b3a7a2b572b5b1a571a5ba75a175b3a0 box30328_26_gram353_run0_eq (box30328_26_gram353_run32_eq)

def box30328_26_gram353 : Tree 12 := .close 47 0x852082b680b6807386538762653286a072a063b853b782b6a2b5b2758673b0738073a85387538253a67263726072a8b072a0b3708230b31053103210b0738073875331705310a8b753b731b7a0b7b3a7a2b572b5b1a571a5ba75a175b3a0
private theorem box30328_26_gram353_checked : box30328_26_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram351_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram353_run (by decide +kernel)

def box30328_26_gram351 : Tree 12 := .split 57 0xa37232a0a0b5a372a172b052b271a05171b072a032a0a0b571a5b0a5a372a172b052a051a1b071b0b2a072a032a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5a372b052a051a1b0b2a03270a0b5b0a5b052a051a1b0b2a072a03120a0b5b0a5b052a051a1b0b2a07120a0b5b052b2a02150 5 7 (-157834064921689) box30328_26_gram352 box30328_26_gram353
private theorem box30328_26_gram351_checked : box30328_26_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram350_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram351_run box30328_26_gram351_left_eq box30328_26_gram351_right_eq box30328_26_gram352_checked box30328_26_gram353_checked

private def box30328_26_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram350_right.bind (run row30328Orientation.signs 13 0xb052a1b0b2a0a0b571a5b052a1b0b210a0b5b0a5b052b2a02150))).map Grid.toRows)
private def box30328_26_gram354_run0 : Option (Grid 12) := box30328_26_gram354_run0Rows.map Grid.ofRows
private theorem box30328_26_gram354_run0_eq : (box30328_26_gram350_right.bind (run row30328Orientation.signs 13 0xb052a1b0b2a0a0b571a5b052a1b0b210a0b5b0a5b052b2a02150)) = box30328_26_gram354_run0 := by decide +kernel

private theorem box30328_26_gram354_run : box30328_26_gram350_right.bind (run row30328Orientation.signs 13 0xb052a1b0b2a0a0b571a5b052a1b0b210a0b5b0a5b052b2a02150) = box30328_26_gram354_run0 :=
  box30328_26_gram354_run0_eq

private def box30328_26_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram354_run0 0 0 5 7 (-157834064921689) false).map Grid.toRows)
private def box30328_26_gram354_left : Option (Grid 12) := box30328_26_gram354_leftRows.map Grid.ofRows
private theorem box30328_26_gram354_left_eq : splitChild? row30328Orientation.signs box30328_26_gram354_run0 0 0 5 7 (-157834064921689) false = box30328_26_gram354_left := by decide +kernel

private def box30328_26_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram354_run0 0 0 5 7 (-157834064921689) true).map Grid.toRows)
private def box30328_26_gram354_right : Option (Grid 12) := box30328_26_gram354_rightRows.map Grid.ofRows
private theorem box30328_26_gram354_right_eq : splitChild? row30328Orientation.signs box30328_26_gram354_run0 0 0 5 7 (-157834064921689) true = box30328_26_gram354_right := by decide +kernel

private def box30328_26_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram354_left.bind (run row30328Orientation.signs 32 0x80738052853287b082b6b0a582538052a05186b0a1b086a0321082b66052a8b086a0317082508230a8b7a0b571a5b0a5ba758073a8538753a6726572317260725370327072507150))).map Grid.toRows)
private def box30328_26_gram355_run0 : Option (Grid 12) := box30328_26_gram355_run0Rows.map Grid.ofRows
private theorem box30328_26_gram355_run0_eq : (box30328_26_gram354_left.bind (run row30328Orientation.signs 32 0x80738052853287b082b6b0a582538052a05186b0a1b086a0321082b66052a8b086a0317082508230a8b7a0b571a5b0a5ba758073a8538753a6726572317260725370327072507150)) = box30328_26_gram355_run0 := by decide +kernel

private def box30328_26_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram355_run0.bind (run row30328Orientation.signs 4 0x80738052853287b0))).map Grid.toRows)
private def box30328_26_gram355_run32 : Option (Grid 12) := box30328_26_gram355_run32Rows.map Grid.ofRows
private theorem box30328_26_gram355_run32_eq : (box30328_26_gram355_run0.bind (run row30328Orientation.signs 4 0x80738052853287b0)) = box30328_26_gram355_run32 := by decide +kernel

private theorem box30328_26_gram355_run : box30328_26_gram354_left.bind (run row30328Orientation.signs 36 0x80738052853287b082b6b0a582538052a05186b0a1b086a0321082b66052a8b086a0317082508230a8b7a0b571a5b0a5ba758073a8538753a6726572317260725370327072507150) = box30328_26_gram355_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x80738052853287b082b6b0a582538052a05186b0a1b086a0321082b66052a8b086a0317082508230a8b7a0b571a5b0a5ba758073a8538753a6726572317260725370327072507150 box30328_26_gram355_run0_eq (box30328_26_gram355_run32_eq)

def box30328_26_gram355 : Tree 12 := .close 36 0x80738052853287b082b6b0a582538052a05186b0a1b086a0321082b66052a8b086a0317082508230a8b7a0b571a5b0a5ba758073a8538753a6726572317260725370327072507150
private theorem box30328_26_gram355_checked : box30328_26_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram354_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram355_run (by decide +kernel)

private def box30328_26_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram354_right.bind (run row30328Orientation.signs 32 0x87308765658380738753865353828052653263b882b686738253b3a0637063b8867382738753a3726052b3a072a063705310321063a2a6726572a372b0526052a051a1b0b2a072a032a03170a2b5a0b5b1a56572a3723172b052a051a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram356_run0 : Option (Grid 12) := box30328_26_gram356_run0Rows.map Grid.ofRows
private theorem box30328_26_gram356_run0_eq : (box30328_26_gram354_right.bind (run row30328Orientation.signs 32 0x87308765658380738753865353828052653263b882b686738253b3a0637063b8867382738753a3726052b3a072a063705310321063a2a6726572a372b0526052a051a1b0b2a072a032a03170a2b5a0b5b1a56572a3723172b052a051a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_26_gram356_run0 := by decide +kernel

private def box30328_26_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram356_run0.bind (run row30328Orientation.signs 29 0x87308765658380738753865353828052653263b882b686738253b3a0637063b8867382738753a3726052b3a072a063705310321063a2a6726572))).map Grid.toRows)
private def box30328_26_gram356_run32 : Option (Grid 12) := box30328_26_gram356_run32Rows.map Grid.ofRows
private theorem box30328_26_gram356_run32_eq : (box30328_26_gram356_run0.bind (run row30328Orientation.signs 29 0x87308765658380738753865353828052653263b882b686738253b3a0637063b8867382738753a3726052b3a072a063705310321063a2a6726572)) = box30328_26_gram356_run32 := by decide +kernel

private theorem box30328_26_gram356_run : box30328_26_gram354_right.bind (run row30328Orientation.signs 61 0x87308765658380738753865353828052653263b882b686738253b3a0637063b8867382738753a3726052b3a072a063705310321063a2a6726572a372b0526052a051a1b0b2a072a032a03170a2b5a0b5b1a56572a3723172b052a051a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75) = box30328_26_gram356_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x87308765658380738753865353828052653263b882b686738253b3a0637063b8867382738753a3726052b3a072a063705310321063a2a6726572a372b0526052a051a1b0b2a072a032a03170a2b5a0b5b1a56572a3723172b052a051a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75 box30328_26_gram356_run0_eq (box30328_26_gram356_run32_eq)

def box30328_26_gram356 : Tree 12 := .close 61 0x87308765658380738753865353828052653263b882b686738253b3a0637063b8867382738753a3726052b3a072a063705310321063a2a6726572a372b0526052a051a1b0b2a072a032a03170a2b5a0b5b1a56572a3723172b052a051a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_26_gram356_checked : box30328_26_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram354_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram356_run (by decide +kernel)

def box30328_26_gram354 : Tree 12 := .split 13 0xb052a1b0b2a0a0b571a5b052a1b0b210a0b5b0a5b052b2a02150 5 7 (-157834064921689) box30328_26_gram355 box30328_26_gram356
private theorem box30328_26_gram354_checked : box30328_26_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram350_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram354_run box30328_26_gram354_left_eq box30328_26_gram354_right_eq box30328_26_gram355_checked box30328_26_gram356_checked

def box30328_26_gram350 : Tree 12 := .split 7 0xa0b5b052b0a5a073637232707230 0 5 (152183712950925) box30328_26_gram351 box30328_26_gram354
private theorem box30328_26_gram350_checked : box30328_26_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram344_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram350_run box30328_26_gram350_left_eq box30328_26_gram350_right_eq box30328_26_gram351_checked box30328_26_gram354_checked

def box30328_26_gram344 : Tree 12 := .split 5 0x72a0a1b5a0b5b2a5ba75 0 7 (106910469005980) box30328_26_gram345 box30328_26_gram350
theorem box30328_26_gram344_checked : box30328_26_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram343_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram344_run box30328_26_gram344_left_eq box30328_26_gram344_right_eq box30328_26_gram345_checked box30328_26_gram350_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
