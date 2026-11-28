module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30325_7_start : Option (Grid 12) := box30325_7_startRows.map Grid.ofRows
private theorem box30325_7_start_eq : (some (angleStart row30325Pattern row30325Cuts (206373934487043, 206743370393976))) = box30325_7_start := by decide +kernel

private def box30325_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_start.bind (run row30325Orientation.signs 3 0xb37691b46582))).map Grid.toRows)
private def box30325_7_gram0_run0 : Option (Grid 12) := box30325_7_gram0_run0Rows.map Grid.ofRows
private theorem box30325_7_gram0_run0_eq : (box30325_7_start.bind (run row30325Orientation.signs 3 0xb37691b46582)) = box30325_7_gram0_run0 := by decide +kernel

private theorem box30325_7_gram0_run : box30325_7_start.bind (run row30325Orientation.signs 3 0xb37691b46582) = box30325_7_gram0_run0 :=
  box30325_7_gram0_run0_eq

private def box30325_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram0_run0 0 0 6 10 (-112544477981022) false).map Grid.toRows)
private def box30325_7_gram0_left : Option (Grid 12) := box30325_7_gram0_leftRows.map Grid.ofRows
private theorem box30325_7_gram0_left_eq : splitChild? row30325Orientation.signs box30325_7_gram0_run0 0 0 6 10 (-112544477981022) false = box30325_7_gram0_left := by decide +kernel

private def box30325_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram0_run0 0 0 6 10 (-112544477981022) true).map Grid.toRows)
private def box30325_7_gram0_right : Option (Grid 12) := box30325_7_gram0_rightRows.map Grid.ofRows
private theorem box30325_7_gram0_right_eq : splitChild? row30325Orientation.signs box30325_7_gram0_run0 0 0 6 10 (-112544477981022) true = box30325_7_gram0_right := by decide +kernel

private def box30325_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram0_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_7_gram1_run0 : Option (Grid 12) := box30325_7_gram1_run0Rows.map Grid.ofRows
private theorem box30325_7_gram1_run0_eq : (box30325_7_gram0_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_7_gram1_run0 := by decide +kernel

private theorem box30325_7_gram1_run : box30325_7_gram0_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_7_gram1_run0 :=
  box30325_7_gram1_run0_eq

def box30325_7_gram1 : Tree 12 := .close 1 0xa296
private theorem box30325_7_gram1_checked : box30325_7_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box30325_7_gram1_run (by decide +kernel)

private theorem box30325_7_gram2_run : box30325_7_gram0_right.bind (run row30325Orientation.signs 0 0x0) = box30325_7_gram0_right :=
  run_from_zero row30325Orientation.signs 0 box30325_7_gram0_right

private def box30325_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram0_right 0 0 10 11 (116139792878994) false).map Grid.toRows)
private def box30325_7_gram2_left : Option (Grid 12) := box30325_7_gram2_leftRows.map Grid.ofRows
private theorem box30325_7_gram2_left_eq : splitChild? row30325Orientation.signs box30325_7_gram0_right 0 0 10 11 (116139792878994) false = box30325_7_gram2_left := by decide +kernel

private def box30325_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram0_right 0 0 10 11 (116139792878994) true).map Grid.toRows)
private def box30325_7_gram2_right : Option (Grid 12) := box30325_7_gram2_rightRows.map Grid.ofRows
private theorem box30325_7_gram2_right_eq : splitChild? row30325Orientation.signs box30325_7_gram0_right 0 0 10 11 (116139792878994) true = box30325_7_gram2_right := by decide +kernel

private def box30325_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram2_left.bind (run row30325Orientation.signs 5 0x71a5a49175baa1b9a1b5))).map Grid.toRows)
private def box30325_7_gram3_run0 : Option (Grid 12) := box30325_7_gram3_run0Rows.map Grid.ofRows
private theorem box30325_7_gram3_run0_eq : (box30325_7_gram2_left.bind (run row30325Orientation.signs 5 0x71a5a49175baa1b9a1b5)) = box30325_7_gram3_run0 := by decide +kernel

private theorem box30325_7_gram3_run : box30325_7_gram2_left.bind (run row30325Orientation.signs 5 0x71a5a49175baa1b9a1b5) = box30325_7_gram3_run0 :=
  box30325_7_gram3_run0_eq

private def box30325_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram3_run0 0 0 6 10 (-66845539726901) false).map Grid.toRows)
private def box30325_7_gram3_left : Option (Grid 12) := box30325_7_gram3_leftRows.map Grid.ofRows
private theorem box30325_7_gram3_left_eq : splitChild? row30325Orientation.signs box30325_7_gram3_run0 0 0 6 10 (-66845539726901) false = box30325_7_gram3_left := by decide +kernel

private def box30325_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram3_run0 0 0 6 10 (-66845539726901) true).map Grid.toRows)
private def box30325_7_gram3_right : Option (Grid 12) := box30325_7_gram3_rightRows.map Grid.ofRows
private theorem box30325_7_gram3_right_eq : splitChild? row30325Orientation.signs box30325_7_gram3_run0 0 0 6 10 (-66845539726901) true = box30325_7_gram3_right := by decide +kernel

private def box30325_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram3_left.bind (run row30325Orientation.signs 13 0x76a997b17163312021b9317661946152b29121b964a992a665a2))).map Grid.toRows)
private def box30325_7_gram4_run0 : Option (Grid 12) := box30325_7_gram4_run0Rows.map Grid.ofRows
private theorem box30325_7_gram4_run0_eq : (box30325_7_gram3_left.bind (run row30325Orientation.signs 13 0x76a997b17163312021b9317661946152b29121b964a992a665a2)) = box30325_7_gram4_run0 := by decide +kernel

private theorem box30325_7_gram4_run : box30325_7_gram3_left.bind (run row30325Orientation.signs 13 0x76a997b17163312021b9317661946152b29121b964a992a665a2) = box30325_7_gram4_run0 :=
  box30325_7_gram4_run0_eq

def box30325_7_gram4 : Tree 12 := .close 13 0x76a997b17163312021b9317661946152b29121b964a992a665a2
private theorem box30325_7_gram4_checked : box30325_7_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30325_7_gram4_run (by decide +kernel)

private def box30325_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram3_right.bind (run row30325Orientation.signs 9 0x7063603232606152603221b992a632a6a376))).map Grid.toRows)
private def box30325_7_gram5_run0 : Option (Grid 12) := box30325_7_gram5_run0Rows.map Grid.ofRows
private theorem box30325_7_gram5_run0_eq : (box30325_7_gram3_right.bind (run row30325Orientation.signs 9 0x7063603232606152603221b992a632a6a376)) = box30325_7_gram5_run0 := by decide +kernel

private theorem box30325_7_gram5_run : box30325_7_gram3_right.bind (run row30325Orientation.signs 9 0x7063603232606152603221b992a632a6a376) = box30325_7_gram5_run0 :=
  box30325_7_gram5_run0_eq

private def box30325_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram5_run0 0 0 10 11 (70838004121503) false).map Grid.toRows)
private def box30325_7_gram5_left : Option (Grid 12) := box30325_7_gram5_leftRows.map Grid.ofRows
private theorem box30325_7_gram5_left_eq : splitChild? row30325Orientation.signs box30325_7_gram5_run0 0 0 10 11 (70838004121503) false = box30325_7_gram5_left := by decide +kernel

private def box30325_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram5_run0 0 0 10 11 (70838004121503) true).map Grid.toRows)
private def box30325_7_gram5_right : Option (Grid 12) := box30325_7_gram5_rightRows.map Grid.ofRows
private theorem box30325_7_gram5_right_eq : splitChild? row30325Orientation.signs box30325_7_gram5_run0 0 0 10 11 (70838004121503) true = box30325_7_gram5_right := by decide +kernel

private def box30325_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram5_left.bind (run row30325Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box30325_7_gram6_run0 : Option (Grid 12) := box30325_7_gram6_run0Rows.map Grid.ofRows
private theorem box30325_7_gram6_run0_eq : (box30325_7_gram5_left.bind (run row30325Orientation.signs 1 0xb4a9)) = box30325_7_gram6_run0 := by decide +kernel

private theorem box30325_7_gram6_run : box30325_7_gram5_left.bind (run row30325Orientation.signs 1 0xb4a9) = box30325_7_gram6_run0 :=
  box30325_7_gram6_run0_eq

def box30325_7_gram6 : Tree 12 := .close 1 0xb4a9
private theorem box30325_7_gram6_checked : box30325_7_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30325_7_gram6_run (by decide +kernel)

private def box30325_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram5_right.bind (run row30325Orientation.signs 4 0x61a971a575baa1b9))).map Grid.toRows)
private def box30325_7_gram7_run0 : Option (Grid 12) := box30325_7_gram7_run0Rows.map Grid.ofRows
private theorem box30325_7_gram7_run0_eq : (box30325_7_gram5_right.bind (run row30325Orientation.signs 4 0x61a971a575baa1b9)) = box30325_7_gram7_run0 := by decide +kernel

private theorem box30325_7_gram7_run : box30325_7_gram5_right.bind (run row30325Orientation.signs 4 0x61a971a575baa1b9) = box30325_7_gram7_run0 :=
  box30325_7_gram7_run0_eq

private def box30325_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram7_run0 0 0 6 10 (-43996070599841) false).map Grid.toRows)
private def box30325_7_gram7_left : Option (Grid 12) := box30325_7_gram7_leftRows.map Grid.ofRows
private theorem box30325_7_gram7_left_eq : splitChild? row30325Orientation.signs box30325_7_gram7_run0 0 0 6 10 (-43996070599841) false = box30325_7_gram7_left := by decide +kernel

private def box30325_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram7_run0 0 0 6 10 (-43996070599841) true).map Grid.toRows)
private def box30325_7_gram7_right : Option (Grid 12) := box30325_7_gram7_rightRows.map Grid.ofRows
private theorem box30325_7_gram7_right_eq : splitChild? row30325Orientation.signs box30325_7_gram7_run0 0 0 6 10 (-43996070599841) true = box30325_7_gram7_right := by decide +kernel

private def box30325_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram7_left.bind (run row30325Orientation.signs 7 0x7631312071b921b997a6b2a692a6))).map Grid.toRows)
private def box30325_7_gram8_run0 : Option (Grid 12) := box30325_7_gram8_run0Rows.map Grid.ofRows
private theorem box30325_7_gram8_run0_eq : (box30325_7_gram7_left.bind (run row30325Orientation.signs 7 0x7631312071b921b997a6b2a692a6)) = box30325_7_gram8_run0 := by decide +kernel

private theorem box30325_7_gram8_run : box30325_7_gram7_left.bind (run row30325Orientation.signs 7 0x7631312071b921b997a6b2a692a6) = box30325_7_gram8_run0 :=
  box30325_7_gram8_run0_eq

def box30325_7_gram8 : Tree 12 := .close 7 0x7631312071b921b997a6b2a692a6
private theorem box30325_7_gram8_checked : box30325_7_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box30325_7_gram8_run (by decide +kernel)

private def box30325_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram7_right.bind (run row30325Orientation.signs 11 0xa3b1b371ba317130312021b992b6b3a6b2a632a6a376))).map Grid.toRows)
private def box30325_7_gram9_run0 : Option (Grid 12) := box30325_7_gram9_run0Rows.map Grid.ofRows
private theorem box30325_7_gram9_run0_eq : (box30325_7_gram7_right.bind (run row30325Orientation.signs 11 0xa3b1b371ba317130312021b992b6b3a6b2a632a6a376)) = box30325_7_gram9_run0 := by decide +kernel

private theorem box30325_7_gram9_run : box30325_7_gram7_right.bind (run row30325Orientation.signs 11 0xa3b1b371ba317130312021b992b6b3a6b2a632a6a376) = box30325_7_gram9_run0 :=
  box30325_7_gram9_run0_eq

def box30325_7_gram9 : Tree 12 := .close 11 0xa3b1b371ba317130312021b992b6b3a6b2a632a6a376
private theorem box30325_7_gram9_checked : box30325_7_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box30325_7_gram9_run (by decide +kernel)

def box30325_7_gram7 : Tree 12 := .split 4 0x61a971a575baa1b9 6 10 (-43996070599841) box30325_7_gram8 box30325_7_gram9
private theorem box30325_7_gram7_checked : box30325_7_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box30325_7_gram7_run box30325_7_gram7_left_eq box30325_7_gram7_right_eq box30325_7_gram8_checked box30325_7_gram9_checked

def box30325_7_gram5 : Tree 12 := .split 9 0x7063603232606152603221b992a632a6a376 10 11 (70838004121503) box30325_7_gram6 box30325_7_gram7
private theorem box30325_7_gram5_checked : box30325_7_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_7_gram5_run box30325_7_gram5_left_eq box30325_7_gram5_right_eq box30325_7_gram6_checked box30325_7_gram7_checked

def box30325_7_gram3 : Tree 12 := .split 5 0x71a5a49175baa1b9a1b5 6 10 (-66845539726901) box30325_7_gram4 box30325_7_gram5
private theorem box30325_7_gram3_checked : box30325_7_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box30325_7_gram3_run box30325_7_gram3_left_eq box30325_7_gram3_right_eq box30325_7_gram4_checked box30325_7_gram5_checked

private def box30325_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box30325_7_gram10_run0 : Option (Grid 12) := box30325_7_gram10_run0Rows.map Grid.ofRows
private theorem box30325_7_gram10_run0_eq : (box30325_7_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7)) = box30325_7_gram10_run0 := by decide +kernel

private theorem box30325_7_gram10_run : box30325_7_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7) = box30325_7_gram10_run0 :=
  box30325_7_gram10_run0_eq

private def box30325_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram10_run0 0 0 6 10 (-66845539726901) false).map Grid.toRows)
private def box30325_7_gram10_left : Option (Grid 12) := box30325_7_gram10_leftRows.map Grid.ofRows
private theorem box30325_7_gram10_left_eq : splitChild? row30325Orientation.signs box30325_7_gram10_run0 0 0 6 10 (-66845539726901) false = box30325_7_gram10_left := by decide +kernel

private def box30325_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram10_run0 0 0 6 10 (-66845539726901) true).map Grid.toRows)
private def box30325_7_gram10_right : Option (Grid 12) := box30325_7_gram10_rightRows.map Grid.ofRows
private theorem box30325_7_gram10_right_eq : splitChild? row30325Orientation.signs box30325_7_gram10_run0 0 0 6 10 (-66845539726901) true = box30325_7_gram10_right := by decide +kernel

private def box30325_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram10_left.bind (run row30325Orientation.signs 27 0xb9319321312032a8a3b7a89698a293a2a832b3913120321031b921b992a6a8969376a2b59862312021b9a3b797a6b2a692a6ba86a862))).map Grid.toRows)
private def box30325_7_gram11_run0 : Option (Grid 12) := box30325_7_gram11_run0Rows.map Grid.ofRows
private theorem box30325_7_gram11_run0_eq : (box30325_7_gram10_left.bind (run row30325Orientation.signs 27 0xb9319321312032a8a3b7a89698a293a2a832b3913120321031b921b992a6a8969376a2b59862312021b9a3b797a6b2a692a6ba86a862)) = box30325_7_gram11_run0 := by decide +kernel

private theorem box30325_7_gram11_run : box30325_7_gram10_left.bind (run row30325Orientation.signs 27 0xb9319321312032a8a3b7a89698a293a2a832b3913120321031b921b992a6a8969376a2b59862312021b9a3b797a6b2a692a6ba86a862) = box30325_7_gram11_run0 :=
  box30325_7_gram11_run0_eq

def box30325_7_gram11 : Tree 12 := .close 27 0xb9319321312032a8a3b7a89698a293a2a832b3913120321031b921b992a6a8969376a2b59862312021b9a3b797a6b2a692a6ba86a862
private theorem box30325_7_gram11_checked : box30325_7_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box30325_7_gram11_run (by decide +kernel)

private def box30325_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram10_right.bind (run row30325Orientation.signs 5 0x937697a692a632a6a376))).map Grid.toRows)
private def box30325_7_gram12_run0 : Option (Grid 12) := box30325_7_gram12_run0Rows.map Grid.ofRows
private theorem box30325_7_gram12_run0_eq : (box30325_7_gram10_right.bind (run row30325Orientation.signs 5 0x937697a692a632a6a376)) = box30325_7_gram12_run0 := by decide +kernel

private theorem box30325_7_gram12_run : box30325_7_gram10_right.bind (run row30325Orientation.signs 5 0x937697a692a632a6a376) = box30325_7_gram12_run0 :=
  box30325_7_gram12_run0_eq

private def box30325_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram12_run0 0 0 10 11 (161441581636485) false).map Grid.toRows)
private def box30325_7_gram12_left : Option (Grid 12) := box30325_7_gram12_leftRows.map Grid.ofRows
private theorem box30325_7_gram12_left_eq : splitChild? row30325Orientation.signs box30325_7_gram12_run0 0 0 10 11 (161441581636485) false = box30325_7_gram12_left := by decide +kernel

private def box30325_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram12_run0 0 0 10 11 (161441581636485) true).map Grid.toRows)
private def box30325_7_gram12_right : Option (Grid 12) := box30325_7_gram12_rightRows.map Grid.ofRows
private theorem box30325_7_gram12_right_eq : splitChild? row30325Orientation.signs box30325_7_gram12_run0 0 0 10 11 (161441581636485) true = box30325_7_gram12_right := by decide +kernel

private def box30325_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram12_left.bind (run row30325Orientation.signs 1 0x75ba))).map Grid.toRows)
private def box30325_7_gram13_run0 : Option (Grid 12) := box30325_7_gram13_run0Rows.map Grid.ofRows
private theorem box30325_7_gram13_run0_eq : (box30325_7_gram12_left.bind (run row30325Orientation.signs 1 0x75ba)) = box30325_7_gram13_run0 := by decide +kernel

private theorem box30325_7_gram13_run : box30325_7_gram12_left.bind (run row30325Orientation.signs 1 0x75ba) = box30325_7_gram13_run0 :=
  box30325_7_gram13_run0_eq

private def box30325_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram13_run0 0 0 6 10 (-43996070599841) false).map Grid.toRows)
private def box30325_7_gram13_left : Option (Grid 12) := box30325_7_gram13_leftRows.map Grid.ofRows
private theorem box30325_7_gram13_left_eq : splitChild? row30325Orientation.signs box30325_7_gram13_run0 0 0 6 10 (-43996070599841) false = box30325_7_gram13_left := by decide +kernel

private def box30325_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_7_gram13_run0 0 0 6 10 (-43996070599841) true).map Grid.toRows)
private def box30325_7_gram13_right : Option (Grid 12) := box30325_7_gram13_rightRows.map Grid.ofRows
private theorem box30325_7_gram13_right_eq : splitChild? row30325Orientation.signs box30325_7_gram13_run0 0 0 6 10 (-43996070599841) true = box30325_7_gram13_right := by decide +kernel

private def box30325_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram13_left.bind (run row30325Orientation.signs 16 0xb19771a5a163716361527130312031b921b993a797a693a6b2a692a632a665a2))).map Grid.toRows)
private def box30325_7_gram14_run0 : Option (Grid 12) := box30325_7_gram14_run0Rows.map Grid.ofRows
private theorem box30325_7_gram14_run0_eq : (box30325_7_gram13_left.bind (run row30325Orientation.signs 16 0xb19771a5a163716361527130312031b921b993a797a693a6b2a692a632a665a2)) = box30325_7_gram14_run0 := by decide +kernel

private theorem box30325_7_gram14_run : box30325_7_gram13_left.bind (run row30325Orientation.signs 16 0xb19771a5a163716361527130312031b921b993a797a693a6b2a692a632a665a2) = box30325_7_gram14_run0 :=
  box30325_7_gram14_run0_eq

def box30325_7_gram14 : Tree 12 := .close 16 0xb19771a5a163716361527130312031b921b993a797a693a6b2a692a632a665a2
private theorem box30325_7_gram14_checked : box30325_7_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box30325_7_gram14_run (by decide +kernel)

private def box30325_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram13_right.bind (run row30325Orientation.signs 9 0x63a7a39693b1312021b993a6b2a632a6a376))).map Grid.toRows)
private def box30325_7_gram15_run0 : Option (Grid 12) := box30325_7_gram15_run0Rows.map Grid.ofRows
private theorem box30325_7_gram15_run0_eq : (box30325_7_gram13_right.bind (run row30325Orientation.signs 9 0x63a7a39693b1312021b993a6b2a632a6a376)) = box30325_7_gram15_run0 := by decide +kernel

private theorem box30325_7_gram15_run : box30325_7_gram13_right.bind (run row30325Orientation.signs 9 0x63a7a39693b1312021b993a6b2a632a6a376) = box30325_7_gram15_run0 :=
  box30325_7_gram15_run0_eq

def box30325_7_gram15 : Tree 12 := .close 9 0x63a7a39693b1312021b993a6b2a632a6a376
private theorem box30325_7_gram15_checked : box30325_7_gram15.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box30325_7_gram15_run (by decide +kernel)

def box30325_7_gram13 : Tree 12 := .split 1 0x75ba 6 10 (-43996070599841) box30325_7_gram14 box30325_7_gram15
private theorem box30325_7_gram13_checked : box30325_7_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box30325_7_gram13_run box30325_7_gram13_left_eq box30325_7_gram13_right_eq box30325_7_gram14_checked box30325_7_gram15_checked

private def box30325_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_7_gram12_right.bind (run row30325Orientation.signs 19 0x63a993b1937697b171a5a163716361527130312075a670636032321075ba31b921b9b3a7b2a6))).map Grid.toRows)
private def box30325_7_gram16_run0 : Option (Grid 12) := box30325_7_gram16_run0Rows.map Grid.ofRows
private theorem box30325_7_gram16_run0_eq : (box30325_7_gram12_right.bind (run row30325Orientation.signs 19 0x63a993b1937697b171a5a163716361527130312075a670636032321075ba31b921b9b3a7b2a6)) = box30325_7_gram16_run0 := by decide +kernel

private theorem box30325_7_gram16_run : box30325_7_gram12_right.bind (run row30325Orientation.signs 19 0x63a993b1937697b171a5a163716361527130312075a670636032321075ba31b921b9b3a7b2a6) = box30325_7_gram16_run0 :=
  box30325_7_gram16_run0_eq

def box30325_7_gram16 : Tree 12 := .close 19 0x63a993b1937697b171a5a163716361527130312075a670636032321075ba31b921b9b3a7b2a6
private theorem box30325_7_gram16_checked : box30325_7_gram16.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box30325_7_gram16_run (by decide +kernel)

def box30325_7_gram12 : Tree 12 := .split 5 0x937697a692a632a6a376 10 11 (161441581636485) box30325_7_gram13 box30325_7_gram16
private theorem box30325_7_gram12_checked : box30325_7_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box30325_7_gram12_run box30325_7_gram12_left_eq box30325_7_gram12_right_eq box30325_7_gram13_checked box30325_7_gram16_checked

def box30325_7_gram10 : Tree 12 := .split 1 0xb3a7 6 10 (-66845539726901) box30325_7_gram11 box30325_7_gram12
private theorem box30325_7_gram10_checked : box30325_7_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30325_7_gram10_run box30325_7_gram10_left_eq box30325_7_gram10_right_eq box30325_7_gram11_checked box30325_7_gram12_checked

def box30325_7_gram2 : Tree 12 := .split 0 0x0 10 11 (116139792878994) box30325_7_gram3 box30325_7_gram10
private theorem box30325_7_gram2_checked : box30325_7_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_7_gram2_run box30325_7_gram2_left_eq box30325_7_gram2_right_eq box30325_7_gram3_checked box30325_7_gram10_checked

def box30325_7_gram0 : Tree 12 := .split 3 0xb37691b46582 6 10 (-112544477981022) box30325_7_gram1 box30325_7_gram2
private theorem box30325_7_gram0_checked : box30325_7_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_7_start = true :=
  Tree.checkToFrom_split_eq box30325_7_gram0_run box30325_7_gram0_left_eq box30325_7_gram0_right_eq box30325_7_gram1_checked box30325_7_gram2_checked

def box30325_7 : CoherenceTree 12 := .box box30325_7_gram0

theorem box30325_7_checked : box30325_7.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30325_7_gram0)
    box30325_7_start_eq box30325_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
