module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30325_8_start : Option (Grid 12) := box30325_8_startRows.map Grid.ofRows
private theorem box30325_8_start_eq : (some (angleStart row30325Pattern row30325Cuts (206743370393976, 207112806300908))) = box30325_8_start := by decide +kernel

private def box30325_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_start.bind (run row30325Orientation.signs 3 0xb37691b46582))).map Grid.toRows)
private def box30325_8_gram0_run0 : Option (Grid 12) := box30325_8_gram0_run0Rows.map Grid.ofRows
private theorem box30325_8_gram0_run0_eq : (box30325_8_start.bind (run row30325Orientation.signs 3 0xb37691b46582)) = box30325_8_gram0_run0 := by decide +kernel

private theorem box30325_8_gram0_run : box30325_8_start.bind (run row30325Orientation.signs 3 0xb37691b46582) = box30325_8_gram0_run0 :=
  box30325_8_gram0_run0_eq

private def box30325_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram0_run0 0 0 6 10 (-112896127136645) false).map Grid.toRows)
private def box30325_8_gram0_left : Option (Grid 12) := box30325_8_gram0_leftRows.map Grid.ofRows
private theorem box30325_8_gram0_left_eq : splitChild? row30325Orientation.signs box30325_8_gram0_run0 0 0 6 10 (-112896127136645) false = box30325_8_gram0_left := by decide +kernel

private def box30325_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram0_run0 0 0 6 10 (-112896127136645) true).map Grid.toRows)
private def box30325_8_gram0_right : Option (Grid 12) := box30325_8_gram0_rightRows.map Grid.ofRows
private theorem box30325_8_gram0_right_eq : splitChild? row30325Orientation.signs box30325_8_gram0_run0 0 0 6 10 (-112896127136645) true = box30325_8_gram0_right := by decide +kernel

private def box30325_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram0_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_8_gram1_run0 : Option (Grid 12) := box30325_8_gram1_run0Rows.map Grid.ofRows
private theorem box30325_8_gram1_run0_eq : (box30325_8_gram0_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_8_gram1_run0 := by decide +kernel

private theorem box30325_8_gram1_run : box30325_8_gram0_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_8_gram1_run0 :=
  box30325_8_gram1_run0_eq

def box30325_8_gram1 : Tree 12 := .close 1 0xa296
private theorem box30325_8_gram1_checked : box30325_8_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box30325_8_gram1_run (by decide +kernel)

private theorem box30325_8_gram2_run : box30325_8_gram0_right.bind (run row30325Orientation.signs 0 0x0) = box30325_8_gram0_right :=
  run_from_zero row30325Orientation.signs 0 box30325_8_gram0_right

private def box30325_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram0_right 0 0 10 11 (116833522949415) false).map Grid.toRows)
private def box30325_8_gram2_left : Option (Grid 12) := box30325_8_gram2_leftRows.map Grid.ofRows
private theorem box30325_8_gram2_left_eq : splitChild? row30325Orientation.signs box30325_8_gram0_right 0 0 10 11 (116833522949415) false = box30325_8_gram2_left := by decide +kernel

private def box30325_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram0_right 0 0 10 11 (116833522949415) true).map Grid.toRows)
private def box30325_8_gram2_right : Option (Grid 12) := box30325_8_gram2_rightRows.map Grid.ofRows
private theorem box30325_8_gram2_right_eq : splitChild? row30325Orientation.signs box30325_8_gram0_right 0 0 10 11 (116833522949415) true = box30325_8_gram2_right := by decide +kernel

private def box30325_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram2_left.bind (run row30325Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box30325_8_gram3_run0 : Option (Grid 12) := box30325_8_gram3_run0Rows.map Grid.ofRows
private theorem box30325_8_gram3_run0_eq : (box30325_8_gram2_left.bind (run row30325Orientation.signs 1 0xa1b5)) = box30325_8_gram3_run0 := by decide +kernel

private theorem box30325_8_gram3_run : box30325_8_gram2_left.bind (run row30325Orientation.signs 1 0xa1b5) = box30325_8_gram3_run0 :=
  box30325_8_gram3_run0_eq

private def box30325_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram3_run0 0 0 6 10 (-67563580767369) false).map Grid.toRows)
private def box30325_8_gram3_left : Option (Grid 12) := box30325_8_gram3_leftRows.map Grid.ofRows
private theorem box30325_8_gram3_left_eq : splitChild? row30325Orientation.signs box30325_8_gram3_run0 0 0 6 10 (-67563580767369) false = box30325_8_gram3_left := by decide +kernel

private def box30325_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram3_run0 0 0 6 10 (-67563580767369) true).map Grid.toRows)
private def box30325_8_gram3_right : Option (Grid 12) := box30325_8_gram3_rightRows.map Grid.ofRows
private theorem box30325_8_gram3_right_eq : splitChild? row30325Orientation.signs box30325_8_gram3_run0 0 0 6 10 (-67563580767369) true = box30325_8_gram3_right := by decide +kernel

private def box30325_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram3_left.bind (run row30325Orientation.signs 9 0x61526194312021b964a9a491b29192a665a2))).map Grid.toRows)
private def box30325_8_gram4_run0 : Option (Grid 12) := box30325_8_gram4_run0Rows.map Grid.ofRows
private theorem box30325_8_gram4_run0_eq : (box30325_8_gram3_left.bind (run row30325Orientation.signs 9 0x61526194312021b964a9a491b29192a665a2)) = box30325_8_gram4_run0 := by decide +kernel

private theorem box30325_8_gram4_run : box30325_8_gram3_left.bind (run row30325Orientation.signs 9 0x61526194312021b964a9a491b29192a665a2) = box30325_8_gram4_run0 :=
  box30325_8_gram4_run0_eq

private def box30325_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram4_run0 0 0 10 11 (72027722873946) false).map Grid.toRows)
private def box30325_8_gram4_left : Option (Grid 12) := box30325_8_gram4_leftRows.map Grid.ofRows
private theorem box30325_8_gram4_left_eq : splitChild? row30325Orientation.signs box30325_8_gram4_run0 0 0 10 11 (72027722873946) false = box30325_8_gram4_left := by decide +kernel

private def box30325_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram4_run0 0 0 10 11 (72027722873946) true).map Grid.toRows)
private def box30325_8_gram4_right : Option (Grid 12) := box30325_8_gram4_rightRows.map Grid.ofRows
private theorem box30325_8_gram4_right_eq : splitChild? row30325Orientation.signs box30325_8_gram4_run0 0 0 10 11 (72027722873946) true = box30325_8_gram4_right := by decide +kernel

private def box30325_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram4_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9))).map Grid.toRows)
private def box30325_8_gram5_run0 : Option (Grid 12) := box30325_8_gram5_run0Rows.map Grid.ofRows
private theorem box30325_8_gram5_run0_eq : (box30325_8_gram4_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9)) = box30325_8_gram5_run0 := by decide +kernel

private theorem box30325_8_gram5_run : box30325_8_gram4_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9) = box30325_8_gram5_run0 :=
  box30325_8_gram5_run0_eq

def box30325_8_gram5 : Tree 12 := .close 3 0xa941a4b9a1b9
private theorem box30325_8_gram5_checked : box30325_8_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30325_8_gram5_run (by decide +kernel)

private def box30325_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram4_right.bind (run row30325Orientation.signs 7 0x76a997b17163317671a575baa1b9))).map Grid.toRows)
private def box30325_8_gram6_run0 : Option (Grid 12) := box30325_8_gram6_run0Rows.map Grid.ofRows
private theorem box30325_8_gram6_run0_eq : (box30325_8_gram4_right.bind (run row30325Orientation.signs 7 0x76a997b17163317671a575baa1b9)) = box30325_8_gram6_run0 := by decide +kernel

private theorem box30325_8_gram6_run : box30325_8_gram4_right.bind (run row30325Orientation.signs 7 0x76a997b17163317671a575baa1b9) = box30325_8_gram6_run0 :=
  box30325_8_gram6_run0_eq

def box30325_8_gram6 : Tree 12 := .close 7 0x76a997b17163317671a575baa1b9
private theorem box30325_8_gram6_checked : box30325_8_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box30325_8_gram6_run (by decide +kernel)

def box30325_8_gram4 : Tree 12 := .split 9 0x61526194312021b964a9a491b29192a665a2 10 11 (72027722873946) box30325_8_gram5 box30325_8_gram6
private theorem box30325_8_gram4_checked : box30325_8_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box30325_8_gram4_run box30325_8_gram4_left_eq box30325_8_gram4_right_eq box30325_8_gram5_checked box30325_8_gram6_checked

private def box30325_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram3_right.bind (run row30325Orientation.signs 3 0x615221b992a6))).map Grid.toRows)
private def box30325_8_gram7_run0 : Option (Grid 12) := box30325_8_gram7_run0Rows.map Grid.ofRows
private theorem box30325_8_gram7_run0_eq : (box30325_8_gram3_right.bind (run row30325Orientation.signs 3 0x615221b992a6)) = box30325_8_gram7_run0 := by decide +kernel

private theorem box30325_8_gram7_run : box30325_8_gram3_right.bind (run row30325Orientation.signs 3 0x615221b992a6) = box30325_8_gram7_run0 :=
  box30325_8_gram7_run0_eq

private def box30325_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram7_run0 0 0 10 11 (71693881273668) false).map Grid.toRows)
private def box30325_8_gram7_left : Option (Grid 12) := box30325_8_gram7_leftRows.map Grid.ofRows
private theorem box30325_8_gram7_left_eq : splitChild? row30325Orientation.signs box30325_8_gram7_run0 0 0 10 11 (71693881273668) false = box30325_8_gram7_left := by decide +kernel

private def box30325_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram7_run0 0 0 10 11 (71693881273668) true).map Grid.toRows)
private def box30325_8_gram7_right : Option (Grid 12) := box30325_8_gram7_rightRows.map Grid.ofRows
private theorem box30325_8_gram7_right_eq : splitChild? row30325Orientation.signs box30325_8_gram7_run0 0 0 10 11 (71693881273668) true = box30325_8_gram7_right := by decide +kernel

private def box30325_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram7_left.bind (run row30325Orientation.signs 7 0x42baa4b942b942b892b6b2a6b2a5))).map Grid.toRows)
private def box30325_8_gram8_run0 : Option (Grid 12) := box30325_8_gram8_run0Rows.map Grid.ofRows
private theorem box30325_8_gram8_run0_eq : (box30325_8_gram7_left.bind (run row30325Orientation.signs 7 0x42baa4b942b942b892b6b2a6b2a5)) = box30325_8_gram8_run0 := by decide +kernel

private theorem box30325_8_gram8_run : box30325_8_gram7_left.bind (run row30325Orientation.signs 7 0x42baa4b942b942b892b6b2a6b2a5) = box30325_8_gram8_run0 :=
  box30325_8_gram8_run0_eq

def box30325_8_gram8 : Tree 12 := .close 7 0x42baa4b942b942b892b6b2a6b2a5
private theorem box30325_8_gram8_checked : box30325_8_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30325_8_gram8_run (by decide +kernel)

private def box30325_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram7_right.bind (run row30325Orientation.signs 4 0x61a971a575baa1b9))).map Grid.toRows)
private def box30325_8_gram9_run0 : Option (Grid 12) := box30325_8_gram9_run0Rows.map Grid.ofRows
private theorem box30325_8_gram9_run0_eq : (box30325_8_gram7_right.bind (run row30325Orientation.signs 4 0x61a971a575baa1b9)) = box30325_8_gram9_run0 := by decide +kernel

private theorem box30325_8_gram9_run : box30325_8_gram7_right.bind (run row30325Orientation.signs 4 0x61a971a575baa1b9) = box30325_8_gram9_run0 :=
  box30325_8_gram9_run0_eq

private def box30325_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram9_run0 0 0 6 10 (-44897307582731) false).map Grid.toRows)
private def box30325_8_gram9_left : Option (Grid 12) := box30325_8_gram9_leftRows.map Grid.ofRows
private theorem box30325_8_gram9_left_eq : splitChild? row30325Orientation.signs box30325_8_gram9_run0 0 0 6 10 (-44897307582731) false = box30325_8_gram9_left := by decide +kernel

private def box30325_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram9_run0 0 0 6 10 (-44897307582731) true).map Grid.toRows)
private def box30325_8_gram9_right : Option (Grid 12) := box30325_8_gram9_rightRows.map Grid.ofRows
private theorem box30325_8_gram9_right_eq : splitChild? row30325Orientation.signs box30325_8_gram9_run0 0 0 6 10 (-44897307582731) true = box30325_8_gram9_right := by decide +kernel

private def box30325_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram9_left.bind (run row30325Orientation.signs 10 0x63717631312071b921b997a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_8_gram10_run0 : Option (Grid 12) := box30325_8_gram10_run0Rows.map Grid.ofRows
private theorem box30325_8_gram10_run0_eq : (box30325_8_gram9_left.bind (run row30325Orientation.signs 10 0x63717631312071b921b997a6b2a692a632a6a376)) = box30325_8_gram10_run0 := by decide +kernel

private theorem box30325_8_gram10_run : box30325_8_gram9_left.bind (run row30325Orientation.signs 10 0x63717631312071b921b997a6b2a692a632a6a376) = box30325_8_gram10_run0 :=
  box30325_8_gram10_run0_eq

def box30325_8_gram10 : Tree 12 := .close 10 0x63717631312071b921b997a6b2a692a632a6a376
private theorem box30325_8_gram10_checked : box30325_8_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box30325_8_gram10_run (by decide +kernel)

private def box30325_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram9_right.bind (run row30325Orientation.signs 9 0xb1737163b391312021b993a6b2a632a6a376))).map Grid.toRows)
private def box30325_8_gram11_run0 : Option (Grid 12) := box30325_8_gram11_run0Rows.map Grid.ofRows
private theorem box30325_8_gram11_run0_eq : (box30325_8_gram9_right.bind (run row30325Orientation.signs 9 0xb1737163b391312021b993a6b2a632a6a376)) = box30325_8_gram11_run0 := by decide +kernel

private theorem box30325_8_gram11_run : box30325_8_gram9_right.bind (run row30325Orientation.signs 9 0xb1737163b391312021b993a6b2a632a6a376) = box30325_8_gram11_run0 :=
  box30325_8_gram11_run0_eq

def box30325_8_gram11 : Tree 12 := .close 9 0xb1737163b391312021b993a6b2a632a6a376
private theorem box30325_8_gram11_checked : box30325_8_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box30325_8_gram11_run (by decide +kernel)

def box30325_8_gram9 : Tree 12 := .split 4 0x61a971a575baa1b9 6 10 (-44897307582731) box30325_8_gram10 box30325_8_gram11
private theorem box30325_8_gram9_checked : box30325_8_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box30325_8_gram9_run box30325_8_gram9_left_eq box30325_8_gram9_right_eq box30325_8_gram10_checked box30325_8_gram11_checked

def box30325_8_gram7 : Tree 12 := .split 3 0x615221b992a6 10 11 (71693881273668) box30325_8_gram8 box30325_8_gram9
private theorem box30325_8_gram7_checked : box30325_8_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_8_gram7_run box30325_8_gram7_left_eq box30325_8_gram7_right_eq box30325_8_gram8_checked box30325_8_gram9_checked

def box30325_8_gram3 : Tree 12 := .split 1 0xa1b5 6 10 (-67563580767369) box30325_8_gram4 box30325_8_gram7
private theorem box30325_8_gram3_checked : box30325_8_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box30325_8_gram3_run box30325_8_gram3_left_eq box30325_8_gram3_right_eq box30325_8_gram4_checked box30325_8_gram7_checked

private def box30325_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box30325_8_gram12_run0 : Option (Grid 12) := box30325_8_gram12_run0Rows.map Grid.ofRows
private theorem box30325_8_gram12_run0_eq : (box30325_8_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7)) = box30325_8_gram12_run0 := by decide +kernel

private theorem box30325_8_gram12_run : box30325_8_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7) = box30325_8_gram12_run0 :=
  box30325_8_gram12_run0_eq

private def box30325_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram12_run0 0 0 6 10 (-67563580767369) false).map Grid.toRows)
private def box30325_8_gram12_left : Option (Grid 12) := box30325_8_gram12_leftRows.map Grid.ofRows
private theorem box30325_8_gram12_left_eq : splitChild? row30325Orientation.signs box30325_8_gram12_run0 0 0 6 10 (-67563580767369) false = box30325_8_gram12_left := by decide +kernel

private def box30325_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram12_run0 0 0 6 10 (-67563580767369) true).map Grid.toRows)
private def box30325_8_gram12_right : Option (Grid 12) := box30325_8_gram12_rightRows.map Grid.ofRows
private theorem box30325_8_gram12_right_eq : splitChild? row30325Orientation.signs box30325_8_gram12_run0 0 0 6 10 (-67563580767369) true = box30325_8_gram12_right := by decide +kernel

private def box30325_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram12_left.bind (run row30325Orientation.signs 32 0x532121303120321031b953a832a8a3b753b793a693a2b391312075ba31b932a8a3b7a89698a293a2a862b3913120321031b921b975a692a6a8969376a2b59862312021b9a3b782b697a6b2a692a6ba86a862))).map Grid.toRows)
private def box30325_8_gram13_run0 : Option (Grid 12) := box30325_8_gram13_run0Rows.map Grid.ofRows
private theorem box30325_8_gram13_run0_eq : (box30325_8_gram12_left.bind (run row30325Orientation.signs 32 0x532121303120321031b953a832a8a3b753b793a693a2b391312075ba31b932a8a3b7a89698a293a2a862b3913120321031b921b975a692a6a8969376a2b59862312021b9a3b782b697a6b2a692a6ba86a862)) = box30325_8_gram13_run0 := by decide +kernel

private def box30325_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram13_run0.bind (run row30325Orientation.signs 9 0x532121303120321031b953a832a8a3b753b7))).map Grid.toRows)
private def box30325_8_gram13_run32 : Option (Grid 12) := box30325_8_gram13_run32Rows.map Grid.ofRows
private theorem box30325_8_gram13_run32_eq : (box30325_8_gram13_run0.bind (run row30325Orientation.signs 9 0x532121303120321031b953a832a8a3b753b7)) = box30325_8_gram13_run32 := by decide +kernel

private theorem box30325_8_gram13_run : box30325_8_gram12_left.bind (run row30325Orientation.signs 41 0x532121303120321031b953a832a8a3b753b793a693a2b391312075ba31b932a8a3b7a89698a293a2a862b3913120321031b921b975a692a6a8969376a2b59862312021b9a3b782b697a6b2a692a6ba86a862) = box30325_8_gram13_run32 :=
  run_from_eq row30325Orientation.signs 32 9 0x532121303120321031b953a832a8a3b753b793a693a2b391312075ba31b932a8a3b7a89698a293a2a862b3913120321031b921b975a692a6a8969376a2b59862312021b9a3b782b697a6b2a692a6ba86a862 box30325_8_gram13_run0_eq (box30325_8_gram13_run32_eq)

def box30325_8_gram13 : Tree 12 := .close 41 0x532121303120321031b953a832a8a3b753b793a693a2b391312075ba31b932a8a3b7a89698a293a2a862b3913120321031b921b975a692a6a8969376a2b59862312021b9a3b782b697a6b2a692a6ba86a862
private theorem box30325_8_gram13_checked : box30325_8_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box30325_8_gram13_run (by decide +kernel)

private def box30325_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram12_right.bind (run row30325Orientation.signs 1 0x7063))).map Grid.toRows)
private def box30325_8_gram14_run0 : Option (Grid 12) := box30325_8_gram14_run0Rows.map Grid.ofRows
private theorem box30325_8_gram14_run0_eq : (box30325_8_gram12_right.bind (run row30325Orientation.signs 1 0x7063)) = box30325_8_gram14_run0 := by decide +kernel

private theorem box30325_8_gram14_run : box30325_8_gram12_right.bind (run row30325Orientation.signs 1 0x7063) = box30325_8_gram14_run0 :=
  box30325_8_gram14_run0_eq

private def box30325_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram14_run0 0 0 10 11 (161973164625161) false).map Grid.toRows)
private def box30325_8_gram14_left : Option (Grid 12) := box30325_8_gram14_leftRows.map Grid.ofRows
private theorem box30325_8_gram14_left_eq : splitChild? row30325Orientation.signs box30325_8_gram14_run0 0 0 10 11 (161973164625161) false = box30325_8_gram14_left := by decide +kernel

private def box30325_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram14_run0 0 0 10 11 (161973164625161) true).map Grid.toRows)
private def box30325_8_gram14_right : Option (Grid 12) := box30325_8_gram14_rightRows.map Grid.ofRows
private theorem box30325_8_gram14_right_eq : splitChild? row30325Orientation.signs box30325_8_gram14_run0 0 0 10 11 (161973164625161) true = box30325_8_gram14_right := by decide +kernel

private def box30325_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram14_left.bind (run row30325Orientation.signs 1 0x75ba))).map Grid.toRows)
private def box30325_8_gram15_run0 : Option (Grid 12) := box30325_8_gram15_run0Rows.map Grid.ofRows
private theorem box30325_8_gram15_run0_eq : (box30325_8_gram14_left.bind (run row30325Orientation.signs 1 0x75ba)) = box30325_8_gram15_run0 := by decide +kernel

private theorem box30325_8_gram15_run : box30325_8_gram14_left.bind (run row30325Orientation.signs 1 0x75ba) = box30325_8_gram15_run0 :=
  box30325_8_gram15_run0_eq

private def box30325_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram15_run0 0 0 6 10 (-44897307582731) false).map Grid.toRows)
private def box30325_8_gram15_left : Option (Grid 12) := box30325_8_gram15_leftRows.map Grid.ofRows
private theorem box30325_8_gram15_left_eq : splitChild? row30325Orientation.signs box30325_8_gram15_run0 0 0 6 10 (-44897307582731) false = box30325_8_gram15_left := by decide +kernel

private def box30325_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram15_run0 0 0 6 10 (-44897307582731) true).map Grid.toRows)
private def box30325_8_gram15_right : Option (Grid 12) := box30325_8_gram15_rightRows.map Grid.ofRows
private theorem box30325_8_gram15_right_eq : splitChild? row30325Orientation.signs box30325_8_gram15_run0 0 0 6 10 (-44897307582731) true = box30325_8_gram15_right := by decide +kernel

private def box30325_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram15_left.bind (run row30325Orientation.signs 18 0xb197b1a571a5a163716361527130312031b921b993a797a693a6b2a692a632a6a37665a2))).map Grid.toRows)
private def box30325_8_gram16_run0 : Option (Grid 12) := box30325_8_gram16_run0Rows.map Grid.ofRows
private theorem box30325_8_gram16_run0_eq : (box30325_8_gram15_left.bind (run row30325Orientation.signs 18 0xb197b1a571a5a163716361527130312031b921b993a797a693a6b2a692a632a6a37665a2)) = box30325_8_gram16_run0 := by decide +kernel

private theorem box30325_8_gram16_run : box30325_8_gram15_left.bind (run row30325Orientation.signs 18 0xb197b1a571a5a163716361527130312031b921b993a797a693a6b2a692a632a6a37665a2) = box30325_8_gram16_run0 :=
  box30325_8_gram16_run0_eq

def box30325_8_gram16 : Tree 12 := .close 18 0xb197b1a571a5a163716361527130312031b921b993a797a693a6b2a692a632a6a37665a2
private theorem box30325_8_gram16_checked : box30325_8_gram16.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box30325_8_gram16_run (by decide +kernel)

private def box30325_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram15_right.bind (run row30325Orientation.signs 11 0x63a9a3b793b1b391312021b993a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_8_gram17_run0 : Option (Grid 12) := box30325_8_gram17_run0Rows.map Grid.ofRows
private theorem box30325_8_gram17_run0_eq : (box30325_8_gram15_right.bind (run row30325Orientation.signs 11 0x63a9a3b793b1b391312021b993a6b2a692a632a6a376)) = box30325_8_gram17_run0 := by decide +kernel

private theorem box30325_8_gram17_run : box30325_8_gram15_right.bind (run row30325Orientation.signs 11 0x63a9a3b793b1b391312021b993a6b2a692a632a6a376) = box30325_8_gram17_run0 :=
  box30325_8_gram17_run0_eq

def box30325_8_gram17 : Tree 12 := .close 11 0x63a9a3b793b1b391312021b993a6b2a692a632a6a376
private theorem box30325_8_gram17_checked : box30325_8_gram17.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box30325_8_gram17_run (by decide +kernel)

def box30325_8_gram15 : Tree 12 := .split 1 0x75ba 6 10 (-44897307582731) box30325_8_gram16 box30325_8_gram17
private theorem box30325_8_gram15_checked : box30325_8_gram15.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box30325_8_gram15_run box30325_8_gram15_left_eq box30325_8_gram15_right_eq box30325_8_gram16_checked box30325_8_gram17_checked

private theorem box30325_8_gram18_run : box30325_8_gram14_right.bind (run row30325Orientation.signs 0 0x0) = box30325_8_gram14_right :=
  run_from_zero row30325Orientation.signs 0 box30325_8_gram14_right

private def box30325_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram14_right 0 0 6 10 (-44897307582731) false).map Grid.toRows)
private def box30325_8_gram18_left : Option (Grid 12) := box30325_8_gram18_leftRows.map Grid.ofRows
private theorem box30325_8_gram18_left_eq : splitChild? row30325Orientation.signs box30325_8_gram14_right 0 0 6 10 (-44897307582731) false = box30325_8_gram18_left := by decide +kernel

private def box30325_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_8_gram14_right 0 0 6 10 (-44897307582731) true).map Grid.toRows)
private def box30325_8_gram18_right : Option (Grid 12) := box30325_8_gram18_rightRows.map Grid.ofRows
private theorem box30325_8_gram18_right_eq : splitChild? row30325Orientation.signs box30325_8_gram14_right 0 0 6 10 (-44897307582731) true = box30325_8_gram18_right := by decide +kernel

private def box30325_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram18_left.bind (run row30325Orientation.signs 1 0xb0a6))).map Grid.toRows)
private def box30325_8_gram19_run0 : Option (Grid 12) := box30325_8_gram19_run0Rows.map Grid.ofRows
private theorem box30325_8_gram19_run0_eq : (box30325_8_gram18_left.bind (run row30325Orientation.signs 1 0xb0a6)) = box30325_8_gram19_run0 := by decide +kernel

private theorem box30325_8_gram19_run : box30325_8_gram18_left.bind (run row30325Orientation.signs 1 0xb0a6) = box30325_8_gram19_run0 :=
  box30325_8_gram19_run0_eq

def box30325_8_gram19 : Tree 12 := .close 1 0xb0a6
private theorem box30325_8_gram19_checked : box30325_8_gram19.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box30325_8_gram19_run (by decide +kernel)

private def box30325_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_8_gram18_right.bind (run row30325Orientation.signs 12 0x932121303120321031b921b9b3a7b9a693a692a632a6a376))).map Grid.toRows)
private def box30325_8_gram20_run0 : Option (Grid 12) := box30325_8_gram20_run0Rows.map Grid.ofRows
private theorem box30325_8_gram20_run0_eq : (box30325_8_gram18_right.bind (run row30325Orientation.signs 12 0x932121303120321031b921b9b3a7b9a693a692a632a6a376)) = box30325_8_gram20_run0 := by decide +kernel

private theorem box30325_8_gram20_run : box30325_8_gram18_right.bind (run row30325Orientation.signs 12 0x932121303120321031b921b9b3a7b9a693a692a632a6a376) = box30325_8_gram20_run0 :=
  box30325_8_gram20_run0_eq

def box30325_8_gram20 : Tree 12 := .close 12 0x932121303120321031b921b9b3a7b9a693a692a632a6a376
private theorem box30325_8_gram20_checked : box30325_8_gram20.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box30325_8_gram20_run (by decide +kernel)

def box30325_8_gram18 : Tree 12 := .split 0 0x0 6 10 (-44897307582731) box30325_8_gram19 box30325_8_gram20
private theorem box30325_8_gram18_checked : box30325_8_gram18.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box30325_8_gram18_run box30325_8_gram18_left_eq box30325_8_gram18_right_eq box30325_8_gram19_checked box30325_8_gram20_checked

def box30325_8_gram14 : Tree 12 := .split 1 0x7063 10 11 (161973164625161) box30325_8_gram15 box30325_8_gram18
private theorem box30325_8_gram14_checked : box30325_8_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box30325_8_gram14_run box30325_8_gram14_left_eq box30325_8_gram14_right_eq box30325_8_gram15_checked box30325_8_gram18_checked

def box30325_8_gram12 : Tree 12 := .split 1 0xb3a7 6 10 (-67563580767369) box30325_8_gram13 box30325_8_gram14
private theorem box30325_8_gram12_checked : box30325_8_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30325_8_gram12_run box30325_8_gram12_left_eq box30325_8_gram12_right_eq box30325_8_gram13_checked box30325_8_gram14_checked

def box30325_8_gram2 : Tree 12 := .split 0 0x0 10 11 (116833522949415) box30325_8_gram3 box30325_8_gram12
private theorem box30325_8_gram2_checked : box30325_8_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_8_gram2_run box30325_8_gram2_left_eq box30325_8_gram2_right_eq box30325_8_gram3_checked box30325_8_gram12_checked

def box30325_8_gram0 : Tree 12 := .split 3 0xb37691b46582 6 10 (-112896127136645) box30325_8_gram1 box30325_8_gram2
private theorem box30325_8_gram0_checked : box30325_8_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_8_start = true :=
  Tree.checkToFrom_split_eq box30325_8_gram0_run box30325_8_gram0_left_eq box30325_8_gram0_right_eq box30325_8_gram1_checked box30325_8_gram2_checked

def box30325_8 : CoherenceTree 12 := .box box30325_8_gram0

theorem box30325_8_checked : box30325_8.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30325_8_gram0)
    box30325_8_start_eq box30325_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
