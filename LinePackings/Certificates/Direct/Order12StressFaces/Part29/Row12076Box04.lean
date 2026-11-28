module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12076_4_start : Option (Grid 12) := box12076_4_startRows.map Grid.ofRows
private theorem box12076_4_start_eq : (some (angleStart row12076Pattern row12076Cuts (205265626766245, 205635062673177))) = box12076_4_start := by decide +kernel

private def box12076_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_start.bind (run row12076Orientation.signs 10 0x61302130a3b7b3a7906260323260a3b760327263))).map Grid.toRows)
private def box12076_4_gram0_run0 : Option (Grid 12) := box12076_4_gram0_run0Rows.map Grid.ofRows
private theorem box12076_4_gram0_run0_eq : (box12076_4_start.bind (run row12076Orientation.signs 10 0x61302130a3b7b3a7906260323260a3b760327263)) = box12076_4_gram0_run0 := by decide +kernel

private theorem box12076_4_gram0_run : box12076_4_start.bind (run row12076Orientation.signs 10 0x61302130a3b7b3a7906260323260a3b760327263) = box12076_4_gram0_run0 :=
  box12076_4_gram0_run0_eq

private def box12076_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram0_run0 0 0 6 10 (-111770001300544) false).map Grid.toRows)
private def box12076_4_gram0_left : Option (Grid 12) := box12076_4_gram0_leftRows.map Grid.ofRows
private theorem box12076_4_gram0_left_eq : splitChild? row12076Orientation.signs box12076_4_gram0_run0 0 0 6 10 (-111770001300544) false = box12076_4_gram0_left := by decide +kernel

private def box12076_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram0_run0 0 0 6 10 (-111770001300544) true).map Grid.toRows)
private def box12076_4_gram0_right : Option (Grid 12) := box12076_4_gram0_rightRows.map Grid.ofRows
private theorem box12076_4_gram0_right_eq : splitChild? row12076Orientation.signs box12076_4_gram0_run0 0 0 6 10 (-111770001300544) true = box12076_4_gram0_right := by decide +kernel

private def box12076_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba))).map Grid.toRows)
private def box12076_4_gram1_run0 : Option (Grid 12) := box12076_4_gram1_run0Rows.map Grid.ofRows
private theorem box12076_4_gram1_run0_eq : (box12076_4_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba)) = box12076_4_gram1_run0 := by decide +kernel

private theorem box12076_4_gram1_run : box12076_4_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba) = box12076_4_gram1_run0 :=
  box12076_4_gram1_run0_eq

def box12076_4_gram1 : Tree 12 := .close 6 0xa67376baa6b776baa6b776ba
private theorem box12076_4_gram1_checked : box12076_4_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram1_run (by decide +kernel)

private theorem box12076_4_gram2_run : box12076_4_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_4_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_4_gram0_right

private def box12076_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram0_right 0 0 8 10 (-103692110081250) false).map Grid.toRows)
private def box12076_4_gram2_left : Option (Grid 12) := box12076_4_gram2_leftRows.map Grid.ofRows
private theorem box12076_4_gram2_left_eq : splitChild? row12076Orientation.signs box12076_4_gram0_right 0 0 8 10 (-103692110081250) false = box12076_4_gram2_left := by decide +kernel

private def box12076_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram0_right 0 0 8 10 (-103692110081250) true).map Grid.toRows)
private def box12076_4_gram2_right : Option (Grid 12) := box12076_4_gram2_rightRows.map Grid.ofRows
private theorem box12076_4_gram2_right_eq : splitChild? row12076Orientation.signs box12076_4_gram0_right 0 0 8 10 (-103692110081250) true = box12076_4_gram2_right := by decide +kernel

private theorem box12076_4_gram3_run : box12076_4_gram2_left.bind (run row12076Orientation.signs 0 0x0) = box12076_4_gram2_left :=
  run_from_zero row12076Orientation.signs 0 box12076_4_gram2_left

private def box12076_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram2_left 0 0 6 10 (-64837470614227) false).map Grid.toRows)
private def box12076_4_gram3_left : Option (Grid 12) := box12076_4_gram3_leftRows.map Grid.ofRows
private theorem box12076_4_gram3_left_eq : splitChild? row12076Orientation.signs box12076_4_gram2_left 0 0 6 10 (-64837470614227) false = box12076_4_gram3_left := by decide +kernel

private def box12076_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram2_left 0 0 6 10 (-64837470614227) true).map Grid.toRows)
private def box12076_4_gram3_right : Option (Grid 12) := box12076_4_gram3_rightRows.map Grid.ofRows
private theorem box12076_4_gram3_right_eq : splitChild? row12076Orientation.signs box12076_4_gram2_left 0 0 6 10 (-64837470614227) true = box12076_4_gram3_right := by decide +kernel

private def box12076_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_4_gram4_run0 : Option (Grid 12) := box12076_4_gram4_run0Rows.map Grid.ofRows
private theorem box12076_4_gram4_run0_eq : (box12076_4_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386)) = box12076_4_gram4_run0 := by decide +kernel

private theorem box12076_4_gram4_run : box12076_4_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386) = box12076_4_gram4_run0 :=
  box12076_4_gram4_run0_eq

def box12076_4_gram4 : Tree 12 := .close 4 0x63baa3b7b3a7a386
private theorem box12076_4_gram4_checked : box12076_4_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram4_run (by decide +kernel)

private def box12076_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram3_right.bind (run row12076Orientation.signs 2 0x76baa896))).map Grid.toRows)
private def box12076_4_gram5_run0 : Option (Grid 12) := box12076_4_gram5_run0Rows.map Grid.ofRows
private theorem box12076_4_gram5_run0_eq : (box12076_4_gram3_right.bind (run row12076Orientation.signs 2 0x76baa896)) = box12076_4_gram5_run0 := by decide +kernel

private theorem box12076_4_gram5_run : box12076_4_gram3_right.bind (run row12076Orientation.signs 2 0x76baa896) = box12076_4_gram5_run0 :=
  box12076_4_gram5_run0_eq

private def box12076_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram5_run0 0 0 8 10 (-139278035364633) false).map Grid.toRows)
private def box12076_4_gram5_left : Option (Grid 12) := box12076_4_gram5_leftRows.map Grid.ofRows
private theorem box12076_4_gram5_left_eq : splitChild? row12076Orientation.signs box12076_4_gram5_run0 0 0 8 10 (-139278035364633) false = box12076_4_gram5_left := by decide +kernel

private def box12076_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram5_run0 0 0 8 10 (-139278035364633) true).map Grid.toRows)
private def box12076_4_gram5_right : Option (Grid 12) := box12076_4_gram5_rightRows.map Grid.ofRows
private theorem box12076_4_gram5_right_eq : splitChild? row12076Orientation.signs box12076_4_gram5_run0 0 0 8 10 (-139278035364633) true = box12076_4_gram5_right := by decide +kernel

private def box12076_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram5_left.bind (run row12076Orientation.signs 21 0x4320421042a772a632a6a285728587a376a375a3a683403143bab4a863a853a8a3b7b3a782a6a38682a5))).map Grid.toRows)
private def box12076_4_gram6_run0 : Option (Grid 12) := box12076_4_gram6_run0Rows.map Grid.ofRows
private theorem box12076_4_gram6_run0_eq : (box12076_4_gram5_left.bind (run row12076Orientation.signs 21 0x4320421042a772a632a6a285728587a376a375a3a683403143bab4a863a853a8a3b7b3a782a6a38682a5)) = box12076_4_gram6_run0 := by decide +kernel

private theorem box12076_4_gram6_run : box12076_4_gram5_left.bind (run row12076Orientation.signs 21 0x4320421042a772a632a6a285728587a376a375a3a683403143bab4a863a853a8a3b7b3a782a6a38682a5) = box12076_4_gram6_run0 :=
  box12076_4_gram6_run0_eq

def box12076_4_gram6 : Tree 12 := .close 21 0x4320421042a772a632a6a285728587a376a375a3a683403143bab4a863a853a8a3b7b3a782a6a38682a5
private theorem box12076_4_gram6_checked : box12076_4_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram6_run (by decide +kernel)

private theorem box12076_4_gram7_run : box12076_4_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_4_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_4_gram5_right

private def box12076_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram5_right 0 0 6 10 (-41371205271069) false).map Grid.toRows)
private def box12076_4_gram7_left : Option (Grid 12) := box12076_4_gram7_leftRows.map Grid.ofRows
private theorem box12076_4_gram7_left_eq : splitChild? row12076Orientation.signs box12076_4_gram5_right 0 0 6 10 (-41371205271069) false = box12076_4_gram7_left := by decide +kernel

private def box12076_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram5_right 0 0 6 10 (-41371205271069) true).map Grid.toRows)
private def box12076_4_gram7_right : Option (Grid 12) := box12076_4_gram7_rightRows.map Grid.ofRows
private theorem box12076_4_gram7_right_eq : splitChild? row12076Orientation.signs box12076_4_gram5_right 0 0 6 10 (-41371205271069) true = box12076_4_gram7_right := by decide +kernel

private def box12076_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram7_left.bind (run row12076Orientation.signs 6 0x63a7a386a376a67376baa386))).map Grid.toRows)
private def box12076_4_gram8_run0 : Option (Grid 12) := box12076_4_gram8_run0Rows.map Grid.ofRows
private theorem box12076_4_gram8_run0_eq : (box12076_4_gram7_left.bind (run row12076Orientation.signs 6 0x63a7a386a376a67376baa386)) = box12076_4_gram8_run0 := by decide +kernel

private theorem box12076_4_gram8_run : box12076_4_gram7_left.bind (run row12076Orientation.signs 6 0x63a7a386a376a67376baa386) = box12076_4_gram8_run0 :=
  box12076_4_gram8_run0_eq

def box12076_4_gram8 : Tree 12 := .close 6 0x63a7a386a376a67376baa386
private theorem box12076_4_gram8_checked : box12076_4_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram8_run (by decide +kernel)

private def box12076_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram7_right.bind (run row12076Orientation.signs 4 0xa37697a476baa986))).map Grid.toRows)
private def box12076_4_gram9_run0 : Option (Grid 12) := box12076_4_gram9_run0Rows.map Grid.ofRows
private theorem box12076_4_gram9_run0_eq : (box12076_4_gram7_right.bind (run row12076Orientation.signs 4 0xa37697a476baa986)) = box12076_4_gram9_run0 := by decide +kernel

private theorem box12076_4_gram9_run : box12076_4_gram7_right.bind (run row12076Orientation.signs 4 0xa37697a476baa986) = box12076_4_gram9_run0 :=
  box12076_4_gram9_run0_eq

private def box12076_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram9_run0 0 0 8 10 (-121485072722942) false).map Grid.toRows)
private def box12076_4_gram9_left : Option (Grid 12) := box12076_4_gram9_leftRows.map Grid.ofRows
private theorem box12076_4_gram9_left_eq : splitChild? row12076Orientation.signs box12076_4_gram9_run0 0 0 8 10 (-121485072722942) false = box12076_4_gram9_left := by decide +kernel

private def box12076_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram9_run0 0 0 8 10 (-121485072722942) true).map Grid.toRows)
private def box12076_4_gram9_right : Option (Grid 12) := box12076_4_gram9_rightRows.map Grid.ofRows
private theorem box12076_4_gram9_right_eq : splitChild? row12076Orientation.signs box12076_4_gram9_run0 0 0 8 10 (-121485072722942) true = box12076_4_gram9_right := by decide +kernel

private def box12076_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram9_left.bind (run row12076Orientation.signs 11 0x21a661a4a19491a2a192213032a6a28564a982a6a986))).map Grid.toRows)
private def box12076_4_gram10_run0 : Option (Grid 12) := box12076_4_gram10_run0Rows.map Grid.ofRows
private theorem box12076_4_gram10_run0_eq : (box12076_4_gram9_left.bind (run row12076Orientation.signs 11 0x21a661a4a19491a2a192213032a6a28564a982a6a986)) = box12076_4_gram10_run0 := by decide +kernel

private theorem box12076_4_gram10_run : box12076_4_gram9_left.bind (run row12076Orientation.signs 11 0x21a661a4a19491a2a192213032a6a28564a982a6a986) = box12076_4_gram10_run0 :=
  box12076_4_gram10_run0_eq

def box12076_4_gram10 : Tree 12 := .close 11 0x21a661a4a19491a2a192213032a6a28564a982a6a986
private theorem box12076_4_gram10_checked : box12076_4_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram10_run (by decide +kernel)

private def box12076_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram9_right.bind (run row12076Orientation.signs 7 0x729575a8437687ba64a997a6a986))).map Grid.toRows)
private def box12076_4_gram11_run0 : Option (Grid 12) := box12076_4_gram11_run0Rows.map Grid.ofRows
private theorem box12076_4_gram11_run0_eq : (box12076_4_gram9_right.bind (run row12076Orientation.signs 7 0x729575a8437687ba64a997a6a986)) = box12076_4_gram11_run0 := by decide +kernel

private theorem box12076_4_gram11_run : box12076_4_gram9_right.bind (run row12076Orientation.signs 7 0x729575a8437687ba64a997a6a986) = box12076_4_gram11_run0 :=
  box12076_4_gram11_run0_eq

private def box12076_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram11_run0 0 0 6 10 (-29638072599490) false).map Grid.toRows)
private def box12076_4_gram11_left : Option (Grid 12) := box12076_4_gram11_leftRows.map Grid.ofRows
private theorem box12076_4_gram11_left_eq : splitChild? row12076Orientation.signs box12076_4_gram11_run0 0 0 6 10 (-29638072599490) false = box12076_4_gram11_left := by decide +kernel

private def box12076_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram11_run0 0 0 6 10 (-29638072599490) true).map Grid.toRows)
private def box12076_4_gram11_right : Option (Grid 12) := box12076_4_gram11_rightRows.map Grid.ofRows
private theorem box12076_4_gram11_right_eq : splitChild? row12076Orientation.signs box12076_4_gram11_run0 0 0 6 10 (-29638072599490) true = box12076_4_gram11_right := by decide +kernel

private def box12076_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram11_left.bind (run row12076Orientation.signs 14 0x3210219797a692a672a632a6a376a285978387ba76bab8a693a682a6))).map Grid.toRows)
private def box12076_4_gram12_run0 : Option (Grid 12) := box12076_4_gram12_run0Rows.map Grid.ofRows
private theorem box12076_4_gram12_run0_eq : (box12076_4_gram11_left.bind (run row12076Orientation.signs 14 0x3210219797a692a672a632a6a376a285978387ba76bab8a693a682a6)) = box12076_4_gram12_run0 := by decide +kernel

private theorem box12076_4_gram12_run : box12076_4_gram11_left.bind (run row12076Orientation.signs 14 0x3210219797a692a672a632a6a376a285978387ba76bab8a693a682a6) = box12076_4_gram12_run0 :=
  box12076_4_gram12_run0_eq

def box12076_4_gram12 : Tree 12 := .close 14 0x3210219797a692a672a632a6a376a285978387ba76bab8a693a682a6
private theorem box12076_4_gram12_checked : box12076_4_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram12_run (by decide +kernel)

private def box12076_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram11_right.bind (run row12076Orientation.signs 24 0x2041423140312130431032104297219797a643a692a672a632a64296a376a2854031431076ba64a943a682a6a9864031))).map Grid.toRows)
private def box12076_4_gram13_run0 : Option (Grid 12) := box12076_4_gram13_run0Rows.map Grid.ofRows
private theorem box12076_4_gram13_run0_eq : (box12076_4_gram11_right.bind (run row12076Orientation.signs 24 0x2041423140312130431032104297219797a643a692a672a632a64296a376a2854031431076ba64a943a682a6a9864031)) = box12076_4_gram13_run0 := by decide +kernel

private theorem box12076_4_gram13_run : box12076_4_gram11_right.bind (run row12076Orientation.signs 24 0x2041423140312130431032104297219797a643a692a672a632a64296a376a2854031431076ba64a943a682a6a9864031) = box12076_4_gram13_run0 :=
  box12076_4_gram13_run0_eq

def box12076_4_gram13 : Tree 12 := .close 24 0x2041423140312130431032104297219797a643a692a672a632a64296a376a2854031431076ba64a943a682a6a9864031
private theorem box12076_4_gram13_checked : box12076_4_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box12076_4_gram13_run (by decide +kernel)

def box12076_4_gram11 : Tree 12 := .split 7 0x729575a8437687ba64a997a6a986 6 10 (-29638072599490) box12076_4_gram12 box12076_4_gram13
private theorem box12076_4_gram11_checked : box12076_4_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram11_run box12076_4_gram11_left_eq box12076_4_gram11_right_eq box12076_4_gram12_checked box12076_4_gram13_checked

def box12076_4_gram9 : Tree 12 := .split 4 0xa37697a476baa986 8 10 (-121485072722942) box12076_4_gram10 box12076_4_gram11
private theorem box12076_4_gram9_checked : box12076_4_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram9_run box12076_4_gram9_left_eq box12076_4_gram9_right_eq box12076_4_gram10_checked box12076_4_gram11_checked

def box12076_4_gram7 : Tree 12 := .split 0 0x0 6 10 (-41371205271069) box12076_4_gram8 box12076_4_gram9
private theorem box12076_4_gram7_checked : box12076_4_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram7_run box12076_4_gram7_left_eq box12076_4_gram7_right_eq box12076_4_gram8_checked box12076_4_gram9_checked

def box12076_4_gram5 : Tree 12 := .split 2 0x76baa896 8 10 (-139278035364633) box12076_4_gram6 box12076_4_gram7
private theorem box12076_4_gram5_checked : box12076_4_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram5_run box12076_4_gram5_left_eq box12076_4_gram5_right_eq box12076_4_gram6_checked box12076_4_gram7_checked

def box12076_4_gram3 : Tree 12 := .split 0 0x0 6 10 (-64837470614227) box12076_4_gram4 box12076_4_gram5
private theorem box12076_4_gram3_checked : box12076_4_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_4_gram3_run box12076_4_gram3_left_eq box12076_4_gram3_right_eq box12076_4_gram4_checked box12076_4_gram5_checked

private theorem box12076_4_gram14_run : box12076_4_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_4_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_4_gram2_right

private def box12076_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram2_right 0 0 6 10 (-64837470614227) false).map Grid.toRows)
private def box12076_4_gram14_left : Option (Grid 12) := box12076_4_gram14_leftRows.map Grid.ofRows
private theorem box12076_4_gram14_left_eq : splitChild? row12076Orientation.signs box12076_4_gram2_right 0 0 6 10 (-64837470614227) false = box12076_4_gram14_left := by decide +kernel

private def box12076_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram2_right 0 0 6 10 (-64837470614227) true).map Grid.toRows)
private def box12076_4_gram14_right : Option (Grid 12) := box12076_4_gram14_rightRows.map Grid.ofRows
private theorem box12076_4_gram14_right_eq : splitChild? row12076Orientation.signs box12076_4_gram2_right 0 0 6 10 (-64837470614227) true = box12076_4_gram14_right := by decide +kernel

private def box12076_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram14_left.bind (run row12076Orientation.signs 4 0xb063a376437676ba))).map Grid.toRows)
private def box12076_4_gram15_run0 : Option (Grid 12) := box12076_4_gram15_run0Rows.map Grid.ofRows
private theorem box12076_4_gram15_run0_eq : (box12076_4_gram14_left.bind (run row12076Orientation.signs 4 0xb063a376437676ba)) = box12076_4_gram15_run0 := by decide +kernel

private theorem box12076_4_gram15_run : box12076_4_gram14_left.bind (run row12076Orientation.signs 4 0xb063a376437676ba) = box12076_4_gram15_run0 :=
  box12076_4_gram15_run0_eq

private def box12076_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram15_run0 0 0 8 10 (-60798525004580) false).map Grid.toRows)
private def box12076_4_gram15_left : Option (Grid 12) := box12076_4_gram15_leftRows.map Grid.ofRows
private theorem box12076_4_gram15_left_eq : splitChild? row12076Orientation.signs box12076_4_gram15_run0 0 0 8 10 (-60798525004580) false = box12076_4_gram15_left := by decide +kernel

private def box12076_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram15_run0 0 0 8 10 (-60798525004580) true).map Grid.toRows)
private def box12076_4_gram15_right : Option (Grid 12) := box12076_4_gram15_rightRows.map Grid.ofRows
private theorem box12076_4_gram15_right_eq : splitChild? row12076Orientation.signs box12076_4_gram15_run0 0 0 8 10 (-60798525004580) true = box12076_4_gram15_right := by decide +kernel

private def box12076_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram15_left.bind (run row12076Orientation.signs 4 0x4031431087ba4031))).map Grid.toRows)
private def box12076_4_gram16_run0 : Option (Grid 12) := box12076_4_gram16_run0Rows.map Grid.ofRows
private theorem box12076_4_gram16_run0_eq : (box12076_4_gram15_left.bind (run row12076Orientation.signs 4 0x4031431087ba4031)) = box12076_4_gram16_run0 := by decide +kernel

private theorem box12076_4_gram16_run : box12076_4_gram15_left.bind (run row12076Orientation.signs 4 0x4031431087ba4031) = box12076_4_gram16_run0 :=
  box12076_4_gram16_run0_eq

private def box12076_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram16_run0 0 0 6 10 (-88303735957386) false).map Grid.toRows)
private def box12076_4_gram16_left : Option (Grid 12) := box12076_4_gram16_leftRows.map Grid.ofRows
private theorem box12076_4_gram16_left_eq : splitChild? row12076Orientation.signs box12076_4_gram16_run0 0 0 6 10 (-88303735957386) false = box12076_4_gram16_left := by decide +kernel

private def box12076_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram16_run0 0 0 6 10 (-88303735957386) true).map Grid.toRows)
private def box12076_4_gram16_right : Option (Grid 12) := box12076_4_gram16_rightRows.map Grid.ofRows
private theorem box12076_4_gram16_right_eq : splitChild? row12076Orientation.signs box12076_4_gram16_run0 0 0 6 10 (-88303735957386) true = box12076_4_gram16_right := by decide +kernel

private def box12076_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram16_left.bind (run row12076Orientation.signs 21 0x907690a4607490a39783a073a9638763a0637063603276ba93b863a8a3b7b3a7b9a6b3a693a6a986a386))).map Grid.toRows)
private def box12076_4_gram17_run0 : Option (Grid 12) := box12076_4_gram17_run0Rows.map Grid.ofRows
private theorem box12076_4_gram17_run0_eq : (box12076_4_gram16_left.bind (run row12076Orientation.signs 21 0x907690a4607490a39783a073a9638763a0637063603276ba93b863a8a3b7b3a7b9a6b3a693a6a986a386)) = box12076_4_gram17_run0 := by decide +kernel

private theorem box12076_4_gram17_run : box12076_4_gram16_left.bind (run row12076Orientation.signs 21 0x907690a4607490a39783a073a9638763a0637063603276ba93b863a8a3b7b3a7b9a6b3a693a6a986a386) = box12076_4_gram17_run0 :=
  box12076_4_gram17_run0_eq

def box12076_4_gram17 : Tree 12 := .close 21 0x907690a4607490a39783a073a9638763a0637063603276ba93b863a8a3b7b3a7b9a6b3a693a6a986a386
private theorem box12076_4_gram17_checked : box12076_4_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram17_run (by decide +kernel)

private def box12076_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram16_right.bind (run row12076Orientation.signs 25 0x61a761977196a1946194917497839172617221303210219797a687a672a672959783756376ba53a897b6b9a693a6a986a376))).map Grid.toRows)
private def box12076_4_gram18_run0 : Option (Grid 12) := box12076_4_gram18_run0Rows.map Grid.ofRows
private theorem box12076_4_gram18_run0_eq : (box12076_4_gram16_right.bind (run row12076Orientation.signs 25 0x61a761977196a1946194917497839172617221303210219797a687a672a672959783756376ba53a897b6b9a693a6a986a376)) = box12076_4_gram18_run0 := by decide +kernel

private theorem box12076_4_gram18_run : box12076_4_gram16_right.bind (run row12076Orientation.signs 25 0x61a761977196a1946194917497839172617221303210219797a687a672a672959783756376ba53a897b6b9a693a6a986a376) = box12076_4_gram18_run0 :=
  box12076_4_gram18_run0_eq

def box12076_4_gram18 : Tree 12 := .close 25 0x61a761977196a1946194917497839172617221303210219797a687a672a672959783756376ba53a897b6b9a693a6a986a376
private theorem box12076_4_gram18_checked : box12076_4_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box12076_4_gram18_run (by decide +kernel)

def box12076_4_gram16 : Tree 12 := .split 4 0x4031431087ba4031 6 10 (-88303735957386) box12076_4_gram17 box12076_4_gram18
private theorem box12076_4_gram16_checked : box12076_4_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box12076_4_gram16_run box12076_4_gram16_left_eq box12076_4_gram16_right_eq box12076_4_gram17_checked box12076_4_gram18_checked

private def box12076_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram15_right.bind (run row12076Orientation.signs 15 0xb085908550924031431075a890a4a0744031431087baa986a08587a34031))).map Grid.toRows)
private def box12076_4_gram19_run0 : Option (Grid 12) := box12076_4_gram19_run0Rows.map Grid.ofRows
private theorem box12076_4_gram19_run0_eq : (box12076_4_gram15_right.bind (run row12076Orientation.signs 15 0xb085908550924031431075a890a4a0744031431087baa986a08587a34031)) = box12076_4_gram19_run0 := by decide +kernel

private theorem box12076_4_gram19_run : box12076_4_gram15_right.bind (run row12076Orientation.signs 15 0xb085908550924031431075a890a4a0744031431087baa986a08587a34031) = box12076_4_gram19_run0 :=
  box12076_4_gram19_run0_eq

private def box12076_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram19_run0 0 0 6 10 (-88303735957386) false).map Grid.toRows)
private def box12076_4_gram19_left : Option (Grid 12) := box12076_4_gram19_leftRows.map Grid.ofRows
private theorem box12076_4_gram19_left_eq : splitChild? row12076Orientation.signs box12076_4_gram19_run0 0 0 6 10 (-88303735957386) false = box12076_4_gram19_left := by decide +kernel

private def box12076_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram19_run0 0 0 6 10 (-88303735957386) true).map Grid.toRows)
private def box12076_4_gram19_right : Option (Grid 12) := box12076_4_gram19_rightRows.map Grid.ofRows
private theorem box12076_4_gram19_right_eq : splitChild? row12076Orientation.signs box12076_4_gram19_run0 0 0 6 10 (-88303735957386) true = box12076_4_gram19_right := by decide +kernel

private def box12076_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram19_left.bind (run row12076Orientation.signs 27 0x6120609861a7219790b697a672a67295b095609591a461a490a4a19460749783917276ba64a965a897b6b9a697a693a672a6a986a376))).map Grid.toRows)
private def box12076_4_gram20_run0 : Option (Grid 12) := box12076_4_gram20_run0Rows.map Grid.ofRows
private theorem box12076_4_gram20_run0_eq : (box12076_4_gram19_left.bind (run row12076Orientation.signs 27 0x6120609861a7219790b697a672a67295b095609591a461a490a4a19460749783917276ba64a965a897b6b9a697a693a672a6a986a376)) = box12076_4_gram20_run0 := by decide +kernel

private theorem box12076_4_gram20_run : box12076_4_gram19_left.bind (run row12076Orientation.signs 27 0x6120609861a7219790b697a672a67295b095609591a461a490a4a19460749783917276ba64a965a897b6b9a697a693a672a6a986a376) = box12076_4_gram20_run0 :=
  box12076_4_gram20_run0_eq

def box12076_4_gram20 : Tree 12 := .close 27 0x6120609861a7219790b697a672a67295b095609591a461a490a4a19460749783917276ba64a965a897b6b9a697a693a672a6a986a376
private theorem box12076_4_gram20_checked : box12076_4_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram20_run (by decide +kernel)

private def box12076_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram19_right.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986))).map Grid.toRows)
private def box12076_4_gram21_run0 : Option (Grid 12) := box12076_4_gram21_run0Rows.map Grid.ofRows
private theorem box12076_4_gram21_run0_eq : (box12076_4_gram19_right.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986)) = box12076_4_gram21_run0 := by decide +kernel

private theorem box12076_4_gram21_run : box12076_4_gram19_right.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986) = box12076_4_gram21_run0 :=
  box12076_4_gram21_run0_eq

def box12076_4_gram21 : Tree 12 := .close 6 0x304143a6a37676ba64a9a986
private theorem box12076_4_gram21_checked : box12076_4_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box12076_4_gram21_run (by decide +kernel)

def box12076_4_gram19 : Tree 12 := .split 15 0xb085908550924031431075a890a4a0744031431087baa986a08587a34031 6 10 (-88303735957386) box12076_4_gram20 box12076_4_gram21
private theorem box12076_4_gram19_checked : box12076_4_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram19_run box12076_4_gram19_left_eq box12076_4_gram19_right_eq box12076_4_gram20_checked box12076_4_gram21_checked

def box12076_4_gram15 : Tree 12 := .split 4 0xb063a376437676ba 8 10 (-60798525004580) box12076_4_gram16 box12076_4_gram19
private theorem box12076_4_gram15_checked : box12076_4_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box12076_4_gram15_run box12076_4_gram15_left_eq box12076_4_gram15_right_eq box12076_4_gram16_checked box12076_4_gram19_checked

private theorem box12076_4_gram22_run : box12076_4_gram14_right.bind (run row12076Orientation.signs 0 0x0) = box12076_4_gram14_right :=
  run_from_zero row12076Orientation.signs 0 box12076_4_gram14_right

private def box12076_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram14_right 0 0 8 10 (-60798525004580) false).map Grid.toRows)
private def box12076_4_gram22_left : Option (Grid 12) := box12076_4_gram22_leftRows.map Grid.ofRows
private theorem box12076_4_gram22_left_eq : splitChild? row12076Orientation.signs box12076_4_gram14_right 0 0 8 10 (-60798525004580) false = box12076_4_gram22_left := by decide +kernel

private def box12076_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram14_right 0 0 8 10 (-60798525004580) true).map Grid.toRows)
private def box12076_4_gram22_right : Option (Grid 12) := box12076_4_gram22_rightRows.map Grid.ofRows
private theorem box12076_4_gram22_right_eq : splitChild? row12076Orientation.signs box12076_4_gram14_right 0 0 8 10 (-60798525004580) true = box12076_4_gram22_right := by decide +kernel

private def box12076_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram22_left.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_4_gram23_run0 : Option (Grid 12) := box12076_4_gram23_run0Rows.map Grid.ofRows
private theorem box12076_4_gram23_run0_eq : (box12076_4_gram22_left.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_4_gram23_run0 := by decide +kernel

private theorem box12076_4_gram23_run : box12076_4_gram22_left.bind (run row12076Orientation.signs 1 0x87ba) = box12076_4_gram23_run0 :=
  box12076_4_gram23_run0_eq

private def box12076_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram23_run0 0 0 6 10 (-41371205271069) false).map Grid.toRows)
private def box12076_4_gram23_left : Option (Grid 12) := box12076_4_gram23_leftRows.map Grid.ofRows
private theorem box12076_4_gram23_left_eq : splitChild? row12076Orientation.signs box12076_4_gram23_run0 0 0 6 10 (-41371205271069) false = box12076_4_gram23_left := by decide +kernel

private def box12076_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram23_run0 0 0 6 10 (-41371205271069) true).map Grid.toRows)
private def box12076_4_gram23_right : Option (Grid 12) := box12076_4_gram23_rightRows.map Grid.ofRows
private theorem box12076_4_gram23_right_eq : splitChild? row12076Orientation.signs box12076_4_gram23_run0 0 0 6 10 (-41371205271069) true = box12076_4_gram23_right := by decide +kernel

private def box12076_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram23_left.bind (run row12076Orientation.signs 11 0xa69464a34310403143104031a376437676ba64a9a986))).map Grid.toRows)
private def box12076_4_gram24_run0 : Option (Grid 12) := box12076_4_gram24_run0Rows.map Grid.ofRows
private theorem box12076_4_gram24_run0_eq : (box12076_4_gram23_left.bind (run row12076Orientation.signs 11 0xa69464a34310403143104031a376437676ba64a9a986)) = box12076_4_gram24_run0 := by decide +kernel

private theorem box12076_4_gram24_run : box12076_4_gram23_left.bind (run row12076Orientation.signs 11 0xa69464a34310403143104031a376437676ba64a9a986) = box12076_4_gram24_run0 :=
  box12076_4_gram24_run0_eq

def box12076_4_gram24 : Tree 12 := .close 11 0xa69464a34310403143104031a376437676ba64a9a986
private theorem box12076_4_gram24_checked : box12076_4_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram24_run (by decide +kernel)

private def box12076_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram23_right.bind (run row12076Orientation.signs 6 0xa376437676ba64a9b9a6a986))).map Grid.toRows)
private def box12076_4_gram25_run0 : Option (Grid 12) := box12076_4_gram25_run0Rows.map Grid.ofRows
private theorem box12076_4_gram25_run0_eq : (box12076_4_gram23_right.bind (run row12076Orientation.signs 6 0xa376437676ba64a9b9a6a986)) = box12076_4_gram25_run0 := by decide +kernel

private theorem box12076_4_gram25_run : box12076_4_gram23_right.bind (run row12076Orientation.signs 6 0xa376437676ba64a9b9a6a986) = box12076_4_gram25_run0 :=
  box12076_4_gram25_run0_eq

private def box12076_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram25_run0 0 0 8 10 (-82245317542915) false).map Grid.toRows)
private def box12076_4_gram25_left : Option (Grid 12) := box12076_4_gram25_leftRows.map Grid.ofRows
private theorem box12076_4_gram25_left_eq : splitChild? row12076Orientation.signs box12076_4_gram25_run0 0 0 8 10 (-82245317542915) false = box12076_4_gram25_left := by decide +kernel

private def box12076_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram25_run0 0 0 8 10 (-82245317542915) true).map Grid.toRows)
private def box12076_4_gram25_right : Option (Grid 12) := box12076_4_gram25_rightRows.map Grid.ofRows
private theorem box12076_4_gram25_right_eq : splitChild? row12076Orientation.signs box12076_4_gram25_run0 0 0 8 10 (-82245317542915) true = box12076_4_gram25_right := by decide +kernel

private def box12076_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram25_left.bind (run row12076Orientation.signs 32 0xa8648473876364714361764161a7a164a19491726130213097a66032764132607230613060747064603240313260431060746032403132604310729560744031431075a843a661a44031431097ba87ba64a9a9864031))).map Grid.toRows)
private def box12076_4_gram26_run0 : Option (Grid 12) := box12076_4_gram26_run0Rows.map Grid.ofRows
private theorem box12076_4_gram26_run0_eq : (box12076_4_gram25_left.bind (run row12076Orientation.signs 32 0xa8648473876364714361764161a7a164a19491726130213097a66032764132607230613060747064603240313260431060746032403132604310729560744031431075a843a661a44031431097ba87ba64a9a9864031)) = box12076_4_gram26_run0 := by decide +kernel

private def box12076_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram26_run0.bind (run row12076Orientation.signs 11 0xa8648473876364714361764161a7a164a19491726130))).map Grid.toRows)
private def box12076_4_gram26_run32 : Option (Grid 12) := box12076_4_gram26_run32Rows.map Grid.ofRows
private theorem box12076_4_gram26_run32_eq : (box12076_4_gram26_run0.bind (run row12076Orientation.signs 11 0xa8648473876364714361764161a7a164a19491726130)) = box12076_4_gram26_run32 := by decide +kernel

private theorem box12076_4_gram26_run : box12076_4_gram25_left.bind (run row12076Orientation.signs 43 0xa8648473876364714361764161a7a164a19491726130213097a66032764132607230613060747064603240313260431060746032403132604310729560744031431075a843a661a44031431097ba87ba64a9a9864031) = box12076_4_gram26_run32 :=
  run_from_eq row12076Orientation.signs 32 11 0xa8648473876364714361764161a7a164a19491726130213097a66032764132607230613060747064603240313260431060746032403132604310729560744031431075a843a661a44031431097ba87ba64a9a9864031 box12076_4_gram26_run0_eq (box12076_4_gram26_run32_eq)

def box12076_4_gram26 : Tree 12 := .close 43 0xa8648473876364714361764161a7a164a19491726130213097a66032764132607230613060747064603240313260431060746032403132604310729560744031431075a843a661a44031431097ba87ba64a9a9864031
private theorem box12076_4_gram26_checked : box12076_4_gram26.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram26_run (by decide +kernel)

private def box12076_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram25_right.bind (run row12076Orientation.signs 10 0x97212130321021977295917497ba75a8b9a6a986))).map Grid.toRows)
private def box12076_4_gram27_run0 : Option (Grid 12) := box12076_4_gram27_run0Rows.map Grid.ofRows
private theorem box12076_4_gram27_run0_eq : (box12076_4_gram25_right.bind (run row12076Orientation.signs 10 0x97212130321021977295917497ba75a8b9a6a986)) = box12076_4_gram27_run0 := by decide +kernel

private theorem box12076_4_gram27_run : box12076_4_gram25_right.bind (run row12076Orientation.signs 10 0x97212130321021977295917497ba75a8b9a6a986) = box12076_4_gram27_run0 :=
  box12076_4_gram27_run0_eq

def box12076_4_gram27 : Tree 12 := .close 10 0x97212130321021977295917497ba75a8b9a6a986
private theorem box12076_4_gram27_checked : box12076_4_gram27.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box12076_4_gram27_run (by decide +kernel)

def box12076_4_gram25 : Tree 12 := .split 6 0xa376437676ba64a9b9a6a986 8 10 (-82245317542915) box12076_4_gram26 box12076_4_gram27
private theorem box12076_4_gram25_checked : box12076_4_gram25.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram25_run box12076_4_gram25_left_eq box12076_4_gram25_right_eq box12076_4_gram26_checked box12076_4_gram27_checked

def box12076_4_gram23 : Tree 12 := .split 1 0x87ba 6 10 (-41371205271069) box12076_4_gram24 box12076_4_gram25
private theorem box12076_4_gram23_checked : box12076_4_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box12076_4_gram23_run box12076_4_gram23_left_eq box12076_4_gram23_right_eq box12076_4_gram24_checked box12076_4_gram25_checked

private def box12076_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram22_right.bind (run row12076Orientation.signs 4 0x75a887ba64a9a986))).map Grid.toRows)
private def box12076_4_gram28_run0 : Option (Grid 12) := box12076_4_gram28_run0Rows.map Grid.ofRows
private theorem box12076_4_gram28_run0_eq : (box12076_4_gram22_right.bind (run row12076Orientation.signs 4 0x75a887ba64a9a986)) = box12076_4_gram28_run0 := by decide +kernel

private theorem box12076_4_gram28_run : box12076_4_gram22_right.bind (run row12076Orientation.signs 4 0x75a887ba64a9a986) = box12076_4_gram28_run0 :=
  box12076_4_gram28_run0_eq

private def box12076_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram28_run0 0 0 6 10 (-41371205271069) false).map Grid.toRows)
private def box12076_4_gram28_left : Option (Grid 12) := box12076_4_gram28_leftRows.map Grid.ofRows
private theorem box12076_4_gram28_left_eq : splitChild? row12076Orientation.signs box12076_4_gram28_run0 0 0 6 10 (-41371205271069) false = box12076_4_gram28_left := by decide +kernel

private def box12076_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_4_gram28_run0 0 0 6 10 (-41371205271069) true).map Grid.toRows)
private def box12076_4_gram28_right : Option (Grid 12) := box12076_4_gram28_rightRows.map Grid.ofRows
private theorem box12076_4_gram28_right_eq : splitChild? row12076Orientation.signs box12076_4_gram28_run0 0 0 6 10 (-41371205271069) true = box12076_4_gram28_right := by decide +kernel

private def box12076_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram28_left.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986))).map Grid.toRows)
private def box12076_4_gram29_run0 : Option (Grid 12) := box12076_4_gram29_run0Rows.map Grid.ofRows
private theorem box12076_4_gram29_run0_eq : (box12076_4_gram28_left.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986)) = box12076_4_gram29_run0 := by decide +kernel

private theorem box12076_4_gram29_run : box12076_4_gram28_left.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986) = box12076_4_gram29_run0 :=
  box12076_4_gram29_run0_eq

def box12076_4_gram29 : Tree 12 := .close 6 0x304143a6a37676ba64a9a986
private theorem box12076_4_gram29_checked : box12076_4_gram29.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box12076_4_gram29_run (by decide +kernel)

private def box12076_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_4_gram28_right.bind (run row12076Orientation.signs 12 0x61a76197a19461949174917297ba76bab9a6a9867295a964))).map Grid.toRows)
private def box12076_4_gram30_run0 : Option (Grid 12) := box12076_4_gram30_run0Rows.map Grid.ofRows
private theorem box12076_4_gram30_run0_eq : (box12076_4_gram28_right.bind (run row12076Orientation.signs 12 0x61a76197a19461949174917297ba76bab9a6a9867295a964)) = box12076_4_gram30_run0 := by decide +kernel

private theorem box12076_4_gram30_run : box12076_4_gram28_right.bind (run row12076Orientation.signs 12 0x61a76197a19461949174917297ba76bab9a6a9867295a964) = box12076_4_gram30_run0 :=
  box12076_4_gram30_run0_eq

def box12076_4_gram30 : Tree 12 := .close 12 0x61a76197a19461949174917297ba76bab9a6a9867295a964
private theorem box12076_4_gram30_checked : box12076_4_gram30.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box12076_4_gram30_run (by decide +kernel)

def box12076_4_gram28 : Tree 12 := .split 4 0x75a887ba64a9a986 6 10 (-41371205271069) box12076_4_gram29 box12076_4_gram30
private theorem box12076_4_gram28_checked : box12076_4_gram28.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram28_run box12076_4_gram28_left_eq box12076_4_gram28_right_eq box12076_4_gram29_checked box12076_4_gram30_checked

def box12076_4_gram22 : Tree 12 := .split 0 0x0 8 10 (-60798525004580) box12076_4_gram23 box12076_4_gram28
private theorem box12076_4_gram22_checked : box12076_4_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram22_run box12076_4_gram22_left_eq box12076_4_gram22_right_eq box12076_4_gram23_checked box12076_4_gram28_checked

def box12076_4_gram14 : Tree 12 := .split 0 0x0 6 10 (-64837470614227) box12076_4_gram15 box12076_4_gram22
private theorem box12076_4_gram14_checked : box12076_4_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram14_run box12076_4_gram14_left_eq box12076_4_gram14_right_eq box12076_4_gram15_checked box12076_4_gram22_checked

def box12076_4_gram2 : Tree 12 := .split 0 0x0 8 10 (-103692110081250) box12076_4_gram3 box12076_4_gram14
private theorem box12076_4_gram2_checked : box12076_4_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_4_gram2_run box12076_4_gram2_left_eq box12076_4_gram2_right_eq box12076_4_gram3_checked box12076_4_gram14_checked

def box12076_4_gram0 : Tree 12 := .split 10 0x61302130a3b7b3a7906260323260a3b760327263 6 10 (-111770001300544) box12076_4_gram1 box12076_4_gram2
private theorem box12076_4_gram0_checked : box12076_4_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_4_start = true :=
  Tree.checkToFrom_split_eq box12076_4_gram0_run box12076_4_gram0_left_eq box12076_4_gram0_right_eq box12076_4_gram1_checked box12076_4_gram2_checked

def box12076_4 : CoherenceTree 12 := .box box12076_4_gram0

theorem box12076_4_checked : box12076_4.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12076_4_gram0)
    box12076_4_start_eq box12076_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
