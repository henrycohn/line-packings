module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

/-! # Gram checks for row 27031 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_10_gram62_run0 : Option (Grid 12) := box27031_10_gram62_run0Rows.map Grid.ofRows
private theorem box27031_10_gram62_run0_eq : (box27031_10_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_10_gram62_run0 := by decide +kernel

private theorem box27031_10_gram62_run : box27031_10_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_10_gram62_run0 :=
  box27031_10_gram62_run0_eq

private def box27031_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram62_run0 0 0 4 7 (-116128698489512) false).map Grid.toRows)
private def box27031_10_gram62_left : Option (Grid 12) := box27031_10_gram62_leftRows.map Grid.ofRows
private theorem box27031_10_gram62_left_eq : splitChild? row27031Orientation.signs box27031_10_gram62_run0 0 0 4 7 (-116128698489512) false = box27031_10_gram62_left := by decide +kernel

private def box27031_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram62_run0 0 0 4 7 (-116128698489512) true).map Grid.toRows)
private def box27031_10_gram62_right : Option (Grid 12) := box27031_10_gram62_rightRows.map Grid.ofRows
private theorem box27031_10_gram62_right_eq : splitChild? row27031Orientation.signs box27031_10_gram62_run0 0 0 4 7 (-116128698489512) true = box27031_10_gram62_right := by decide +kernel

private def box27031_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram62_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_10_gram63_run0 : Option (Grid 12) := box27031_10_gram63_run0Rows.map Grid.ofRows
private theorem box27031_10_gram63_run0_eq : (box27031_10_gram62_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_10_gram63_run0 := by decide +kernel

private theorem box27031_10_gram63_run : box27031_10_gram62_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_10_gram63_run0 :=
  box27031_10_gram63_run0_eq

private def box27031_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram63_run0 0 0 0 10 (-160961508263775) false).map Grid.toRows)
private def box27031_10_gram63_left : Option (Grid 12) := box27031_10_gram63_leftRows.map Grid.ofRows
private theorem box27031_10_gram63_left_eq : splitChild? row27031Orientation.signs box27031_10_gram63_run0 0 0 0 10 (-160961508263775) false = box27031_10_gram63_left := by decide +kernel

private def box27031_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram63_run0 0 0 0 10 (-160961508263775) true).map Grid.toRows)
private def box27031_10_gram63_right : Option (Grid 12) := box27031_10_gram63_rightRows.map Grid.ofRows
private theorem box27031_10_gram63_right_eq : splitChild? row27031Orientation.signs box27031_10_gram63_run0 0 0 0 10 (-160961508263775) true = box27031_10_gram63_right := by decide +kernel

private def box27031_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram63_left.bind (run row27031Orientation.signs 8 0x32102150a23050a1a341a130a320a410))).map Grid.toRows)
private def box27031_10_gram64_run0 : Option (Grid 12) := box27031_10_gram64_run0Rows.map Grid.ofRows
private theorem box27031_10_gram64_run0_eq : (box27031_10_gram63_left.bind (run row27031Orientation.signs 8 0x32102150a23050a1a341a130a320a410)) = box27031_10_gram64_run0 := by decide +kernel

private theorem box27031_10_gram64_run : box27031_10_gram63_left.bind (run row27031Orientation.signs 8 0x32102150a23050a1a341a130a320a410) = box27031_10_gram64_run0 :=
  box27031_10_gram64_run0_eq

private def box27031_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram64_run0 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box27031_10_gram64_left : Option (Grid 12) := box27031_10_gram64_leftRows.map Grid.ofRows
private theorem box27031_10_gram64_left_eq : splitChild? row27031Orientation.signs box27031_10_gram64_run0 0 0 0 7 (161990188302143) false = box27031_10_gram64_left := by decide +kernel

private def box27031_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram64_run0 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box27031_10_gram64_right : Option (Grid 12) := box27031_10_gram64_rightRows.map Grid.ofRows
private theorem box27031_10_gram64_right_eq : splitChild? row27031Orientation.signs box27031_10_gram64_run0 0 0 0 7 (161990188302143) true = box27031_10_gram64_right := by decide +kernel

private def box27031_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram64_left.bind (run row27031Orientation.signs 32 0x215050a1a130a3723250a230521050a1a34142313250a1302130521042a7a37273a032502150a2302130521032502130521032502130521032502130521032502130521032502130521050a1a3413250a130a3205210a2702130))).map Grid.toRows)
private def box27031_10_gram65_run0 : Option (Grid 12) := box27031_10_gram65_run0Rows.map Grid.ofRows
private theorem box27031_10_gram65_run0_eq : (box27031_10_gram64_left.bind (run row27031Orientation.signs 32 0x215050a1a130a3723250a230521050a1a34142313250a1302130521042a7a37273a032502150a2302130521032502130521032502130521032502130521032502130521032502130521050a1a3413250a130a3205210a2702130)) = box27031_10_gram65_run0 := by decide +kernel

private def box27031_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram65_run0.bind (run row27031Orientation.signs 13 0x215050a1a130a3723250a230521050a1a34142313250a1302130))).map Grid.toRows)
private def box27031_10_gram65_run32 : Option (Grid 12) := box27031_10_gram65_run32Rows.map Grid.ofRows
private theorem box27031_10_gram65_run32_eq : (box27031_10_gram65_run0.bind (run row27031Orientation.signs 13 0x215050a1a130a3723250a230521050a1a34142313250a1302130)) = box27031_10_gram65_run32 := by decide +kernel

private theorem box27031_10_gram65_run : box27031_10_gram64_left.bind (run row27031Orientation.signs 45 0x215050a1a130a3723250a230521050a1a34142313250a1302130521042a7a37273a032502150a2302130521032502130521032502130521032502130521032502130521032502130521050a1a3413250a130a3205210a2702130) = box27031_10_gram65_run32 :=
  run_from_eq row27031Orientation.signs 32 13 0x215050a1a130a3723250a230521050a1a34142313250a1302130521042a7a37273a032502150a2302130521032502130521032502130521032502130521032502130521032502130521050a1a3413250a130a3205210a2702130 box27031_10_gram65_run0_eq (box27031_10_gram65_run32_eq)

private def box27031_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram65_run32 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram65_left : Option (Grid 12) := box27031_10_gram65_leftRows.map Grid.ofRows
private theorem box27031_10_gram65_left_eq : splitChild? row27031Orientation.signs box27031_10_gram65_run32 0 0 4 7 (-161990188302143) false = box27031_10_gram65_left := by decide +kernel

private def box27031_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram65_run32 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram65_right : Option (Grid 12) := box27031_10_gram65_rightRows.map Grid.ofRows
private theorem box27031_10_gram65_right_eq : splitChild? row27031Orientation.signs box27031_10_gram65_run32 0 0 4 7 (-161990188302143) true = box27031_10_gram65_right := by decide +kernel

private def box27031_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram65_left.bind (run row27031Orientation.signs 32 0x21402130429792a4a273a47292a1a971a341a431423132402140a1302130421042a72143a37232402130a21042a7a27332402130a210423132402130a34142313240a1302130a320421042a771949174a273a431325073407140))).map Grid.toRows)
private def box27031_10_gram66_run0 : Option (Grid 12) := box27031_10_gram66_run0Rows.map Grid.ofRows
private theorem box27031_10_gram66_run0_eq : (box27031_10_gram65_left.bind (run row27031Orientation.signs 32 0x21402130429792a4a273a47292a1a971a341a431423132402140a1302130421042a72143a37232402130a21042a7a27332402130a210423132402130a34142313240a1302130a320421042a771949174a273a431325073407140)) = box27031_10_gram66_run0 := by decide +kernel

private def box27031_10_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram66_run0.bind (run row27031Orientation.signs 13 0x21402130429792a4a273a47292a1a971a341a431423132402140))).map Grid.toRows)
private def box27031_10_gram66_run32 : Option (Grid 12) := box27031_10_gram66_run32Rows.map Grid.ofRows
private theorem box27031_10_gram66_run32_eq : (box27031_10_gram66_run0.bind (run row27031Orientation.signs 13 0x21402130429792a4a273a47292a1a971a341a431423132402140)) = box27031_10_gram66_run32 := by decide +kernel

private theorem box27031_10_gram66_run : box27031_10_gram65_left.bind (run row27031Orientation.signs 45 0x21402130429792a4a273a47292a1a971a341a431423132402140a1302130421042a72143a37232402130a21042a7a27332402130a210423132402130a34142313240a1302130a320421042a771949174a273a431325073407140) = box27031_10_gram66_run32 :=
  run_from_eq row27031Orientation.signs 32 13 0x21402130429792a4a273a47292a1a971a341a431423132402140a1302130421042a72143a37232402130a21042a7a27332402130a210423132402130a34142313240a1302130a320421042a771949174a273a431325073407140 box27031_10_gram66_run0_eq (box27031_10_gram66_run32_eq)

def box27031_10_gram66 : Tree 12 := .close 45 0x21402130429792a4a273a47292a1a971a341a431423132402140a1302130421042a72143a37232402130a21042a7a27332402130a210423132402130a34142313240a1302130a320421042a771949174a273a431325073407140
private theorem box27031_10_gram66_checked : box27031_10_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram66_run (by decide +kernel)

private def box27031_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram65_right.bind (run row27031Orientation.signs 5 0x742042a7a43142704210))).map Grid.toRows)
private def box27031_10_gram67_run0 : Option (Grid 12) := box27031_10_gram67_run0Rows.map Grid.ofRows
private theorem box27031_10_gram67_run0_eq : (box27031_10_gram65_right.bind (run row27031Orientation.signs 5 0x742042a7a43142704210)) = box27031_10_gram67_run0 := by decide +kernel

private theorem box27031_10_gram67_run : box27031_10_gram65_right.bind (run row27031Orientation.signs 5 0x742042a7a43142704210) = box27031_10_gram67_run0 :=
  box27031_10_gram67_run0_eq

def box27031_10_gram67 : Tree 12 := .close 5 0x742042a7a43142704210
private theorem box27031_10_gram67_checked : box27031_10_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram67_run (by decide +kernel)

def box27031_10_gram65 : Tree 12 := .split 45 0x215050a1a130a3723250a230521050a1a34142313250a1302130521042a7a37273a032502150a2302130521032502130521032502130521032502130521032502130521032502130521050a1a3413250a130a3205210a2702130 4 7 (-161990188302143) box27031_10_gram66 box27031_10_gram67
private theorem box27031_10_gram65_checked : box27031_10_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram65_run box27031_10_gram65_left_eq box27031_10_gram65_right_eq box27031_10_gram66_checked box27031_10_gram67_checked

private def box27031_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram64_right.bind (run row27031Orientation.signs 2 0x10a5a072))).map Grid.toRows)
private def box27031_10_gram68_run0 : Option (Grid 12) := box27031_10_gram68_run0Rows.map Grid.ofRows
private theorem box27031_10_gram68_run0_eq : (box27031_10_gram64_right.bind (run row27031Orientation.signs 2 0x10a5a072)) = box27031_10_gram68_run0 := by decide +kernel

private theorem box27031_10_gram68_run : box27031_10_gram64_right.bind (run row27031Orientation.signs 2 0x10a5a072) = box27031_10_gram68_run0 :=
  box27031_10_gram68_run0_eq

def box27031_10_gram68 : Tree 12 := .close 2 0x10a5a072
private theorem box27031_10_gram68_checked : box27031_10_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram68_run (by decide +kernel)

def box27031_10_gram64 : Tree 12 := .split 8 0x32102150a23050a1a341a130a320a410 0 7 (161990188302143) box27031_10_gram65 box27031_10_gram68
private theorem box27031_10_gram64_checked : box27031_10_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram64_run box27031_10_gram64_left_eq box27031_10_gram64_right_eq box27031_10_gram65_checked box27031_10_gram68_checked

private theorem box27031_10_gram69_run : box27031_10_gram63_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram63_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram63_right

private def box27031_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram63_right 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box27031_10_gram69_left : Option (Grid 12) := box27031_10_gram69_leftRows.map Grid.ofRows
private theorem box27031_10_gram69_left_eq : splitChild? row27031Orientation.signs box27031_10_gram63_right 0 0 0 7 (161990188302143) false = box27031_10_gram69_left := by decide +kernel

private def box27031_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram63_right 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box27031_10_gram69_right : Option (Grid 12) := box27031_10_gram69_rightRows.map Grid.ofRows
private theorem box27031_10_gram69_right_eq : splitChild? row27031Orientation.signs box27031_10_gram63_right 0 0 0 7 (161990188302143) true = box27031_10_gram69_right := by decide +kernel

private theorem box27031_10_gram70_run : box27031_10_gram69_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram69_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram69_left

private def box27031_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram69_left 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram70_left : Option (Grid 12) := box27031_10_gram70_leftRows.map Grid.ofRows
private theorem box27031_10_gram70_left_eq : splitChild? row27031Orientation.signs box27031_10_gram69_left 0 0 4 7 (-161990188302143) false = box27031_10_gram70_left := by decide +kernel

private def box27031_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram69_left 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram70_right : Option (Grid 12) := box27031_10_gram70_rightRows.map Grid.ofRows
private theorem box27031_10_gram70_right_eq : splitChild? row27031Orientation.signs box27031_10_gram69_left 0 0 4 7 (-161990188302143) true = box27031_10_gram70_right := by decide +kernel

private def box27031_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram70_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_10_gram71_run0 : Option (Grid 12) := box27031_10_gram71_run0Rows.map Grid.ofRows
private theorem box27031_10_gram71_run0_eq : (box27031_10_gram70_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_10_gram71_run0 := by decide +kernel

private theorem box27031_10_gram71_run : box27031_10_gram70_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_10_gram71_run0 :=
  box27031_10_gram71_run0_eq

private def box27031_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram71_run0 0 0 0 10 (-137516423338275) false).map Grid.toRows)
private def box27031_10_gram71_left : Option (Grid 12) := box27031_10_gram71_leftRows.map Grid.ofRows
private theorem box27031_10_gram71_left_eq : splitChild? row27031Orientation.signs box27031_10_gram71_run0 0 0 0 10 (-137516423338275) false = box27031_10_gram71_left := by decide +kernel

private def box27031_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram71_run0 0 0 0 10 (-137516423338275) true).map Grid.toRows)
private def box27031_10_gram71_right : Option (Grid 12) := box27031_10_gram71_rightRows.map Grid.ofRows
private theorem box27031_10_gram71_right_eq : splitChild? row27031Orientation.signs box27031_10_gram71_run0 0 0 0 10 (-137516423338275) true = box27031_10_gram71_right := by decide +kernel

private def box27031_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram71_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_10_gram72_run0 : Option (Grid 12) := box27031_10_gram72_run0Rows.map Grid.ofRows
private theorem box27031_10_gram72_run0_eq : (box27031_10_gram71_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_10_gram72_run0 := by decide +kernel

private theorem box27031_10_gram72_run : box27031_10_gram71_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_10_gram72_run0 :=
  box27031_10_gram72_run0_eq

private def box27031_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram72_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram72_left : Option (Grid 12) := box27031_10_gram72_leftRows.map Grid.ofRows
private theorem box27031_10_gram72_left_eq : splitChild? row27031Orientation.signs box27031_10_gram72_run0 0 0 0 7 (139059443395827) false = box27031_10_gram72_left := by decide +kernel

private def box27031_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram72_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram72_right : Option (Grid 12) := box27031_10_gram72_rightRows.map Grid.ofRows
private theorem box27031_10_gram72_right_eq : splitChild? row27031Orientation.signs box27031_10_gram72_run0 0 0 0 7 (139059443395827) true = box27031_10_gram72_right := by decide +kernel

private def box27031_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram72_left.bind (run row27031Orientation.signs 20 0x21402130321021433240429792a1a97142312130429791a4a97132a0a430a130a3209174a2707140))).map Grid.toRows)
private def box27031_10_gram73_run0 : Option (Grid 12) := box27031_10_gram73_run0Rows.map Grid.ofRows
private theorem box27031_10_gram73_run0_eq : (box27031_10_gram72_left.bind (run row27031Orientation.signs 20 0x21402130321021433240429792a1a97142312130429791a4a97132a0a430a130a3209174a2707140)) = box27031_10_gram73_run0 := by decide +kernel

private theorem box27031_10_gram73_run : box27031_10_gram72_left.bind (run row27031Orientation.signs 20 0x21402130321021433240429792a1a97142312130429791a4a97132a0a430a130a3209174a2707140) = box27031_10_gram73_run0 :=
  box27031_10_gram73_run0_eq

def box27031_10_gram73 : Tree 12 := .close 20 0x21402130321021433240429792a1a97142312130429791a4a97132a0a430a130a3209174a2707140
private theorem box27031_10_gram73_checked : box27031_10_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram72_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram73_run (by decide +kernel)

private def box27031_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram72_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320))).map Grid.toRows)
private def box27031_10_gram74_run0 : Option (Grid 12) := box27031_10_gram74_run0Rows.map Grid.ofRows
private theorem box27031_10_gram74_run0_eq : (box27031_10_gram72_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320)) = box27031_10_gram74_run0 := by decide +kernel

private theorem box27031_10_gram74_run : box27031_10_gram72_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320) = box27031_10_gram74_run0 :=
  box27031_10_gram74_run0_eq

def box27031_10_gram74 : Tree 12 := .close 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320
private theorem box27031_10_gram74_checked : box27031_10_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram72_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram74_run (by decide +kernel)

def box27031_10_gram72 : Tree 12 := .split 1 0xa310 0 7 (139059443395827) box27031_10_gram73 box27031_10_gram74
private theorem box27031_10_gram72_checked : box27031_10_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram72_run box27031_10_gram72_left_eq box27031_10_gram72_right_eq box27031_10_gram73_checked box27031_10_gram74_checked

private def box27031_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram71_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_10_gram75_run0 : Option (Grid 12) := box27031_10_gram75_run0Rows.map Grid.ofRows
private theorem box27031_10_gram75_run0_eq : (box27031_10_gram71_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_10_gram75_run0 := by decide +kernel

private theorem box27031_10_gram75_run : box27031_10_gram71_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_10_gram75_run0 :=
  box27031_10_gram75_run0_eq

private def box27031_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram75_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram75_left : Option (Grid 12) := box27031_10_gram75_leftRows.map Grid.ofRows
private theorem box27031_10_gram75_left_eq : splitChild? row27031Orientation.signs box27031_10_gram75_run0 0 0 0 7 (139059443395827) false = box27031_10_gram75_left := by decide +kernel

private def box27031_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram75_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram75_right : Option (Grid 12) := box27031_10_gram75_rightRows.map Grid.ofRows
private theorem box27031_10_gram75_right_eq : splitChild? row27031Orientation.signs box27031_10_gram75_run0 0 0 0 7 (139059443395827) true = box27031_10_gram75_right := by decide +kernel

private def box27031_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram75_left.bind (run row27031Orientation.signs 12 0x429792a1423121304297a97132a0a130a3209174a2707140))).map Grid.toRows)
private def box27031_10_gram76_run0 : Option (Grid 12) := box27031_10_gram76_run0Rows.map Grid.ofRows
private theorem box27031_10_gram76_run0_eq : (box27031_10_gram75_left.bind (run row27031Orientation.signs 12 0x429792a1423121304297a97132a0a130a3209174a2707140)) = box27031_10_gram76_run0 := by decide +kernel

private theorem box27031_10_gram76_run : box27031_10_gram75_left.bind (run row27031Orientation.signs 12 0x429792a1423121304297a97132a0a130a3209174a2707140) = box27031_10_gram76_run0 :=
  box27031_10_gram76_run0_eq

private def box27031_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram76_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram76_left : Option (Grid 12) := box27031_10_gram76_leftRows.map Grid.ofRows
private theorem box27031_10_gram76_left_eq : splitChild? row27031Orientation.signs box27031_10_gram76_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram76_left := by decide +kernel

private def box27031_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram76_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram76_right : Option (Grid 12) := box27031_10_gram76_rightRows.map Grid.ofRows
private theorem box27031_10_gram76_right_eq : splitChild? row27031Orientation.signs box27031_10_gram76_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram76_right := by decide +kernel

private def box27031_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram76_left.bind (run row27031Orientation.signs 17 0x40212140213042104297214392a1a97132a0a340a49742977194917492a1a9717140))).map Grid.toRows)
private def box27031_10_gram77_run0 : Option (Grid 12) := box27031_10_gram77_run0Rows.map Grid.ofRows
private theorem box27031_10_gram77_run0_eq : (box27031_10_gram76_left.bind (run row27031Orientation.signs 17 0x40212140213042104297214392a1a97132a0a340a49742977194917492a1a9717140)) = box27031_10_gram77_run0 := by decide +kernel

private theorem box27031_10_gram77_run : box27031_10_gram76_left.bind (run row27031Orientation.signs 17 0x40212140213042104297214392a1a97132a0a340a49742977194917492a1a9717140) = box27031_10_gram77_run0 :=
  box27031_10_gram77_run0_eq

def box27031_10_gram77 : Tree 12 := .close 17 0x40212140213042104297214392a1a97132a0a340a49742977194917492a1a9717140
private theorem box27031_10_gram77_checked : box27031_10_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram77_run (by decide +kernel)

private def box27031_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram76_right.bind (run row27031Orientation.signs 5 0x429792a4a47142707140))).map Grid.toRows)
private def box27031_10_gram78_run0 : Option (Grid 12) := box27031_10_gram78_run0Rows.map Grid.ofRows
private theorem box27031_10_gram78_run0_eq : (box27031_10_gram76_right.bind (run row27031Orientation.signs 5 0x429792a4a47142707140)) = box27031_10_gram78_run0 := by decide +kernel

private theorem box27031_10_gram78_run : box27031_10_gram76_right.bind (run row27031Orientation.signs 5 0x429792a4a47142707140) = box27031_10_gram78_run0 :=
  box27031_10_gram78_run0_eq

def box27031_10_gram78 : Tree 12 := .close 5 0x429792a4a47142707140
private theorem box27031_10_gram78_checked : box27031_10_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram78_run (by decide +kernel)

def box27031_10_gram76 : Tree 12 := .split 12 0x429792a1423121304297a97132a0a130a3209174a2707140 4 7 (-184920933208459) box27031_10_gram77 box27031_10_gram78
private theorem box27031_10_gram76_checked : box27031_10_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram75_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram76_run box27031_10_gram76_left_eq box27031_10_gram76_right_eq box27031_10_gram77_checked box27031_10_gram78_checked

private def box27031_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram75_right.bind (run row27031Orientation.signs 23 0x2140213032104297214392a13240429791a492a1a9714231a430a1302130a3204297917432a0a370a27071407320))).map Grid.toRows)
private def box27031_10_gram79_run0 : Option (Grid 12) := box27031_10_gram79_run0Rows.map Grid.ofRows
private theorem box27031_10_gram79_run0_eq : (box27031_10_gram75_right.bind (run row27031Orientation.signs 23 0x2140213032104297214392a13240429791a492a1a9714231a430a1302130a3204297917432a0a370a27071407320)) = box27031_10_gram79_run0 := by decide +kernel

private theorem box27031_10_gram79_run : box27031_10_gram75_right.bind (run row27031Orientation.signs 23 0x2140213032104297214392a13240429791a492a1a9714231a430a1302130a3204297917432a0a370a27071407320) = box27031_10_gram79_run0 :=
  box27031_10_gram79_run0_eq

def box27031_10_gram79 : Tree 12 := .close 23 0x2140213032104297214392a13240429791a492a1a9714231a430a1302130a3204297917432a0a370a27071407320
private theorem box27031_10_gram79_checked : box27031_10_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram79_run (by decide +kernel)

def box27031_10_gram75 : Tree 12 := .split 1 0xa340 0 7 (139059443395827) box27031_10_gram76 box27031_10_gram79
private theorem box27031_10_gram75_checked : box27031_10_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram75_run box27031_10_gram75_left_eq box27031_10_gram75_right_eq box27031_10_gram76_checked box27031_10_gram79_checked

def box27031_10_gram71 : Tree 12 := .split 2 0xa4977194 0 10 (-137516423338275) box27031_10_gram72 box27031_10_gram75
private theorem box27031_10_gram71_checked : box27031_10_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram71_run box27031_10_gram71_left_eq box27031_10_gram71_right_eq box27031_10_gram72_checked box27031_10_gram75_checked

private theorem box27031_10_gram80_run : box27031_10_gram70_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram70_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram70_right

private def box27031_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram70_right 0 0 0 10 (-137516423338275) false).map Grid.toRows)
private def box27031_10_gram80_left : Option (Grid 12) := box27031_10_gram80_leftRows.map Grid.ofRows
private theorem box27031_10_gram80_left_eq : splitChild? row27031Orientation.signs box27031_10_gram70_right 0 0 0 10 (-137516423338275) false = box27031_10_gram80_left := by decide +kernel

private def box27031_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram70_right 0 0 0 10 (-137516423338275) true).map Grid.toRows)
private def box27031_10_gram80_right : Option (Grid 12) := box27031_10_gram80_rightRows.map Grid.ofRows
private theorem box27031_10_gram80_right_eq : splitChild? row27031Orientation.signs box27031_10_gram70_right 0 0 0 10 (-137516423338275) true = box27031_10_gram80_right := by decide +kernel

private def box27031_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram80_left.bind (run row27031Orientation.signs 11 0x4231213032a04230a32073a032a0a270a230a410a310))).map Grid.toRows)
private def box27031_10_gram81_run0 : Option (Grid 12) := box27031_10_gram81_run0Rows.map Grid.ofRows
private theorem box27031_10_gram81_run0_eq : (box27031_10_gram80_left.bind (run row27031Orientation.signs 11 0x4231213032a04230a32073a032a0a270a230a410a310)) = box27031_10_gram81_run0 := by decide +kernel

private theorem box27031_10_gram81_run : box27031_10_gram80_left.bind (run row27031Orientation.signs 11 0x4231213032a04230a32073a032a0a270a230a410a310) = box27031_10_gram81_run0 :=
  box27031_10_gram81_run0_eq

private def box27031_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram81_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram81_left : Option (Grid 12) := box27031_10_gram81_leftRows.map Grid.ofRows
private theorem box27031_10_gram81_left_eq : splitChild? row27031Orientation.signs box27031_10_gram81_run0 0 0 0 7 (139059443395827) false = box27031_10_gram81_left := by decide +kernel

private def box27031_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram81_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram81_right : Option (Grid 12) := box27031_10_gram81_rightRows.map Grid.ofRows
private theorem box27031_10_gram81_right_eq : splitChild? row27031Orientation.signs box27031_10_gram81_run0 0 0 0 7 (139059443395827) true = box27031_10_gram81_right := by decide +kernel

private def box27031_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram81_left.bind (run row27031Orientation.signs 4 0x42a7a470a2704270))).map Grid.toRows)
private def box27031_10_gram82_run0 : Option (Grid 12) := box27031_10_gram82_run0Rows.map Grid.ofRows
private theorem box27031_10_gram82_run0_eq : (box27031_10_gram81_left.bind (run row27031Orientation.signs 4 0x42a7a470a2704270)) = box27031_10_gram82_run0 := by decide +kernel

private theorem box27031_10_gram82_run : box27031_10_gram81_left.bind (run row27031Orientation.signs 4 0x42a7a470a2704270) = box27031_10_gram82_run0 :=
  box27031_10_gram82_run0_eq

def box27031_10_gram82 : Tree 12 := .close 4 0x42a7a470a2704270
private theorem box27031_10_gram82_checked : box27031_10_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram82_run (by decide +kernel)

private def box27031_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram81_right.bind (run row27031Orientation.signs 12 0x7420429792a1a971a130a3209174a2704270714071307320))).map Grid.toRows)
private def box27031_10_gram83_run0 : Option (Grid 12) := box27031_10_gram83_run0Rows.map Grid.ofRows
private theorem box27031_10_gram83_run0_eq : (box27031_10_gram81_right.bind (run row27031Orientation.signs 12 0x7420429792a1a971a130a3209174a2704270714071307320)) = box27031_10_gram83_run0 := by decide +kernel

private theorem box27031_10_gram83_run : box27031_10_gram81_right.bind (run row27031Orientation.signs 12 0x7420429792a1a971a130a3209174a2704270714071307320) = box27031_10_gram83_run0 :=
  box27031_10_gram83_run0_eq

def box27031_10_gram83 : Tree 12 := .close 12 0x7420429792a1a971a130a3209174a2704270714071307320
private theorem box27031_10_gram83_checked : box27031_10_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram83_run (by decide +kernel)

def box27031_10_gram81 : Tree 12 := .split 11 0x4231213032a04230a32073a032a0a270a230a410a310 0 7 (139059443395827) box27031_10_gram82 box27031_10_gram83
private theorem box27031_10_gram81_checked : box27031_10_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram81_run box27031_10_gram81_left_eq box27031_10_gram81_right_eq box27031_10_gram82_checked box27031_10_gram83_checked

private def box27031_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram80_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_10_gram84_run0 : Option (Grid 12) := box27031_10_gram84_run0Rows.map Grid.ofRows
private theorem box27031_10_gram84_run0_eq : (box27031_10_gram80_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_10_gram84_run0 := by decide +kernel

private theorem box27031_10_gram84_run : box27031_10_gram80_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_10_gram84_run0 :=
  box27031_10_gram84_run0_eq

private def box27031_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram84_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram84_left : Option (Grid 12) := box27031_10_gram84_leftRows.map Grid.ofRows
private theorem box27031_10_gram84_left_eq : splitChild? row27031Orientation.signs box27031_10_gram84_run0 0 0 0 7 (139059443395827) false = box27031_10_gram84_left := by decide +kernel

private def box27031_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram84_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram84_right : Option (Grid 12) := box27031_10_gram84_rightRows.map Grid.ofRows
private theorem box27031_10_gram84_right_eq : splitChild? row27031Orientation.signs box27031_10_gram84_run0 0 0 0 7 (139059443395827) true = box27031_10_gram84_right := by decide +kernel

private def box27031_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram84_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram85_run0 : Option (Grid 12) := box27031_10_gram85_run0Rows.map Grid.ofRows
private theorem box27031_10_gram85_run0_eq : (box27031_10_gram84_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram85_run0 := by decide +kernel

private theorem box27031_10_gram85_run : box27031_10_gram84_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram85_run0 :=
  box27031_10_gram85_run0_eq

private def box27031_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram85_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram85_left : Option (Grid 12) := box27031_10_gram85_leftRows.map Grid.ofRows
private theorem box27031_10_gram85_left_eq : splitChild? row27031Orientation.signs box27031_10_gram85_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram85_left := by decide +kernel

private def box27031_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram85_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram85_right : Option (Grid 12) := box27031_10_gram85_rightRows.map Grid.ofRows
private theorem box27031_10_gram85_right_eq : splitChild? row27031Orientation.signs box27031_10_gram85_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram85_right := by decide +kernel

private def box27031_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram85_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140))).map Grid.toRows)
private def box27031_10_gram86_run0 : Option (Grid 12) := box27031_10_gram86_run0Rows.map Grid.ofRows
private theorem box27031_10_gram86_run0_eq : (box27031_10_gram85_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140)) = box27031_10_gram86_run0 := by decide +kernel

private theorem box27031_10_gram86_run : box27031_10_gram85_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140) = box27031_10_gram86_run0 :=
  box27031_10_gram86_run0_eq

def box27031_10_gram86 : Tree 12 := .close 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140
private theorem box27031_10_gram86_checked : box27031_10_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram85_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram86_run (by decide +kernel)

private def box27031_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram85_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_10_gram87_run0 : Option (Grid 12) := box27031_10_gram87_run0Rows.map Grid.ofRows
private theorem box27031_10_gram87_run0_eq : (box27031_10_gram85_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_10_gram87_run0 := by decide +kernel

private theorem box27031_10_gram87_run : box27031_10_gram85_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_10_gram87_run0 :=
  box27031_10_gram87_run0_eq

def box27031_10_gram87 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_10_gram87_checked : box27031_10_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram85_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram87_run (by decide +kernel)

def box27031_10_gram85 : Tree 12 := .split 1 0xa270 4 7 (-139059443395828) box27031_10_gram86 box27031_10_gram87
private theorem box27031_10_gram85_checked : box27031_10_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram84_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram85_run box27031_10_gram85_left_eq box27031_10_gram85_right_eq box27031_10_gram86_checked box27031_10_gram87_checked

private def box27031_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram84_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320))).map Grid.toRows)
private def box27031_10_gram88_run0 : Option (Grid 12) := box27031_10_gram88_run0Rows.map Grid.ofRows
private theorem box27031_10_gram88_run0_eq : (box27031_10_gram84_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320)) = box27031_10_gram88_run0 := by decide +kernel

private theorem box27031_10_gram88_run : box27031_10_gram84_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320) = box27031_10_gram88_run0 :=
  box27031_10_gram88_run0_eq

private def box27031_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram88_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram88_left : Option (Grid 12) := box27031_10_gram88_leftRows.map Grid.ofRows
private theorem box27031_10_gram88_left_eq : splitChild? row27031Orientation.signs box27031_10_gram88_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram88_left := by decide +kernel

private def box27031_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram88_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram88_right : Option (Grid 12) := box27031_10_gram88_rightRows.map Grid.ofRows
private theorem box27031_10_gram88_right_eq : splitChild? row27031Orientation.signs box27031_10_gram88_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram88_right := by decide +kernel

private def box27031_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram88_left.bind (run row27031Orientation.signs 13 0xa094a9749074907292a1a971a4707140a43071949174a3707340))).map Grid.toRows)
private def box27031_10_gram89_run0 : Option (Grid 12) := box27031_10_gram89_run0Rows.map Grid.ofRows
private theorem box27031_10_gram89_run0_eq : (box27031_10_gram88_left.bind (run row27031Orientation.signs 13 0xa094a9749074907292a1a971a4707140a43071949174a3707340)) = box27031_10_gram89_run0 := by decide +kernel

private theorem box27031_10_gram89_run : box27031_10_gram88_left.bind (run row27031Orientation.signs 13 0xa094a9749074907292a1a971a4707140a43071949174a3707340) = box27031_10_gram89_run0 :=
  box27031_10_gram89_run0_eq

def box27031_10_gram89 : Tree 12 := .close 13 0xa094a9749074907292a1a971a4707140a43071949174a3707340
private theorem box27031_10_gram89_checked : box27031_10_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram89_run (by decide +kernel)

private def box27031_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram88_right.bind (run row27031Orientation.signs 7 0xa094a974907292a1a971a4707140))).map Grid.toRows)
private def box27031_10_gram90_run0 : Option (Grid 12) := box27031_10_gram90_run0Rows.map Grid.ofRows
private theorem box27031_10_gram90_run0_eq : (box27031_10_gram88_right.bind (run row27031Orientation.signs 7 0xa094a974907292a1a971a4707140)) = box27031_10_gram90_run0 := by decide +kernel

private theorem box27031_10_gram90_run : box27031_10_gram88_right.bind (run row27031Orientation.signs 7 0xa094a974907292a1a971a4707140) = box27031_10_gram90_run0 :=
  box27031_10_gram90_run0_eq

def box27031_10_gram90 : Tree 12 := .close 7 0xa094a974907292a1a971a4707140
private theorem box27031_10_gram90_checked : box27031_10_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram90_run (by decide +kernel)

def box27031_10_gram88 : Tree 12 := .split 11 0x2130917432a0a430a1307130a320a270734071407320 4 7 (-139059443395828) box27031_10_gram89 box27031_10_gram90
private theorem box27031_10_gram88_checked : box27031_10_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram84_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram88_run box27031_10_gram88_left_eq box27031_10_gram88_right_eq box27031_10_gram89_checked box27031_10_gram90_checked

def box27031_10_gram84 : Tree 12 := .split 1 0xa410 0 7 (139059443395827) box27031_10_gram85 box27031_10_gram88
private theorem box27031_10_gram84_checked : box27031_10_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram84_run box27031_10_gram84_left_eq box27031_10_gram84_right_eq box27031_10_gram85_checked box27031_10_gram88_checked

def box27031_10_gram80 : Tree 12 := .split 0 0x0 0 10 (-137516423338275) box27031_10_gram81 box27031_10_gram84
private theorem box27031_10_gram80_checked : box27031_10_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram70_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram80_run box27031_10_gram80_left_eq box27031_10_gram80_right_eq box27031_10_gram81_checked box27031_10_gram84_checked

def box27031_10_gram70 : Tree 12 := .split 0 0x0 4 7 (-161990188302143) box27031_10_gram71 box27031_10_gram80
private theorem box27031_10_gram70_checked : box27031_10_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram69_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram70_run box27031_10_gram70_left_eq box27031_10_gram70_right_eq box27031_10_gram71_checked box27031_10_gram80_checked

private def box27031_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram69_right.bind (run row27031Orientation.signs 3 0x427373407320))).map Grid.toRows)
private def box27031_10_gram91_run0 : Option (Grid 12) := box27031_10_gram91_run0Rows.map Grid.ofRows
private theorem box27031_10_gram91_run0_eq : (box27031_10_gram69_right.bind (run row27031Orientation.signs 3 0x427373407320)) = box27031_10_gram91_run0 := by decide +kernel

private theorem box27031_10_gram91_run : box27031_10_gram69_right.bind (run row27031Orientation.signs 3 0x427373407320) = box27031_10_gram91_run0 :=
  box27031_10_gram91_run0_eq

private def box27031_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram91_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram91_left : Option (Grid 12) := box27031_10_gram91_leftRows.map Grid.ofRows
private theorem box27031_10_gram91_left_eq : splitChild? row27031Orientation.signs box27031_10_gram91_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram91_left := by decide +kernel

private def box27031_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram91_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram91_right : Option (Grid 12) := box27031_10_gram91_rightRows.map Grid.ofRows
private theorem box27031_10_gram91_right_eq : splitChild? row27031Orientation.signs box27031_10_gram91_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram91_right := by decide +kernel

private def box27031_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram91_left.bind (run row27031Orientation.signs 20 0x21402130421032104297219792312130937491744273217374313270734071307194703232707340))).map Grid.toRows)
private def box27031_10_gram92_run0 : Option (Grid 12) := box27031_10_gram92_run0Rows.map Grid.ofRows
private theorem box27031_10_gram92_run0_eq : (box27031_10_gram91_left.bind (run row27031Orientation.signs 20 0x21402130421032104297219792312130937491744273217374313270734071307194703232707340)) = box27031_10_gram92_run0 := by decide +kernel

private theorem box27031_10_gram92_run : box27031_10_gram91_left.bind (run row27031Orientation.signs 20 0x21402130421032104297219792312130937491744273217374313270734071307194703232707340) = box27031_10_gram92_run0 :=
  box27031_10_gram92_run0_eq

def box27031_10_gram92 : Tree 12 := .close 20 0x21402130421032104297219792312130937491744273217374313270734071307194703232707340
private theorem box27031_10_gram92_checked : box27031_10_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram91_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram92_run (by decide +kernel)

private theorem box27031_10_gram93_run : box27031_10_gram91_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram91_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram91_right

private def box27031_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram91_right 0 0 0 10 (-137516423338275) false).map Grid.toRows)
private def box27031_10_gram93_left : Option (Grid 12) := box27031_10_gram93_leftRows.map Grid.ofRows
private theorem box27031_10_gram93_left_eq : splitChild? row27031Orientation.signs box27031_10_gram91_right 0 0 0 10 (-137516423338275) false = box27031_10_gram93_left := by decide +kernel

private def box27031_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram91_right 0 0 0 10 (-137516423338275) true).map Grid.toRows)
private def box27031_10_gram93_right : Option (Grid 12) := box27031_10_gram93_rightRows.map Grid.ofRows
private theorem box27031_10_gram93_right_eq : splitChild? row27031Orientation.signs box27031_10_gram91_right 0 0 0 10 (-137516423338275) true = box27031_10_gram93_right := by decide +kernel

private def box27031_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram93_left.bind (run row27031Orientation.signs 20 0x31202140421021433240429792a14231213091a4a97432a021a0a430a130a320a270a230a410a310))).map Grid.toRows)
private def box27031_10_gram94_run0 : Option (Grid 12) := box27031_10_gram94_run0Rows.map Grid.ofRows
private theorem box27031_10_gram94_run0_eq : (box27031_10_gram93_left.bind (run row27031Orientation.signs 20 0x31202140421021433240429792a14231213091a4a97432a021a0a430a130a320a270a230a410a310)) = box27031_10_gram94_run0 := by decide +kernel

private theorem box27031_10_gram94_run : box27031_10_gram93_left.bind (run row27031Orientation.signs 20 0x31202140421021433240429792a14231213091a4a97432a021a0a430a130a320a270a230a410a310) = box27031_10_gram94_run0 :=
  box27031_10_gram94_run0_eq

def box27031_10_gram94 : Tree 12 := .close 20 0x31202140421021433240429792a14231213091a4a97432a021a0a430a130a320a270a230a410a310
private theorem box27031_10_gram94_checked : box27031_10_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram93_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram94_run (by decide +kernel)

private def box27031_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram93_right.bind (run row27031Orientation.signs 2 0xa410a310))).map Grid.toRows)
private def box27031_10_gram95_run0 : Option (Grid 12) := box27031_10_gram95_run0Rows.map Grid.ofRows
private theorem box27031_10_gram95_run0_eq : (box27031_10_gram93_right.bind (run row27031Orientation.signs 2 0xa410a310)) = box27031_10_gram95_run0 := by decide +kernel

private theorem box27031_10_gram95_run : box27031_10_gram93_right.bind (run row27031Orientation.signs 2 0xa410a310) = box27031_10_gram95_run0 :=
  box27031_10_gram95_run0_eq

private def box27031_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram95_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram95_left : Option (Grid 12) := box27031_10_gram95_leftRows.map Grid.ofRows
private theorem box27031_10_gram95_left_eq : splitChild? row27031Orientation.signs box27031_10_gram95_run0 0 0 0 7 (184920933208458) false = box27031_10_gram95_left := by decide +kernel

private def box27031_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram95_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram95_right : Option (Grid 12) := box27031_10_gram95_rightRows.map Grid.ofRows
private theorem box27031_10_gram95_right_eq : splitChild? row27031Orientation.signs box27031_10_gram95_run0 0 0 0 7 (184920933208458) true = box27031_10_gram95_right := by decide +kernel

private def box27031_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram95_left.bind (run row27031Orientation.signs 14 0x429792a142312130a97432a0a430a130a320917432a021a0a2707140))).map Grid.toRows)
private def box27031_10_gram96_run0 : Option (Grid 12) := box27031_10_gram96_run0Rows.map Grid.ofRows
private theorem box27031_10_gram96_run0_eq : (box27031_10_gram95_left.bind (run row27031Orientation.signs 14 0x429792a142312130a97432a0a430a130a320917432a021a0a2707140)) = box27031_10_gram96_run0 := by decide +kernel

private theorem box27031_10_gram96_run : box27031_10_gram95_left.bind (run row27031Orientation.signs 14 0x429792a142312130a97432a0a430a130a320917432a021a0a2707140) = box27031_10_gram96_run0 :=
  box27031_10_gram96_run0_eq

private def box27031_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram96_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram96_left : Option (Grid 12) := box27031_10_gram96_leftRows.map Grid.ofRows
private theorem box27031_10_gram96_left_eq : splitChild? row27031Orientation.signs box27031_10_gram96_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram96_left := by decide +kernel

private def box27031_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram96_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram96_right : Option (Grid 12) := box27031_10_gram96_rightRows.map Grid.ofRows
private theorem box27031_10_gram96_right_eq : splitChild? row27031Orientation.signs box27031_10_gram96_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram96_right := by decide +kernel

private def box27031_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram96_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_10_gram97_run0 : Option (Grid 12) := box27031_10_gram97_run0Rows.map Grid.ofRows
private theorem box27031_10_gram97_run0_eq : (box27031_10_gram96_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_10_gram97_run0 := by decide +kernel

private theorem box27031_10_gram97_run : box27031_10_gram96_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_10_gram97_run0 :=
  box27031_10_gram97_run0_eq

def box27031_10_gram97 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_10_gram97_checked : box27031_10_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram96_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram97_run (by decide +kernel)

private def box27031_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram96_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47142707140))).map Grid.toRows)
private def box27031_10_gram98_run0 : Option (Grid 12) := box27031_10_gram98_run0Rows.map Grid.ofRows
private theorem box27031_10_gram98_run0_eq : (box27031_10_gram96_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47142707140)) = box27031_10_gram98_run0 := by decide +kernel

private theorem box27031_10_gram98_run : box27031_10_gram96_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47142707140) = box27031_10_gram98_run0 :=
  box27031_10_gram98_run0_eq

def box27031_10_gram98 : Tree 12 := .close 8 0x429792a4a97492a1a971a47142707140
private theorem box27031_10_gram98_checked : box27031_10_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram96_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram98_run (by decide +kernel)

def box27031_10_gram96 : Tree 12 := .split 14 0x429792a142312130a97432a0a430a130a320917432a021a0a2707140 4 7 (-139059443395828) box27031_10_gram97 box27031_10_gram98
private theorem box27031_10_gram96_checked : box27031_10_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram95_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram96_run box27031_10_gram96_left_eq box27031_10_gram96_right_eq box27031_10_gram97_checked box27031_10_gram98_checked

private def box27031_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram95_right.bind (run row27031Orientation.signs 18 0x432121402130429792a1a971423132a0a1302130a320917421a0a2703270734071307320))).map Grid.toRows)
private def box27031_10_gram99_run0 : Option (Grid 12) := box27031_10_gram99_run0Rows.map Grid.ofRows
private theorem box27031_10_gram99_run0_eq : (box27031_10_gram95_right.bind (run row27031Orientation.signs 18 0x432121402130429792a1a971423132a0a1302130a320917421a0a2703270734071307320)) = box27031_10_gram99_run0 := by decide +kernel

private theorem box27031_10_gram99_run : box27031_10_gram95_right.bind (run row27031Orientation.signs 18 0x432121402130429792a1a971423132a0a1302130a320917421a0a2703270734071307320) = box27031_10_gram99_run0 :=
  box27031_10_gram99_run0_eq

def box27031_10_gram99 : Tree 12 := .close 18 0x432121402130429792a1a971423132a0a1302130a320917421a0a2703270734071307320
private theorem box27031_10_gram99_checked : box27031_10_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram95_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram99_run (by decide +kernel)

def box27031_10_gram95 : Tree 12 := .split 2 0xa410a310 0 7 (184920933208458) box27031_10_gram96 box27031_10_gram99
private theorem box27031_10_gram95_checked : box27031_10_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram93_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram95_run box27031_10_gram95_left_eq box27031_10_gram95_right_eq box27031_10_gram96_checked box27031_10_gram99_checked

def box27031_10_gram93 : Tree 12 := .split 0 0x0 0 10 (-137516423338275) box27031_10_gram94 box27031_10_gram95
private theorem box27031_10_gram93_checked : box27031_10_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram91_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram93_run box27031_10_gram93_left_eq box27031_10_gram93_right_eq box27031_10_gram94_checked box27031_10_gram95_checked

def box27031_10_gram91 : Tree 12 := .split 3 0x427373407320 4 7 (-161990188302143) box27031_10_gram92 box27031_10_gram93
private theorem box27031_10_gram91_checked : box27031_10_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram69_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram91_run box27031_10_gram91_left_eq box27031_10_gram91_right_eq box27031_10_gram92_checked box27031_10_gram93_checked

def box27031_10_gram69 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box27031_10_gram70 box27031_10_gram91
private theorem box27031_10_gram69_checked : box27031_10_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram69_run box27031_10_gram69_left_eq box27031_10_gram69_right_eq box27031_10_gram70_checked box27031_10_gram91_checked

def box27031_10_gram63 : Tree 12 := .split 1 0x7194 0 10 (-160961508263775) box27031_10_gram64 box27031_10_gram69
private theorem box27031_10_gram63_checked : box27031_10_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram63_run box27031_10_gram63_left_eq box27031_10_gram63_right_eq box27031_10_gram64_checked box27031_10_gram69_checked

private theorem box27031_10_gram100_run : box27031_10_gram62_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram62_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram62_right

private def box27031_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram62_right 0 0 0 10 (-160961508263775) false).map Grid.toRows)
private def box27031_10_gram100_left : Option (Grid 12) := box27031_10_gram100_leftRows.map Grid.ofRows
private theorem box27031_10_gram100_left_eq : splitChild? row27031Orientation.signs box27031_10_gram62_right 0 0 0 10 (-160961508263775) false = box27031_10_gram100_left := by decide +kernel

private def box27031_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram62_right 0 0 0 10 (-160961508263775) true).map Grid.toRows)
private def box27031_10_gram100_right : Option (Grid 12) := box27031_10_gram100_rightRows.map Grid.ofRows
private theorem box27031_10_gram100_right_eq : splitChild? row27031Orientation.signs box27031_10_gram62_right 0 0 0 10 (-160961508263775) true = box27031_10_gram100_right := by decide +kernel

private def box27031_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram100_left.bind (run row27031Orientation.signs 16 0x423121303250521042302130321042a72150a23050a1a341a431a130a320a410))).map Grid.toRows)
private def box27031_10_gram101_run0 : Option (Grid 12) := box27031_10_gram101_run0Rows.map Grid.ofRows
private theorem box27031_10_gram101_run0_eq : (box27031_10_gram100_left.bind (run row27031Orientation.signs 16 0x423121303250521042302130321042a72150a23050a1a341a431a130a320a410)) = box27031_10_gram101_run0 := by decide +kernel

private theorem box27031_10_gram101_run : box27031_10_gram100_left.bind (run row27031Orientation.signs 16 0x423121303250521042302130321042a72150a23050a1a341a431a130a320a410) = box27031_10_gram101_run0 :=
  box27031_10_gram101_run0_eq

private def box27031_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram101_run0 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box27031_10_gram101_left : Option (Grid 12) := box27031_10_gram101_leftRows.map Grid.ofRows
private theorem box27031_10_gram101_left_eq : splitChild? row27031Orientation.signs box27031_10_gram101_run0 0 0 0 7 (161990188302143) false = box27031_10_gram101_left := by decide +kernel

private def box27031_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram101_run0 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box27031_10_gram101_right : Option (Grid 12) := box27031_10_gram101_rightRows.map Grid.ofRows
private theorem box27031_10_gram101_right_eq : splitChild? row27031Orientation.signs box27031_10_gram101_run0 0 0 0 7 (161990188302143) true = box27031_10_gram101_right := by decide +kernel

private def box27031_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram101_left.bind (run row27031Orientation.signs 6 0xa47274a1a471427071407120))).map Grid.toRows)
private def box27031_10_gram102_run0 : Option (Grid 12) := box27031_10_gram102_run0Rows.map Grid.ofRows
private theorem box27031_10_gram102_run0_eq : (box27031_10_gram101_left.bind (run row27031Orientation.signs 6 0xa47274a1a471427071407120)) = box27031_10_gram102_run0 := by decide +kernel

private theorem box27031_10_gram102_run : box27031_10_gram101_left.bind (run row27031Orientation.signs 6 0xa47274a1a471427071407120) = box27031_10_gram102_run0 :=
  box27031_10_gram102_run0_eq

def box27031_10_gram102 : Tree 12 := .close 6 0xa47274a1a471427071407120
private theorem box27031_10_gram102_checked : box27031_10_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram101_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram102_run (by decide +kernel)

private def box27031_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram101_right.bind (run row27031Orientation.signs 2 0x10a5a072))).map Grid.toRows)
private def box27031_10_gram103_run0 : Option (Grid 12) := box27031_10_gram103_run0Rows.map Grid.ofRows
private theorem box27031_10_gram103_run0_eq : (box27031_10_gram101_right.bind (run row27031Orientation.signs 2 0x10a5a072)) = box27031_10_gram103_run0 := by decide +kernel

private theorem box27031_10_gram103_run : box27031_10_gram101_right.bind (run row27031Orientation.signs 2 0x10a5a072) = box27031_10_gram103_run0 :=
  box27031_10_gram103_run0_eq

def box27031_10_gram103 : Tree 12 := .close 2 0x10a5a072
private theorem box27031_10_gram103_checked : box27031_10_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram101_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram103_run (by decide +kernel)

def box27031_10_gram101 : Tree 12 := .split 16 0x423121303250521042302130321042a72150a23050a1a341a431a130a320a410 0 7 (161990188302143) box27031_10_gram102 box27031_10_gram103
private theorem box27031_10_gram101_checked : box27031_10_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram100_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram101_run box27031_10_gram101_left_eq box27031_10_gram101_right_eq box27031_10_gram102_checked box27031_10_gram103_checked

private def box27031_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram100_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_10_gram104_run0 : Option (Grid 12) := box27031_10_gram104_run0Rows.map Grid.ofRows
private theorem box27031_10_gram104_run0_eq : (box27031_10_gram100_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_10_gram104_run0 := by decide +kernel

private theorem box27031_10_gram104_run : box27031_10_gram100_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_10_gram104_run0 :=
  box27031_10_gram104_run0_eq

private def box27031_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram104_run0 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box27031_10_gram104_left : Option (Grid 12) := box27031_10_gram104_leftRows.map Grid.ofRows
private theorem box27031_10_gram104_left_eq : splitChild? row27031Orientation.signs box27031_10_gram104_run0 0 0 0 7 (161990188302143) false = box27031_10_gram104_left := by decide +kernel

private def box27031_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram104_run0 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box27031_10_gram104_right : Option (Grid 12) := box27031_10_gram104_rightRows.map Grid.ofRows
private theorem box27031_10_gram104_right_eq : splitChild? row27031Orientation.signs box27031_10_gram104_run0 0 0 0 7 (161990188302143) true = box27031_10_gram104_right := by decide +kernel

private def box27031_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram104_left.bind (run row27031Orientation.signs 2 0x7120a270))).map Grid.toRows)
private def box27031_10_gram105_run0 : Option (Grid 12) := box27031_10_gram105_run0Rows.map Grid.ofRows
private theorem box27031_10_gram105_run0_eq : (box27031_10_gram104_left.bind (run row27031Orientation.signs 2 0x7120a270)) = box27031_10_gram105_run0 := by decide +kernel

private theorem box27031_10_gram105_run : box27031_10_gram104_left.bind (run row27031Orientation.signs 2 0x7120a270) = box27031_10_gram105_run0 :=
  box27031_10_gram105_run0_eq

private def box27031_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram105_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram105_left : Option (Grid 12) := box27031_10_gram105_leftRows.map Grid.ofRows
private theorem box27031_10_gram105_left_eq : splitChild? row27031Orientation.signs box27031_10_gram105_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram105_left := by decide +kernel

private def box27031_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram105_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram105_right : Option (Grid 12) := box27031_10_gram105_rightRows.map Grid.ofRows
private theorem box27031_10_gram105_right_eq : splitChild? row27031Orientation.signs box27031_10_gram105_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram105_right := by decide +kernel

private theorem box27031_10_gram106_run : box27031_10_gram105_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram105_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram105_left

private def box27031_10_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram105_left 0 0 0 10 (-137516423338275) false).map Grid.toRows)
private def box27031_10_gram106_left : Option (Grid 12) := box27031_10_gram106_leftRows.map Grid.ofRows
private theorem box27031_10_gram106_left_eq : splitChild? row27031Orientation.signs box27031_10_gram105_left 0 0 0 10 (-137516423338275) false = box27031_10_gram106_left := by decide +kernel

private def box27031_10_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram105_left 0 0 0 10 (-137516423338275) true).map Grid.toRows)
private def box27031_10_gram106_right : Option (Grid 12) := box27031_10_gram106_rightRows.map Grid.ofRows
private theorem box27031_10_gram106_right_eq : splitChild? row27031Orientation.signs box27031_10_gram105_left 0 0 0 10 (-137516423338275) true = box27031_10_gram106_right := by decide +kernel

private def box27031_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram106_left.bind (run row27031Orientation.signs 10 0x4321427021404230213042a732a0a470a230a310))).map Grid.toRows)
private def box27031_10_gram107_run0 : Option (Grid 12) := box27031_10_gram107_run0Rows.map Grid.ofRows
private theorem box27031_10_gram107_run0_eq : (box27031_10_gram106_left.bind (run row27031Orientation.signs 10 0x4321427021404230213042a732a0a470a230a310)) = box27031_10_gram107_run0 := by decide +kernel

private theorem box27031_10_gram107_run : box27031_10_gram106_left.bind (run row27031Orientation.signs 10 0x4321427021404230213042a732a0a470a230a310) = box27031_10_gram107_run0 :=
  box27031_10_gram107_run0_eq

def box27031_10_gram107 : Tree 12 := .close 10 0x4321427021404230213042a732a0a470a230a310
private theorem box27031_10_gram107_checked : box27031_10_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram106_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram107_run (by decide +kernel)

private def box27031_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram106_right.bind (run row27031Orientation.signs 10 0x7042423132a04230213042a7a34132a0a470a270))).map Grid.toRows)
private def box27031_10_gram108_run0 : Option (Grid 12) := box27031_10_gram108_run0Rows.map Grid.ofRows
private theorem box27031_10_gram108_run0_eq : (box27031_10_gram106_right.bind (run row27031Orientation.signs 10 0x7042423132a04230213042a7a34132a0a470a270)) = box27031_10_gram108_run0 := by decide +kernel

private theorem box27031_10_gram108_run : box27031_10_gram106_right.bind (run row27031Orientation.signs 10 0x7042423132a04230213042a7a34132a0a470a270) = box27031_10_gram108_run0 :=
  box27031_10_gram108_run0_eq

def box27031_10_gram108 : Tree 12 := .close 10 0x7042423132a04230213042a7a34132a0a470a270
private theorem box27031_10_gram108_checked : box27031_10_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram106_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram108_run (by decide +kernel)

def box27031_10_gram106 : Tree 12 := .split 0 0x0 0 10 (-137516423338275) box27031_10_gram107 box27031_10_gram108
private theorem box27031_10_gram106_checked : box27031_10_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram105_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram106_run box27031_10_gram106_left_eq box27031_10_gram106_right_eq box27031_10_gram107_checked box27031_10_gram108_checked

private def box27031_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram105_right.bind (run row27031Orientation.signs 10 0x721021a7a173714373407140a23073a0a340a470))).map Grid.toRows)
private def box27031_10_gram109_run0 : Option (Grid 12) := box27031_10_gram109_run0Rows.map Grid.ofRows
private theorem box27031_10_gram109_run0_eq : (box27031_10_gram105_right.bind (run row27031Orientation.signs 10 0x721021a7a173714373407140a23073a0a340a470)) = box27031_10_gram109_run0 := by decide +kernel

private theorem box27031_10_gram109_run : box27031_10_gram105_right.bind (run row27031Orientation.signs 10 0x721021a7a173714373407140a23073a0a340a470) = box27031_10_gram109_run0 :=
  box27031_10_gram109_run0_eq

def box27031_10_gram109 : Tree 12 := .close 10 0x721021a7a173714373407140a23073a0a340a470
private theorem box27031_10_gram109_checked : box27031_10_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram109_run (by decide +kernel)

def box27031_10_gram105 : Tree 12 := .split 2 0x7120a270 4 7 (-70267208676881) box27031_10_gram106 box27031_10_gram109
private theorem box27031_10_gram105_checked : box27031_10_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram104_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram105_run box27031_10_gram105_left_eq box27031_10_gram105_right_eq box27031_10_gram106_checked box27031_10_gram109_checked

private def box27031_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram104_right.bind (run row27031Orientation.signs 3 0xa320a2707320))).map Grid.toRows)
private def box27031_10_gram110_run0 : Option (Grid 12) := box27031_10_gram110_run0Rows.map Grid.ofRows
private theorem box27031_10_gram110_run0_eq : (box27031_10_gram104_right.bind (run row27031Orientation.signs 3 0xa320a2707320)) = box27031_10_gram110_run0 := by decide +kernel

private theorem box27031_10_gram110_run : box27031_10_gram104_right.bind (run row27031Orientation.signs 3 0xa320a2707320) = box27031_10_gram110_run0 :=
  box27031_10_gram110_run0_eq

private def box27031_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram110_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram110_left : Option (Grid 12) := box27031_10_gram110_leftRows.map Grid.ofRows
private theorem box27031_10_gram110_left_eq : splitChild? row27031Orientation.signs box27031_10_gram110_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram110_left := by decide +kernel

private def box27031_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram110_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram110_right : Option (Grid 12) := box27031_10_gram110_rightRows.map Grid.ofRows
private theorem box27031_10_gram110_right_eq : splitChild? row27031Orientation.signs box27031_10_gram110_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram110_right := by decide +kernel

private theorem box27031_10_gram111_run : box27031_10_gram110_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram110_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram110_left

private def box27031_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram110_left 0 0 0 10 (-137516423338275) false).map Grid.toRows)
private def box27031_10_gram111_left : Option (Grid 12) := box27031_10_gram111_leftRows.map Grid.ofRows
private theorem box27031_10_gram111_left_eq : splitChild? row27031Orientation.signs box27031_10_gram110_left 0 0 0 10 (-137516423338275) false = box27031_10_gram111_left := by decide +kernel

private def box27031_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram110_left 0 0 0 10 (-137516423338275) true).map Grid.toRows)
private def box27031_10_gram111_right : Option (Grid 12) := box27031_10_gram111_rightRows.map Grid.ofRows
private theorem box27031_10_gram111_right_eq : splitChild? row27031Orientation.signs box27031_10_gram110_left 0 0 0 10 (-137516423338275) true = box27031_10_gram111_right := by decide +kernel

private def box27031_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram111_left.bind (run row27031Orientation.signs 15 0x2140213042103210214342314230213042a732a0a430a230a320a410a310))).map Grid.toRows)
private def box27031_10_gram112_run0 : Option (Grid 12) := box27031_10_gram112_run0Rows.map Grid.ofRows
private theorem box27031_10_gram112_run0_eq : (box27031_10_gram111_left.bind (run row27031Orientation.signs 15 0x2140213042103210214342314230213042a732a0a430a230a320a410a310)) = box27031_10_gram112_run0 := by decide +kernel

private theorem box27031_10_gram112_run : box27031_10_gram111_left.bind (run row27031Orientation.signs 15 0x2140213042103210214342314230213042a732a0a430a230a320a410a310) = box27031_10_gram112_run0 :=
  box27031_10_gram112_run0_eq

def box27031_10_gram112 : Tree 12 := .close 15 0x2140213042103210214342314230213042a732a0a430a230a320a410a310
private theorem box27031_10_gram112_checked : box27031_10_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram111_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram112_run (by decide +kernel)

private def box27031_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram111_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_10_gram113_run0 : Option (Grid 12) := box27031_10_gram113_run0Rows.map Grid.ofRows
private theorem box27031_10_gram113_run0_eq : (box27031_10_gram111_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_10_gram113_run0 := by decide +kernel

private theorem box27031_10_gram113_run : box27031_10_gram111_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_10_gram113_run0 :=
  box27031_10_gram113_run0_eq

private def box27031_10_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram113_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram113_left : Option (Grid 12) := box27031_10_gram113_leftRows.map Grid.ofRows
private theorem box27031_10_gram113_left_eq : splitChild? row27031Orientation.signs box27031_10_gram113_run0 0 0 0 7 (184920933208458) false = box27031_10_gram113_left := by decide +kernel

private def box27031_10_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram113_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram113_right : Option (Grid 12) := box27031_10_gram113_rightRows.map Grid.ofRows
private theorem box27031_10_gram113_right_eq : splitChild? row27031Orientation.signs box27031_10_gram113_run0 0 0 0 7 (184920933208458) true = box27031_10_gram113_right := by decide +kernel

private def box27031_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram113_left.bind (run row27031Orientation.signs 16 0x927492a1a97174a042a021a0a470a1309174a074a471a370a270734071407130))).map Grid.toRows)
private def box27031_10_gram114_run0 : Option (Grid 12) := box27031_10_gram114_run0Rows.map Grid.ofRows
private theorem box27031_10_gram114_run0_eq : (box27031_10_gram113_left.bind (run row27031Orientation.signs 16 0x927492a1a97174a042a021a0a470a1309174a074a471a370a270734071407130)) = box27031_10_gram114_run0 := by decide +kernel

private theorem box27031_10_gram114_run : box27031_10_gram113_left.bind (run row27031Orientation.signs 16 0x927492a1a97174a042a021a0a470a1309174a074a471a370a270734071407130) = box27031_10_gram114_run0 :=
  box27031_10_gram114_run0_eq

def box27031_10_gram114 : Tree 12 := .close 16 0x927492a1a97174a042a021a0a470a1309174a074a471a370a270734071407130
private theorem box27031_10_gram114_checked : box27031_10_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram113_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram114_run (by decide +kernel)

private def box27031_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram113_right.bind (run row27031Orientation.signs 20 0x72407420429792a14231a13021304210a974917432a0a43071302130a32073a032a0a27071407320))).map Grid.toRows)
private def box27031_10_gram115_run0 : Option (Grid 12) := box27031_10_gram115_run0Rows.map Grid.ofRows
private theorem box27031_10_gram115_run0_eq : (box27031_10_gram113_right.bind (run row27031Orientation.signs 20 0x72407420429792a14231a13021304210a974917432a0a43071302130a32073a032a0a27071407320)) = box27031_10_gram115_run0 := by decide +kernel

private theorem box27031_10_gram115_run : box27031_10_gram113_right.bind (run row27031Orientation.signs 20 0x72407420429792a14231a13021304210a974917432a0a43071302130a32073a032a0a27071407320) = box27031_10_gram115_run0 :=
  box27031_10_gram115_run0_eq

def box27031_10_gram115 : Tree 12 := .close 20 0x72407420429792a14231a13021304210a974917432a0a43071302130a32073a032a0a27071407320
private theorem box27031_10_gram115_checked : box27031_10_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram113_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram115_run (by decide +kernel)

def box27031_10_gram113 : Tree 12 := .split 4 0x73a0a130a410a310 0 7 (184920933208458) box27031_10_gram114 box27031_10_gram115
private theorem box27031_10_gram113_checked : box27031_10_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram111_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram113_run box27031_10_gram113_left_eq box27031_10_gram113_right_eq box27031_10_gram114_checked box27031_10_gram115_checked

def box27031_10_gram111 : Tree 12 := .split 0 0x0 0 10 (-137516423338275) box27031_10_gram112 box27031_10_gram113
private theorem box27031_10_gram111_checked : box27031_10_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram110_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram111_run box27031_10_gram111_left_eq box27031_10_gram111_right_eq box27031_10_gram112_checked box27031_10_gram113_checked

private def box27031_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram110_right.bind (run row27031Orientation.signs 8 0x704242314230213042a732a0a340a470))).map Grid.toRows)
private def box27031_10_gram116_run0 : Option (Grid 12) := box27031_10_gram116_run0Rows.map Grid.ofRows
private theorem box27031_10_gram116_run0_eq : (box27031_10_gram110_right.bind (run row27031Orientation.signs 8 0x704242314230213042a732a0a340a470)) = box27031_10_gram116_run0 := by decide +kernel

private theorem box27031_10_gram116_run : box27031_10_gram110_right.bind (run row27031Orientation.signs 8 0x704242314230213042a732a0a340a470) = box27031_10_gram116_run0 :=
  box27031_10_gram116_run0_eq

def box27031_10_gram116 : Tree 12 := .close 8 0x704242314230213042a732a0a340a470
private theorem box27031_10_gram116_checked : box27031_10_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram110_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram116_run (by decide +kernel)

def box27031_10_gram110 : Tree 12 := .split 3 0xa320a2707320 4 7 (-70267208676881) box27031_10_gram111 box27031_10_gram116
private theorem box27031_10_gram110_checked : box27031_10_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram104_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram110_run box27031_10_gram110_left_eq box27031_10_gram110_right_eq box27031_10_gram111_checked box27031_10_gram116_checked

def box27031_10_gram104 : Tree 12 := .split 1 0xa410 0 7 (161990188302143) box27031_10_gram105 box27031_10_gram110
private theorem box27031_10_gram104_checked : box27031_10_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram100_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram104_run box27031_10_gram104_left_eq box27031_10_gram104_right_eq box27031_10_gram105_checked box27031_10_gram110_checked

def box27031_10_gram100 : Tree 12 := .split 0 0x0 0 10 (-160961508263775) box27031_10_gram101 box27031_10_gram104
private theorem box27031_10_gram100_checked : box27031_10_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram100_run box27031_10_gram100_left_eq box27031_10_gram100_right_eq box27031_10_gram101_checked box27031_10_gram104_checked

def box27031_10_gram62 : Tree 12 := .split 1 0x7320 4 7 (-116128698489512) box27031_10_gram63 box27031_10_gram100
theorem box27031_10_gram62_checked : box27031_10_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram62_run box27031_10_gram62_left_eq box27031_10_gram62_right_eq box27031_10_gram63_checked box27031_10_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
