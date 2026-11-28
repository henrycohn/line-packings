module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27943_6_start : Option (Grid 12) := box27943_6_startRows.map Grid.ofRows
private theorem box27943_6_start_eq : (some (angleStart row27943Pattern row27943Cuts (206004498580110, 206373934487043))) = box27943_6_start := by decide +kernel

private def box27943_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_start.bind (run row27943Orientation.signs 9 0x2130321091a32130321063a996a5a395b781))).map Grid.toRows)
private def box27943_6_gram0_run0 : Option (Grid 12) := box27943_6_gram0_run0Rows.map Grid.ofRows
private theorem box27943_6_gram0_run0_eq : (box27943_6_start.bind (run row27943Orientation.signs 9 0x2130321091a32130321063a996a5a395b781)) = box27943_6_gram0_run0 := by decide +kernel

private theorem box27943_6_gram0_run : box27943_6_start.bind (run row27943Orientation.signs 9 0x2130321091a32130321063a996a5a395b781) = box27943_6_gram0_run0 :=
  box27943_6_gram0_run0_eq

private def box27943_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram0_run0 0 0 3 11 (-113219021286511) false).map Grid.toRows)
private def box27943_6_gram0_left : Option (Grid 12) := box27943_6_gram0_leftRows.map Grid.ofRows
private theorem box27943_6_gram0_left_eq : splitChild? row27943Orientation.signs box27943_6_gram0_run0 0 0 3 11 (-113219021286511) false = box27943_6_gram0_left := by decide +kernel

private def box27943_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram0_run0 0 0 3 11 (-113219021286511) true).map Grid.toRows)
private def box27943_6_gram0_right : Option (Grid 12) := box27943_6_gram0_rightRows.map Grid.ofRows
private theorem box27943_6_gram0_right_eq : splitChild? row27943Orientation.signs box27943_6_gram0_run0 0 0 3 11 (-113219021286511) true = box27943_6_gram0_right := by decide +kernel

private def box27943_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3))).map Grid.toRows)
private def box27943_6_gram1_run0 : Option (Grid 12) := box27943_6_gram1_run0Rows.map Grid.ofRows
private theorem box27943_6_gram1_run0_eq : (box27943_6_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3)) = box27943_6_gram1_run0 := by decide +kernel

private theorem box27943_6_gram1_run : box27943_6_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3) = box27943_6_gram1_run0 :=
  box27943_6_gram1_run0_eq

private def box27943_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram1_run0 0 0 1 11 (75372829849201) false).map Grid.toRows)
private def box27943_6_gram1_left : Option (Grid 12) := box27943_6_gram1_leftRows.map Grid.ofRows
private theorem box27943_6_gram1_left_eq : splitChild? row27943Orientation.signs box27943_6_gram1_run0 0 0 1 11 (75372829849201) false = box27943_6_gram1_left := by decide +kernel

private def box27943_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram1_run0 0 0 1 11 (75372829849201) true).map Grid.toRows)
private def box27943_6_gram1_right : Option (Grid 12) := box27943_6_gram1_rightRows.map Grid.ofRows
private theorem box27943_6_gram1_right_eq : splitChild? row27943Orientation.signs box27943_6_gram1_run0 0 0 1 11 (75372829849201) true = box27943_6_gram1_right := by decide +kernel

private theorem box27943_6_gram2_run : box27943_6_gram1_left.bind (run row27943Orientation.signs 0 0x0) = box27943_6_gram1_left :=
  run_from_zero row27943Orientation.signs 0 box27943_6_gram1_left

private def box27943_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram1_left 0 0 3 11 (-159796477886777) false).map Grid.toRows)
private def box27943_6_gram2_left : Option (Grid 12) := box27943_6_gram2_leftRows.map Grid.ofRows
private theorem box27943_6_gram2_left_eq : splitChild? row27943Orientation.signs box27943_6_gram1_left 0 0 3 11 (-159796477886777) false = box27943_6_gram2_left := by decide +kernel

private def box27943_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram1_left 0 0 3 11 (-159796477886777) true).map Grid.toRows)
private def box27943_6_gram2_right : Option (Grid 12) := box27943_6_gram2_rightRows.map Grid.ofRows
private theorem box27943_6_gram2_right_eq : splitChild? row27943Orientation.signs box27943_6_gram1_left 0 0 3 11 (-159796477886777) true = box27943_6_gram2_right := by decide +kernel

private def box27943_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27943_6_gram3_run0 : Option (Grid 12) := box27943_6_gram3_run0Rows.map Grid.ofRows
private theorem box27943_6_gram3_run0_eq : (box27943_6_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3)) = box27943_6_gram3_run0 := by decide +kernel

private theorem box27943_6_gram3_run : box27943_6_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3) = box27943_6_gram3_run0 :=
  box27943_6_gram3_run0_eq

private def box27943_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram3_run0 0 0 1 11 (47212717115687) false).map Grid.toRows)
private def box27943_6_gram3_left : Option (Grid 12) := box27943_6_gram3_leftRows.map Grid.ofRows
private theorem box27943_6_gram3_left_eq : splitChild? row27943Orientation.signs box27943_6_gram3_run0 0 0 1 11 (47212717115687) false = box27943_6_gram3_left := by decide +kernel

private def box27943_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram3_run0 0 0 1 11 (47212717115687) true).map Grid.toRows)
private def box27943_6_gram3_right : Option (Grid 12) := box27943_6_gram3_rightRows.map Grid.ofRows
private theorem box27943_6_gram3_right_eq : splitChild? row27943Orientation.signs box27943_6_gram3_run0 0 0 1 11 (47212717115687) true = box27943_6_gram3_right := by decide +kernel

private def box27943_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b5b031))).map Grid.toRows)
private def box27943_6_gram4_run0 : Option (Grid 12) := box27943_6_gram4_run0Rows.map Grid.ofRows
private theorem box27943_6_gram4_run0_eq : (box27943_6_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b5b031)) = box27943_6_gram4_run0 := by decide +kernel

private theorem box27943_6_gram4_run : box27943_6_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b5b031) = box27943_6_gram4_run0 :=
  box27943_6_gram4_run0_eq

private def box27943_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram4_run0 0 0 3 11 (-183085206186910) false).map Grid.toRows)
private def box27943_6_gram4_left : Option (Grid 12) := box27943_6_gram4_leftRows.map Grid.ofRows
private theorem box27943_6_gram4_left_eq : splitChild? row27943Orientation.signs box27943_6_gram4_run0 0 0 3 11 (-183085206186910) false = box27943_6_gram4_left := by decide +kernel

private def box27943_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram4_run0 0 0 3 11 (-183085206186910) true).map Grid.toRows)
private def box27943_6_gram4_right : Option (Grid 12) := box27943_6_gram4_rightRows.map Grid.ofRows
private theorem box27943_6_gram4_right_eq : splitChild? row27943Orientation.signs box27943_6_gram4_run0 0 0 3 11 (-183085206186910) true = box27943_6_gram4_right := by decide +kernel

private def box27943_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram4_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_6_gram5_run0 : Option (Grid 12) := box27943_6_gram5_run0Rows.map Grid.ofRows
private theorem box27943_6_gram5_run0_eq : (box27943_6_gram4_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_6_gram5_run0 := by decide +kernel

private theorem box27943_6_gram5_run : box27943_6_gram4_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_6_gram5_run0 :=
  box27943_6_gram5_run0_eq

def box27943_6_gram5 : Tree 12 := .close 1 0xb031
private theorem box27943_6_gram5_checked : box27943_6_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27943_6_gram5_run (by decide +kernel)

private def box27943_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram4_right.bind (run row27943Orientation.signs 32 0xa53232b152312130321032b9b32192b02130321092a632a6b083a25352b180b192812130321032a69283b083a25382b180b12130321032a6a253968121b0321063b99183b0838091968121b098b391b3b083))).map Grid.toRows)
private def box27943_6_gram6_run0 : Option (Grid 12) := box27943_6_gram6_run0Rows.map Grid.ofRows
private theorem box27943_6_gram6_run0_eq : (box27943_6_gram4_right.bind (run row27943Orientation.signs 32 0xa53232b152312130321032b9b32192b02130321092a632a6b083a25352b180b192812130321032a69283b083a25382b180b12130321032a6a253968121b0321063b99183b0838091968121b098b391b3b083)) = box27943_6_gram6_run0 := by decide +kernel

private def box27943_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram6_run0.bind (run row27943Orientation.signs 9 0xa53232b152312130321032b9b32192b02130))).map Grid.toRows)
private def box27943_6_gram6_run32 : Option (Grid 12) := box27943_6_gram6_run32Rows.map Grid.ofRows
private theorem box27943_6_gram6_run32_eq : (box27943_6_gram6_run0.bind (run row27943Orientation.signs 9 0xa53232b152312130321032b9b32192b02130)) = box27943_6_gram6_run32 := by decide +kernel

private theorem box27943_6_gram6_run : box27943_6_gram4_right.bind (run row27943Orientation.signs 41 0xa53232b152312130321032b9b32192b02130321092a632a6b083a25352b180b192812130321032a69283b083a25382b180b12130321032a6a253968121b0321063b99183b0838091968121b098b391b3b083) = box27943_6_gram6_run32 :=
  run_from_eq row27943Orientation.signs 32 9 0xa53232b152312130321032b9b32192b02130321092a632a6b083a25352b180b192812130321032a69283b083a25382b180b12130321032a6a253968121b0321063b99183b0838091968121b098b391b3b083 box27943_6_gram6_run0_eq (box27943_6_gram6_run32_eq)

def box27943_6_gram6 : Tree 12 := .close 41 0xa53232b152312130321032b9b32192b02130321092a632a6b083a25352b180b192812130321032a69283b083a25382b180b12130321032a6a253968121b0321063b99183b0838091968121b098b391b3b083
private theorem box27943_6_gram6_checked : box27943_6_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27943_6_gram6_run (by decide +kernel)

def box27943_6_gram4 : Tree 12 := .split 3 0x63b161b5b031 3 11 (-183085206186910) box27943_6_gram5 box27943_6_gram6
private theorem box27943_6_gram4_checked : box27943_6_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27943_6_gram4_run box27943_6_gram4_left_eq box27943_6_gram4_right_eq box27943_6_gram5_checked box27943_6_gram6_checked

private def box27943_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram3_right.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_6_gram7_run0 : Option (Grid 12) := box27943_6_gram7_run0Rows.map Grid.ofRows
private theorem box27943_6_gram7_run0_eq : (box27943_6_gram3_right.bind (run row27943Orientation.signs 1 0xb031)) = box27943_6_gram7_run0 := by decide +kernel

private theorem box27943_6_gram7_run : box27943_6_gram3_right.bind (run row27943Orientation.signs 1 0xb031) = box27943_6_gram7_run0 :=
  box27943_6_gram7_run0_eq

def box27943_6_gram7 : Tree 12 := .close 1 0xb031
private theorem box27943_6_gram7_checked : box27943_6_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_6_gram7_run (by decide +kernel)

def box27943_6_gram3 : Tree 12 := .split 2 0x809398b3 1 11 (47212717115687) box27943_6_gram4 box27943_6_gram7
private theorem box27943_6_gram3_checked : box27943_6_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_6_gram3_run box27943_6_gram3_left_eq box27943_6_gram3_right_eq box27943_6_gram4_checked box27943_6_gram7_checked

private def box27943_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram2_right.bind (run row27943Orientation.signs 1 0x73b8))).map Grid.toRows)
private def box27943_6_gram8_run0 : Option (Grid 12) := box27943_6_gram8_run0Rows.map Grid.ofRows
private theorem box27943_6_gram8_run0_eq : (box27943_6_gram2_right.bind (run row27943Orientation.signs 1 0x73b8)) = box27943_6_gram8_run0 := by decide +kernel

private theorem box27943_6_gram8_run : box27943_6_gram2_right.bind (run row27943Orientation.signs 1 0x73b8) = box27943_6_gram8_run0 :=
  box27943_6_gram8_run0_eq

private def box27943_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram8_run0 0 0 1 11 (47718468967589) false).map Grid.toRows)
private def box27943_6_gram8_left : Option (Grid 12) := box27943_6_gram8_leftRows.map Grid.ofRows
private theorem box27943_6_gram8_left_eq : splitChild? row27943Orientation.signs box27943_6_gram8_run0 0 0 1 11 (47718468967589) false = box27943_6_gram8_left := by decide +kernel

private def box27943_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram8_run0 0 0 1 11 (47718468967589) true).map Grid.toRows)
private def box27943_6_gram8_right : Option (Grid 12) := box27943_6_gram8_rightRows.map Grid.ofRows
private theorem box27943_6_gram8_right_eq : splitChild? row27943Orientation.signs box27943_6_gram8_run0 0 0 1 11 (47718468967589) true = box27943_6_gram8_right := by decide +kernel

private def box27943_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1))).map Grid.toRows)
private def box27943_6_gram9_run0 : Option (Grid 12) := box27943_6_gram9_run0Rows.map Grid.ofRows
private theorem box27943_6_gram9_run0_eq : (box27943_6_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1)) = box27943_6_gram9_run0 := by decide +kernel

private theorem box27943_6_gram9_run : box27943_6_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1) = box27943_6_gram9_run0 :=
  box27943_6_gram9_run0_eq

private def box27943_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram9_run0 0 0 3 11 (-136507749586644) false).map Grid.toRows)
private def box27943_6_gram9_left : Option (Grid 12) := box27943_6_gram9_leftRows.map Grid.ofRows
private theorem box27943_6_gram9_left_eq : splitChild? row27943Orientation.signs box27943_6_gram9_run0 0 0 3 11 (-136507749586644) false = box27943_6_gram9_left := by decide +kernel

private def box27943_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram9_run0 0 0 3 11 (-136507749586644) true).map Grid.toRows)
private def box27943_6_gram9_right : Option (Grid 12) := box27943_6_gram9_rightRows.map Grid.ofRows
private theorem box27943_6_gram9_right_eq : splitChild? row27943Orientation.signs box27943_6_gram9_run0 0 0 3 11 (-136507749586644) true = box27943_6_gram9_right := by decide +kernel

private def box27943_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram9_left.bind (run row27943Orientation.signs 32 0xa53252315321213032b992a552a35263a25332102130321032b992a692b3a25352b192812130321032b992a69283a25352b12130321032b9928382b1213092a632a6a253321021b0b08363b996858093918398b391b363b1b031))).map Grid.toRows)
private def box27943_6_gram10_run0 : Option (Grid 12) := box27943_6_gram10_run0Rows.map Grid.ofRows
private theorem box27943_6_gram10_run0_eq : (box27943_6_gram9_left.bind (run row27943Orientation.signs 32 0xa53252315321213032b992a552a35263a25332102130321032b992a692b3a25352b192812130321032b992a69283a25352b12130321032b9928382b1213092a632a6a253321021b0b08363b996858093918398b391b363b1b031)) = box27943_6_gram10_run0 := by decide +kernel

private def box27943_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram10_run0.bind (run row27943Orientation.signs 13 0xa53252315321213032b992a552a35263a25332102130321032b9))).map Grid.toRows)
private def box27943_6_gram10_run32 : Option (Grid 12) := box27943_6_gram10_run32Rows.map Grid.ofRows
private theorem box27943_6_gram10_run32_eq : (box27943_6_gram10_run0.bind (run row27943Orientation.signs 13 0xa53252315321213032b992a552a35263a25332102130321032b9)) = box27943_6_gram10_run32 := by decide +kernel

private theorem box27943_6_gram10_run : box27943_6_gram9_left.bind (run row27943Orientation.signs 45 0xa53252315321213032b992a552a35263a25332102130321032b992a692b3a25352b192812130321032b992a69283a25352b12130321032b9928382b1213092a632a6a253321021b0b08363b996858093918398b391b363b1b031) = box27943_6_gram10_run32 :=
  run_from_eq row27943Orientation.signs 32 13 0xa53252315321213032b992a552a35263a25332102130321032b992a692b3a25352b192812130321032b992a69283a25352b12130321032b9928382b1213092a632a6a253321021b0b08363b996858093918398b391b363b1b031 box27943_6_gram10_run0_eq (box27943_6_gram10_run32_eq)

def box27943_6_gram10 : Tree 12 := .close 45 0xa53252315321213032b992a552a35263a25332102130321032b992a692b3a25352b192812130321032b992a69283a25352b12130321032b9928382b1213092a632a6a253321021b0b08363b996858093918398b391b363b1b031
private theorem box27943_6_gram10_checked : box27943_6_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box27943_6_gram10_run (by decide +kernel)

private def box27943_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram9_right.bind (run row27943Orientation.signs 7 0xb0838093603163b991b8968598b3))).map Grid.toRows)
private def box27943_6_gram11_run0 : Option (Grid 12) := box27943_6_gram11_run0Rows.map Grid.ofRows
private theorem box27943_6_gram11_run0_eq : (box27943_6_gram9_right.bind (run row27943Orientation.signs 7 0xb0838093603163b991b8968598b3)) = box27943_6_gram11_run0 := by decide +kernel

private theorem box27943_6_gram11_run : box27943_6_gram9_right.bind (run row27943Orientation.signs 7 0xb0838093603163b991b8968598b3) = box27943_6_gram11_run0 :=
  box27943_6_gram11_run0_eq

private def box27943_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram11_run0 0 0 1 11 (33891288526783) false).map Grid.toRows)
private def box27943_6_gram11_left : Option (Grid 12) := box27943_6_gram11_leftRows.map Grid.ofRows
private theorem box27943_6_gram11_left_eq : splitChild? row27943Orientation.signs box27943_6_gram11_run0 0 0 1 11 (33891288526783) false = box27943_6_gram11_left := by decide +kernel

private def box27943_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram11_run0 0 0 1 11 (33891288526783) true).map Grid.toRows)
private def box27943_6_gram11_right : Option (Grid 12) := box27943_6_gram11_rightRows.map Grid.ofRows
private theorem box27943_6_gram11_right_eq : splitChild? row27943Orientation.signs box27943_6_gram11_run0 0 0 1 11 (33891288526783) true = box27943_6_gram11_right := by decide +kernel

private def box27943_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram11_left.bind (run row27943Orientation.signs 23 0x218771a4a193a7637382a362763282b17681b2612130632032108193a25363b152b132b160b121b061b591b3b031))).map Grid.toRows)
private def box27943_6_gram12_run0 : Option (Grid 12) := box27943_6_gram12_run0Rows.map Grid.ofRows
private theorem box27943_6_gram12_run0_eq : (box27943_6_gram11_left.bind (run row27943Orientation.signs 23 0x218771a4a193a7637382a362763282b17681b2612130632032108193a25363b152b132b160b121b061b591b3b031)) = box27943_6_gram12_run0 := by decide +kernel

private theorem box27943_6_gram12_run : box27943_6_gram11_left.bind (run row27943Orientation.signs 23 0x218771a4a193a7637382a362763282b17681b2612130632032108193a25363b152b132b160b121b061b591b3b031) = box27943_6_gram12_run0 :=
  box27943_6_gram12_run0_eq

def box27943_6_gram12 : Tree 12 := .close 23 0x218771a4a193a7637382a362763282b17681b2612130632032108193a25363b152b132b160b121b061b591b3b031
private theorem box27943_6_gram12_checked : box27943_6_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27943_6_gram12_run (by decide +kernel)

private def box27943_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram11_right.bind (run row27943Orientation.signs 11 0x312032a6a25352b1635121b063b961b5968585b1b031))).map Grid.toRows)
private def box27943_6_gram13_run0 : Option (Grid 12) := box27943_6_gram13_run0Rows.map Grid.ofRows
private theorem box27943_6_gram13_run0_eq : (box27943_6_gram11_right.bind (run row27943Orientation.signs 11 0x312032a6a25352b1635121b063b961b5968585b1b031)) = box27943_6_gram13_run0 := by decide +kernel

private theorem box27943_6_gram13_run : box27943_6_gram11_right.bind (run row27943Orientation.signs 11 0x312032a6a25352b1635121b063b961b5968585b1b031) = box27943_6_gram13_run0 :=
  box27943_6_gram13_run0_eq

def box27943_6_gram13 : Tree 12 := .close 11 0x312032a6a25352b1635121b063b961b5968585b1b031
private theorem box27943_6_gram13_checked : box27943_6_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27943_6_gram13_run (by decide +kernel)

def box27943_6_gram11 : Tree 12 := .split 7 0xb0838093603163b991b8968598b3 1 11 (33891288526783) box27943_6_gram12 box27943_6_gram13
private theorem box27943_6_gram11_checked : box27943_6_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27943_6_gram11_run box27943_6_gram11_left_eq box27943_6_gram11_right_eq box27943_6_gram12_checked box27943_6_gram13_checked

def box27943_6_gram9 : Tree 12 := .split 2 0x61b585b1 3 11 (-136507749586644) box27943_6_gram10 box27943_6_gram11
private theorem box27943_6_gram9_checked : box27943_6_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_6_gram9_run box27943_6_gram9_left_eq box27943_6_gram9_right_eq box27943_6_gram10_checked box27943_6_gram11_checked

private def box27943_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram8_right.bind (run row27943Orientation.signs 17 0x312032a6a395a25352b15231213032a6a25353615261635163b961b59685985385b1))).map Grid.toRows)
private def box27943_6_gram14_run0 : Option (Grid 12) := box27943_6_gram14_run0Rows.map Grid.ofRows
private theorem box27943_6_gram14_run0_eq : (box27943_6_gram8_right.bind (run row27943Orientation.signs 17 0x312032a6a395a25352b15231213032a6a25353615261635163b961b59685985385b1)) = box27943_6_gram14_run0 := by decide +kernel

private theorem box27943_6_gram14_run : box27943_6_gram8_right.bind (run row27943Orientation.signs 17 0x312032a6a395a25352b15231213032a6a25353615261635163b961b59685985385b1) = box27943_6_gram14_run0 :=
  box27943_6_gram14_run0_eq

def box27943_6_gram14 : Tree 12 := .close 17 0x312032a6a395a25352b15231213032a6a25353615261635163b961b59685985385b1
private theorem box27943_6_gram14_checked : box27943_6_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_6_gram14_run (by decide +kernel)

def box27943_6_gram8 : Tree 12 := .split 1 0x73b8 1 11 (47718468967589) box27943_6_gram9 box27943_6_gram14
private theorem box27943_6_gram8_checked : box27943_6_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_6_gram8_run box27943_6_gram8_left_eq box27943_6_gram8_right_eq box27943_6_gram9_checked box27943_6_gram14_checked

def box27943_6_gram2 : Tree 12 := .split 0 0x0 3 11 (-159796477886777) box27943_6_gram3 box27943_6_gram8
private theorem box27943_6_gram2_checked : box27943_6_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_6_gram2_run box27943_6_gram2_left_eq box27943_6_gram2_right_eq box27943_6_gram3_checked box27943_6_gram8_checked

private def box27943_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram1_right.bind (run row27943Orientation.signs 19 0x819661b5b16596b391b39863985386b185b163b1b36163b961b5b165968363b161b598b1b381))).map Grid.toRows)
private def box27943_6_gram15_run0 : Option (Grid 12) := box27943_6_gram15_run0Rows.map Grid.ofRows
private theorem box27943_6_gram15_run0_eq : (box27943_6_gram1_right.bind (run row27943Orientation.signs 19 0x819661b5b16596b391b39863985386b185b163b1b36163b961b5b165968363b161b598b1b381)) = box27943_6_gram15_run0 := by decide +kernel

private theorem box27943_6_gram15_run : box27943_6_gram1_right.bind (run row27943Orientation.signs 19 0x819661b5b16596b391b39863985386b185b163b1b36163b961b5b165968363b161b598b1b381) = box27943_6_gram15_run0 :=
  box27943_6_gram15_run0_eq

def box27943_6_gram15 : Tree 12 := .close 19 0x819661b5b16596b391b39863985386b185b163b1b36163b961b5b165968363b161b598b1b381
private theorem box27943_6_gram15_checked : box27943_6_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_6_gram15_run (by decide +kernel)

def box27943_6_gram1 : Tree 12 := .split 1 0xb1a3 1 11 (75372829849201) box27943_6_gram2 box27943_6_gram15
private theorem box27943_6_gram1_checked : box27943_6_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_6_gram1_run box27943_6_gram1_left_eq box27943_6_gram1_right_eq box27943_6_gram2_checked box27943_6_gram15_checked

private def box27943_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093))).map Grid.toRows)
private def box27943_6_gram16_run0 : Option (Grid 12) := box27943_6_gram16_run0Rows.map Grid.ofRows
private theorem box27943_6_gram16_run0_eq : (box27943_6_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093)) = box27943_6_gram16_run0 := by decide +kernel

private theorem box27943_6_gram16_run : box27943_6_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093) = box27943_6_gram16_run0 :=
  box27943_6_gram16_run0_eq

private def box27943_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram16_run0 0 0 1 11 (79056609740568) false).map Grid.toRows)
private def box27943_6_gram16_left : Option (Grid 12) := box27943_6_gram16_leftRows.map Grid.ofRows
private theorem box27943_6_gram16_left_eq : splitChild? row27943Orientation.signs box27943_6_gram16_run0 0 0 1 11 (79056609740568) false = box27943_6_gram16_left := by decide +kernel

private def box27943_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram16_run0 0 0 1 11 (79056609740568) true).map Grid.toRows)
private def box27943_6_gram16_right : Option (Grid 12) := box27943_6_gram16_rightRows.map Grid.ofRows
private theorem box27943_6_gram16_right_eq : splitChild? row27943Orientation.signs box27943_6_gram16_run0 0 0 1 11 (79056609740568) true = box27943_6_gram16_right := by decide +kernel

private theorem box27943_6_gram17_run : box27943_6_gram16_left.bind (run row27943Orientation.signs 0 0x0) = box27943_6_gram16_left :=
  run_from_zero row27943Orientation.signs 0 box27943_6_gram16_left

private def box27943_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram16_left 0 0 3 11 (-66641564686245) false).map Grid.toRows)
private def box27943_6_gram17_left : Option (Grid 12) := box27943_6_gram17_leftRows.map Grid.ofRows
private theorem box27943_6_gram17_left_eq : splitChild? row27943Orientation.signs box27943_6_gram16_left 0 0 3 11 (-66641564686245) false = box27943_6_gram17_left := by decide +kernel

private def box27943_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram16_left 0 0 3 11 (-66641564686245) true).map Grid.toRows)
private def box27943_6_gram17_right : Option (Grid 12) := box27943_6_gram17_rightRows.map Grid.ofRows
private theorem box27943_6_gram17_right_eq : splitChild? row27943Orientation.signs box27943_6_gram16_left 0 0 3 11 (-66641564686245) true = box27943_6_gram17_right := by decide +kernel

private def box27943_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram17_left.bind (run row27943Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27943_6_gram18_run0 : Option (Grid 12) := box27943_6_gram18_run0Rows.map Grid.ofRows
private theorem box27943_6_gram18_run0_eq : (box27943_6_gram17_left.bind (run row27943Orientation.signs 1 0x63b9)) = box27943_6_gram18_run0 := by decide +kernel

private theorem box27943_6_gram18_run : box27943_6_gram17_left.bind (run row27943Orientation.signs 1 0x63b9) = box27943_6_gram18_run0 :=
  box27943_6_gram18_run0_eq

private def box27943_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram18_run0 0 0 1 11 (49560358913273) false).map Grid.toRows)
private def box27943_6_gram18_left : Option (Grid 12) := box27943_6_gram18_leftRows.map Grid.ofRows
private theorem box27943_6_gram18_left_eq : splitChild? row27943Orientation.signs box27943_6_gram18_run0 0 0 1 11 (49560358913273) false = box27943_6_gram18_left := by decide +kernel

private def box27943_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram18_run0 0 0 1 11 (49560358913273) true).map Grid.toRows)
private def box27943_6_gram18_right : Option (Grid 12) := box27943_6_gram18_rightRows.map Grid.ofRows
private theorem box27943_6_gram18_right_eq : splitChild? row27943Orientation.signs box27943_6_gram18_run0 0 0 1 11 (49560358913273) true = box27943_6_gram18_right := by decide +kernel

private def box27943_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram18_left.bind (run row27943Orientation.signs 2 0x61b5b051))).map Grid.toRows)
private def box27943_6_gram19_run0 : Option (Grid 12) := box27943_6_gram19_run0Rows.map Grid.ofRows
private theorem box27943_6_gram19_run0_eq : (box27943_6_gram18_left.bind (run row27943Orientation.signs 2 0x61b5b051)) = box27943_6_gram19_run0 := by decide +kernel

private theorem box27943_6_gram19_run : box27943_6_gram18_left.bind (run row27943Orientation.signs 2 0x61b5b051) = box27943_6_gram19_run0 :=
  box27943_6_gram19_run0_eq

private def box27943_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram19_run0 0 0 3 11 (-89930292986378) false).map Grid.toRows)
private def box27943_6_gram19_left : Option (Grid 12) := box27943_6_gram19_leftRows.map Grid.ofRows
private theorem box27943_6_gram19_left_eq : splitChild? row27943Orientation.signs box27943_6_gram19_run0 0 0 3 11 (-89930292986378) false = box27943_6_gram19_left := by decide +kernel

private def box27943_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_6_gram19_run0 0 0 3 11 (-89930292986378) true).map Grid.toRows)
private def box27943_6_gram19_right : Option (Grid 12) := box27943_6_gram19_rightRows.map Grid.ofRows
private theorem box27943_6_gram19_right_eq : splitChild? row27943Orientation.signs box27943_6_gram19_run0 0 0 3 11 (-89930292986378) true = box27943_6_gram19_right := by decide +kernel

private def box27943_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram19_left.bind (run row27943Orientation.signs 18 0xa36232b1b261a231213063203210a1b663b5a15332b160b121b0a3b963b9ba5360b2b031))).map Grid.toRows)
private def box27943_6_gram20_run0 : Option (Grid 12) := box27943_6_gram20_run0Rows.map Grid.ofRows
private theorem box27943_6_gram20_run0_eq : (box27943_6_gram19_left.bind (run row27943Orientation.signs 18 0xa36232b1b261a231213063203210a1b663b5a15332b160b121b0a3b963b9ba5360b2b031)) = box27943_6_gram20_run0 := by decide +kernel

private theorem box27943_6_gram20_run : box27943_6_gram19_left.bind (run row27943Orientation.signs 18 0xa36232b1b261a231213063203210a1b663b5a15332b160b121b0a3b963b9ba5360b2b031) = box27943_6_gram20_run0 :=
  box27943_6_gram20_run0_eq

def box27943_6_gram20 : Tree 12 := .close 18 0xa36232b1b261a231213063203210a1b663b5a15332b160b121b0a3b963b9ba5360b2b031
private theorem box27943_6_gram20_checked : box27943_6_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box27943_6_gram20_run (by decide +kernel)

private def box27943_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram19_right.bind (run row27943Orientation.signs 5 0x632063b560b232b1b031))).map Grid.toRows)
private def box27943_6_gram21_run0 : Option (Grid 12) := box27943_6_gram21_run0Rows.map Grid.ofRows
private theorem box27943_6_gram21_run0_eq : (box27943_6_gram19_right.bind (run row27943Orientation.signs 5 0x632063b560b232b1b031)) = box27943_6_gram21_run0 := by decide +kernel

private theorem box27943_6_gram21_run : box27943_6_gram19_right.bind (run row27943Orientation.signs 5 0x632063b560b232b1b031) = box27943_6_gram21_run0 :=
  box27943_6_gram21_run0_eq

def box27943_6_gram21 : Tree 12 := .close 5 0x632063b560b232b1b031
private theorem box27943_6_gram21_checked : box27943_6_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box27943_6_gram21_run (by decide +kernel)

def box27943_6_gram19 : Tree 12 := .split 2 0x61b5b051 3 11 (-89930292986378) box27943_6_gram20 box27943_6_gram21
private theorem box27943_6_gram19_checked : box27943_6_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box27943_6_gram19_run box27943_6_gram19_left_eq box27943_6_gram19_right_eq box27943_6_gram20_checked box27943_6_gram21_checked

private def box27943_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram18_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1))).map Grid.toRows)
private def box27943_6_gram22_run0 : Option (Grid 12) := box27943_6_gram22_run0Rows.map Grid.ofRows
private theorem box27943_6_gram22_run0_eq : (box27943_6_gram18_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1)) = box27943_6_gram22_run0 := by decide +kernel

private theorem box27943_6_gram22_run : box27943_6_gram18_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1) = box27943_6_gram22_run0 :=
  box27943_6_gram22_run0_eq

def box27943_6_gram22 : Tree 12 := .close 4 0x81b58593985385b1
private theorem box27943_6_gram22_checked : box27943_6_gram22.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27943_6_gram22_run (by decide +kernel)

def box27943_6_gram18 : Tree 12 := .split 1 0x63b9 1 11 (49560358913273) box27943_6_gram19 box27943_6_gram22
private theorem box27943_6_gram18_checked : box27943_6_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box27943_6_gram18_run box27943_6_gram18_left_eq box27943_6_gram18_right_eq box27943_6_gram19_checked box27943_6_gram22_checked

private def box27943_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram17_right.bind (run row27943Orientation.signs 6 0x53212130321052b321b332b1))).map Grid.toRows)
private def box27943_6_gram23_run0 : Option (Grid 12) := box27943_6_gram23_run0Rows.map Grid.ofRows
private theorem box27943_6_gram23_run0_eq : (box27943_6_gram17_right.bind (run row27943Orientation.signs 6 0x53212130321052b321b332b1)) = box27943_6_gram23_run0 := by decide +kernel

private theorem box27943_6_gram23_run : box27943_6_gram17_right.bind (run row27943Orientation.signs 6 0x53212130321052b321b332b1) = box27943_6_gram23_run0 :=
  box27943_6_gram23_run0_eq

def box27943_6_gram23 : Tree 12 := .close 6 0x53212130321052b321b332b1
private theorem box27943_6_gram23_checked : box27943_6_gram23.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27943_6_gram23_run (by decide +kernel)

def box27943_6_gram17 : Tree 12 := .split 0 0x0 3 11 (-66641564686245) box27943_6_gram18 box27943_6_gram23
private theorem box27943_6_gram17_checked : box27943_6_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27943_6_gram17_run box27943_6_gram17_left_eq box27943_6_gram17_right_eq box27943_6_gram18_checked box27943_6_gram23_checked

private def box27943_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_6_gram16_right.bind (run row27943Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box27943_6_gram24_run0 : Option (Grid 12) := box27943_6_gram24_run0Rows.map Grid.ofRows
private theorem box27943_6_gram24_run0_eq : (box27943_6_gram16_right.bind (run row27943Orientation.signs 1 0x81b5)) = box27943_6_gram24_run0 := by decide +kernel

private theorem box27943_6_gram24_run : box27943_6_gram16_right.bind (run row27943Orientation.signs 1 0x81b5) = box27943_6_gram24_run0 :=
  box27943_6_gram24_run0_eq

def box27943_6_gram24 : Tree 12 := .close 1 0x81b5
private theorem box27943_6_gram24_checked : box27943_6_gram24.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27943_6_gram24_run (by decide +kernel)

def box27943_6_gram16 : Tree 12 := .split 3 0x859398b3b093 1 11 (79056609740568) box27943_6_gram17 box27943_6_gram24
private theorem box27943_6_gram16_checked : box27943_6_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_6_gram16_run box27943_6_gram16_left_eq box27943_6_gram16_right_eq box27943_6_gram17_checked box27943_6_gram24_checked

def box27943_6_gram0 : Tree 12 := .split 9 0x2130321091a32130321063a996a5a395b781 3 11 (-113219021286511) box27943_6_gram1 box27943_6_gram16
private theorem box27943_6_gram0_checked : box27943_6_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_6_start = true :=
  Tree.checkToFrom_split_eq box27943_6_gram0_run box27943_6_gram0_left_eq box27943_6_gram0_right_eq box27943_6_gram1_checked box27943_6_gram16_checked

def box27943_6 : CoherenceTree 12 := .box box27943_6_gram0

theorem box27943_6_checked : box27943_6.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27943_6_gram0)
    box27943_6_start_eq box27943_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
