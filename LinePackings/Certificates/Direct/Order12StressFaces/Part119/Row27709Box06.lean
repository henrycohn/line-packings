module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27709_6_start : Option (Grid 12) := box27709_6_startRows.map Grid.ofRows
private theorem box27709_6_start_eq : (some (angleStart row27709Pattern row27709Cuts (207482242207841, 207851678114774))) = box27709_6_start := by decide +kernel

private def box27709_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_start.bind (run row27709Orientation.signs 14 0xb296b1a52130321092b6a1b5213032102130321032a6918398535481))).map Grid.toRows)
private def box27709_6_gram0_run0 : Option (Grid 12) := box27709_6_gram0_run0Rows.map Grid.ofRows
private theorem box27709_6_gram0_run0_eq : (box27709_6_start.bind (run row27709Orientation.signs 14 0xb296b1a52130321092b6a1b5213032102130321032a6918398535481)) = box27709_6_gram0_run0 := by decide +kernel

private theorem box27709_6_gram0_run : box27709_6_start.bind (run row27709Orientation.signs 14 0xb296b1a52130321092b6a1b5213032102130321032a6918398535481) = box27709_6_gram0_run0 :=
  box27709_6_gram0_run0_eq

private def box27709_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram0_run0 0 0 1 9 (132161589897224) false).map Grid.toRows)
private def box27709_6_gram0_left : Option (Grid 12) := box27709_6_gram0_leftRows.map Grid.ofRows
private theorem box27709_6_gram0_left_eq : splitChild? row27709Orientation.signs box27709_6_gram0_run0 0 0 1 9 (132161589897224) false = box27709_6_gram0_left := by decide +kernel

private def box27709_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram0_run0 0 0 1 9 (132161589897224) true).map Grid.toRows)
private def box27709_6_gram0_right : Option (Grid 12) := box27709_6_gram0_rightRows.map Grid.ofRows
private theorem box27709_6_gram0_right_eq : splitChild? row27709Orientation.signs box27709_6_gram0_run0 0 0 1 9 (132161589897224) true = box27709_6_gram0_right := by decide +kernel

private def box27709_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram0_left.bind (run row27709Orientation.signs 10 0x321021303210213032a6a3877384438181934391))).map Grid.toRows)
private def box27709_6_gram1_run0 : Option (Grid 12) := box27709_6_gram1_run0Rows.map Grid.ofRows
private theorem box27709_6_gram1_run0_eq : (box27709_6_gram0_left.bind (run row27709Orientation.signs 10 0x321021303210213032a6a3877384438181934391)) = box27709_6_gram1_run0 := by decide +kernel

private theorem box27709_6_gram1_run : box27709_6_gram0_left.bind (run row27709Orientation.signs 10 0x321021303210213032a6a3877384438181934391) = box27709_6_gram1_run0 :=
  box27709_6_gram1_run0_eq

private def box27709_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram1_run0 0 0 1 11 (89150401823945) false).map Grid.toRows)
private def box27709_6_gram1_left : Option (Grid 12) := box27709_6_gram1_leftRows.map Grid.ofRows
private theorem box27709_6_gram1_left_eq : splitChild? row27709Orientation.signs box27709_6_gram1_run0 0 0 1 11 (89150401823945) false = box27709_6_gram1_left := by decide +kernel

private def box27709_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram1_run0 0 0 1 11 (89150401823945) true).map Grid.toRows)
private def box27709_6_gram1_right : Option (Grid 12) := box27709_6_gram1_rightRows.map Grid.ofRows
private theorem box27709_6_gram1_right_eq : splitChild? row27709Orientation.signs box27709_6_gram1_run0 0 0 1 11 (89150401823945) true = box27709_6_gram1_right := by decide +kernel

private def box27709_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram1_left.bind (run row27709Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27709_6_gram2_run0 : Option (Grid 12) := box27709_6_gram2_run0Rows.map Grid.ofRows
private theorem box27709_6_gram2_run0_eq : (box27709_6_gram1_left.bind (run row27709Orientation.signs 1 0xa1b5)) = box27709_6_gram2_run0 := by decide +kernel

private theorem box27709_6_gram2_run : box27709_6_gram1_left.bind (run row27709Orientation.signs 1 0xa1b5) = box27709_6_gram2_run0 :=
  box27709_6_gram2_run0_eq

private def box27709_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram2_run0 0 0 1 9 (95480061335949) false).map Grid.toRows)
private def box27709_6_gram2_left : Option (Grid 12) := box27709_6_gram2_leftRows.map Grid.ofRows
private theorem box27709_6_gram2_left_eq : splitChild? row27709Orientation.signs box27709_6_gram2_run0 0 0 1 9 (95480061335949) false = box27709_6_gram2_left := by decide +kernel

private def box27709_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram2_run0 0 0 1 9 (95480061335949) true).map Grid.toRows)
private def box27709_6_gram2_right : Option (Grid 12) := box27709_6_gram2_rightRows.map Grid.ofRows
private theorem box27709_6_gram2_right_eq : splitChild? row27709Orientation.signs box27709_6_gram2_run0 0 0 1 9 (95480061335949) true = box27709_6_gram2_right := by decide +kernel

private def box27709_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831))).map Grid.toRows)
private def box27709_6_gram3_run0 : Option (Grid 12) := box27709_6_gram3_run0Rows.map Grid.ofRows
private theorem box27709_6_gram3_run0_eq : (box27709_6_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831)) = box27709_6_gram3_run0 := by decide +kernel

private theorem box27709_6_gram3_run : box27709_6_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831) = box27709_6_gram3_run0 :=
  box27709_6_gram3_run0_eq

def box27709_6_gram3 : Tree 12 := .close 3 0x985198419831
private theorem box27709_6_gram3_checked : box27709_6_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27709_6_gram3_run (by decide +kernel)

private def box27709_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram2_right.bind (run row27709Orientation.signs 32 0x312032a621a6a386a1b5b1a5a1628691a361a2618621219092b6b296b196619461a28672b2a1829164319821219092b6b296619461a276926192b2a18291219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a12130321092b6b2a1213032a6a387738443919031))).map Grid.toRows)
private def box27709_6_gram4_run0 : Option (Grid 12) := box27709_6_gram4_run0Rows.map Grid.ofRows
private theorem box27709_6_gram4_run0_eq : (box27709_6_gram2_right.bind (run row27709Orientation.signs 32 0x312032a621a6a386a1b5b1a5a1628691a361a2618621219092b6b296b196619461a28672b2a1829164319821219092b6b296619461a276926192b2a18291219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a12130321092b6b2a1213032a6a387738443919031)) = box27709_6_gram4_run0 := by decide +kernel

private def box27709_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram4_run0.bind (run row27709Orientation.signs 29 0x312032a621a6a386a1b5b1a5a1628691a361a2618621219092b6b296b196619461a28672b2a1829164319821219092b6b296619461a276926192))).map Grid.toRows)
private def box27709_6_gram4_run32 : Option (Grid 12) := box27709_6_gram4_run32Rows.map Grid.ofRows
private theorem box27709_6_gram4_run32_eq : (box27709_6_gram4_run0.bind (run row27709Orientation.signs 29 0x312032a621a6a386a1b5b1a5a1628691a361a2618621219092b6b296b196619461a28672b2a1829164319821219092b6b296619461a276926192)) = box27709_6_gram4_run32 := by decide +kernel

private theorem box27709_6_gram4_run : box27709_6_gram2_right.bind (run row27709Orientation.signs 61 0x312032a621a6a386a1b5b1a5a1628691a361a2618621219092b6b296b196619461a28672b2a1829164319821219092b6b296619461a276926192b2a18291219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a12130321092b6b2a1213032a6a387738443919031) = box27709_6_gram4_run32 :=
  run_from_eq row27709Orientation.signs 32 29 0x312032a621a6a386a1b5b1a5a1628691a361a2618621219092b6b296b196619461a28672b2a1829164319821219092b6b296619461a276926192b2a18291219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a12130321092b6b2a1213032a6a387738443919031 box27709_6_gram4_run0_eq (box27709_6_gram4_run32_eq)

def box27709_6_gram4 : Tree 12 := .close 61 0x312032a621a6a386a1b5b1a5a1628691a361a2618621219092b6b296b196619461a28672b2a1829164319821219092b6b296619461a276926192b2a18291219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b296b2a12130321092b6b2a1213032a6a387738443919031
private theorem box27709_6_gram4_checked : box27709_6_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27709_6_gram4_run (by decide +kernel)

def box27709_6_gram2 : Tree 12 := .split 1 0xa1b5 1 9 (95480061335949) box27709_6_gram3 box27709_6_gram4
private theorem box27709_6_gram2_checked : box27709_6_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27709_6_gram2_run box27709_6_gram2_left_eq box27709_6_gram2_right_eq box27709_6_gram3_checked box27709_6_gram4_checked

private def box27709_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841))).map Grid.toRows)
private def box27709_6_gram5_run0 : Option (Grid 12) := box27709_6_gram5_run0Rows.map Grid.ofRows
private theorem box27709_6_gram5_run0_eq : (box27709_6_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841)) = box27709_6_gram5_run0 := by decide +kernel

private theorem box27709_6_gram5_run : box27709_6_gram1_right.bind (run row27709Orientation.signs 7 0xb84181bab1a8a1b5b184b851b841) = box27709_6_gram5_run0 :=
  box27709_6_gram5_run0_eq

def box27709_6_gram5 : Tree 12 := .close 7 0xb84181bab1a8a1b5b184b851b841
private theorem box27709_6_gram5_checked : box27709_6_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_6_gram5_run (by decide +kernel)

def box27709_6_gram1 : Tree 12 := .split 10 0x321021303210213032a6a3877384438181934391 1 11 (89150401823945) box27709_6_gram2 box27709_6_gram5
private theorem box27709_6_gram1_checked : box27709_6_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_6_gram1_run box27709_6_gram1_left_eq box27709_6_gram1_right_eq box27709_6_gram2_checked box27709_6_gram5_checked

private def box27709_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram0_right.bind (run row27709Orientation.signs 1 0xb194))).map Grid.toRows)
private def box27709_6_gram6_run0 : Option (Grid 12) := box27709_6_gram6_run0Rows.map Grid.ofRows
private theorem box27709_6_gram6_run0_eq : (box27709_6_gram0_right.bind (run row27709Orientation.signs 1 0xb194)) = box27709_6_gram6_run0 := by decide +kernel

private theorem box27709_6_gram6_run : box27709_6_gram0_right.bind (run row27709Orientation.signs 1 0xb194) = box27709_6_gram6_run0 :=
  box27709_6_gram6_run0_eq

private def box27709_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram6_run0 0 0 1 11 (69031293545485) false).map Grid.toRows)
private def box27709_6_gram6_left : Option (Grid 12) := box27709_6_gram6_leftRows.map Grid.ofRows
private theorem box27709_6_gram6_left_eq : splitChild? row27709Orientation.signs box27709_6_gram6_run0 0 0 1 11 (69031293545485) false = box27709_6_gram6_left := by decide +kernel

private def box27709_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram6_run0 0 0 1 11 (69031293545485) true).map Grid.toRows)
private def box27709_6_gram6_right : Option (Grid 12) := box27709_6_gram6_rightRows.map Grid.ofRows
private theorem box27709_6_gram6_right_eq : splitChild? row27709Orientation.signs box27709_6_gram6_run0 0 0 1 11 (69031293545485) true = box27709_6_gram6_right := by decide +kernel

private def box27709_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram6_left.bind (run row27709Orientation.signs 10 0xb29692b6b29692b6b29692b661a2b2a161b9a1b5))).map Grid.toRows)
private def box27709_6_gram7_run0 : Option (Grid 12) := box27709_6_gram7_run0Rows.map Grid.ofRows
private theorem box27709_6_gram7_run0_eq : (box27709_6_gram6_left.bind (run row27709Orientation.signs 10 0xb29692b6b29692b6b29692b661a2b2a161b9a1b5)) = box27709_6_gram7_run0 := by decide +kernel

private theorem box27709_6_gram7_run : box27709_6_gram6_left.bind (run row27709Orientation.signs 10 0xb29692b6b29692b6b29692b661a2b2a161b9a1b5) = box27709_6_gram7_run0 :=
  box27709_6_gram7_run0_eq

private def box27709_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram7_run0 0 0 1 9 (168843118458499) false).map Grid.toRows)
private def box27709_6_gram7_left : Option (Grid 12) := box27709_6_gram7_leftRows.map Grid.ofRows
private theorem box27709_6_gram7_left_eq : splitChild? row27709Orientation.signs box27709_6_gram7_run0 0 0 1 9 (168843118458499) false = box27709_6_gram7_left := by decide +kernel

private def box27709_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram7_run0 0 0 1 9 (168843118458499) true).map Grid.toRows)
private def box27709_6_gram7_right : Option (Grid 12) := box27709_6_gram7_rightRows.map Grid.ofRows
private theorem box27709_6_gram7_right_eq : splitChild? row27709Orientation.signs box27709_6_gram7_run0 0 0 1 9 (168843118458499) true = box27709_6_gram7_right := by decide +kernel

private def box27709_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram7_left.bind (run row27709Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box27709_6_gram8_run0 : Option (Grid 12) := box27709_6_gram8_run0Rows.map Grid.ofRows
private theorem box27709_6_gram8_run0_eq : (box27709_6_gram7_left.bind (run row27709Orientation.signs 2 0x43919031)) = box27709_6_gram8_run0 := by decide +kernel

private theorem box27709_6_gram8_run : box27709_6_gram7_left.bind (run row27709Orientation.signs 2 0x43919031) = box27709_6_gram8_run0 :=
  box27709_6_gram8_run0_eq

private def box27709_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram8_run0 0 0 1 11 (46718506204867) false).map Grid.toRows)
private def box27709_6_gram8_left : Option (Grid 12) := box27709_6_gram8_leftRows.map Grid.ofRows
private theorem box27709_6_gram8_left_eq : splitChild? row27709Orientation.signs box27709_6_gram8_run0 0 0 1 11 (46718506204867) false = box27709_6_gram8_left := by decide +kernel

private def box27709_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram8_run0 0 0 1 11 (46718506204867) true).map Grid.toRows)
private def box27709_6_gram8_right : Option (Grid 12) := box27709_6_gram8_rightRows.map Grid.ofRows
private theorem box27709_6_gram8_right_eq : splitChild? row27709Orientation.signs box27709_6_gram8_run0 0 0 1 11 (46718506204867) true = box27709_6_gram8_right := by decide +kernel

private def box27709_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram8_left.bind (run row27709Orientation.signs 20 0x9231321092b6b2962193b2a132912190321092b6b296b2a1219092b6b296b2a1219092b6b2a1a1b5))).map Grid.toRows)
private def box27709_6_gram9_run0 : Option (Grid 12) := box27709_6_gram9_run0Rows.map Grid.ofRows
private theorem box27709_6_gram9_run0_eq : (box27709_6_gram8_left.bind (run row27709Orientation.signs 20 0x9231321092b6b2962193b2a132912190321092b6b296b2a1219092b6b296b2a1219092b6b2a1a1b5)) = box27709_6_gram9_run0 := by decide +kernel

private theorem box27709_6_gram9_run : box27709_6_gram8_left.bind (run row27709Orientation.signs 20 0x9231321092b6b2962193b2a132912190321092b6b296b2a1219092b6b296b2a1219092b6b2a1a1b5) = box27709_6_gram9_run0 :=
  box27709_6_gram9_run0_eq

def box27709_6_gram9 : Tree 12 := .close 20 0x9231321092b6b2962193b2a132912190321092b6b296b2a1219092b6b296b2a1219092b6b2a1a1b5
private theorem box27709_6_gram9_checked : box27709_6_gram9.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27709_6_gram9_run (by decide +kernel)

private def box27709_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram8_right.bind (run row27709Orientation.signs 16 0x321021a732b621a6619464a264a1b2a142a1a481a47171a8a1b571b46194b341))).map Grid.toRows)
private def box27709_6_gram10_run0 : Option (Grid 12) := box27709_6_gram10_run0Rows.map Grid.ofRows
private theorem box27709_6_gram10_run0_eq : (box27709_6_gram8_right.bind (run row27709Orientation.signs 16 0x321021a732b621a6619464a264a1b2a142a1a481a47171a8a1b571b46194b341)) = box27709_6_gram10_run0 := by decide +kernel

private theorem box27709_6_gram10_run : box27709_6_gram8_right.bind (run row27709Orientation.signs 16 0x321021a732b621a6619464a264a1b2a142a1a481a47171a8a1b571b46194b341) = box27709_6_gram10_run0 :=
  box27709_6_gram10_run0_eq

def box27709_6_gram10 : Tree 12 := .close 16 0x321021a732b621a6619464a264a1b2a142a1a481a47171a8a1b571b46194b341
private theorem box27709_6_gram10_checked : box27709_6_gram10.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27709_6_gram10_run (by decide +kernel)

def box27709_6_gram8 : Tree 12 := .split 2 0x43919031 1 11 (46718506204867) box27709_6_gram9 box27709_6_gram10
private theorem box27709_6_gram8_checked : box27709_6_gram8.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box27709_6_gram8_run box27709_6_gram8_left_eq box27709_6_gram8_right_eq box27709_6_gram9_checked box27709_6_gram10_checked

private def box27709_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram7_right.bind (run row27709Orientation.signs 32 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193b2a1648198412130321086b992b6b29686956194819365b1b2a1b841984164312130321086b992b6b29661948193b2a1984164312130321092b6b2968193b2a1435198412130321092b632a6b29671b48193b2a154919841213061b9a38792b632a6a1b57395b1959853915395315310b2105210a3877395b195b09150919531))).map Grid.toRows)
private def box27709_6_gram11_run0 : Option (Grid 12) := box27709_6_gram11_run0Rows.map Grid.ofRows
private theorem box27709_6_gram11_run0_eq : (box27709_6_gram7_right.bind (run row27709Orientation.signs 32 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193b2a1648198412130321086b992b6b29686956194819365b1b2a1b841984164312130321086b992b6b29661948193b2a1984164312130321092b6b2968193b2a1435198412130321092b632a6b29671b48193b2a154919841213061b9a38792b632a6a1b57395b1959853915395315310b2105210a3877395b195b09150919531)) = box27709_6_gram11_run0 := by decide +kernel

private def box27709_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram11_run0.bind (run row27709Orientation.signs 32 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193b2a1648198412130321086b992b6b29686956194819365b1b2a1b841984164312130321086b992b6b29661948193b2a1984164312130321092b6b2968193b2a1))).map Grid.toRows)
private def box27709_6_gram11_run32 : Option (Grid 12) := box27709_6_gram11_run32Rows.map Grid.ofRows
private theorem box27709_6_gram11_run32_eq : (box27709_6_gram11_run0.bind (run row27709Orientation.signs 32 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193b2a1648198412130321086b992b6b29686956194819365b1b2a1b841984164312130321086b992b6b29661948193b2a1984164312130321092b6b2968193b2a1)) = box27709_6_gram11_run32 := by decide +kernel

private def box27709_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram11_run32.bind (run row27709Orientation.signs 32 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193))).map Grid.toRows)
private def box27709_6_gram11_run64 : Option (Grid 12) := box27709_6_gram11_run64Rows.map Grid.ofRows
private theorem box27709_6_gram11_run64_eq : (box27709_6_gram11_run32.bind (run row27709Orientation.signs 32 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193)) = box27709_6_gram11_run64 := by decide +kernel

private def box27709_6_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram11_run64.bind (run row27709Orientation.signs 30 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841))).map Grid.toRows)
private def box27709_6_gram11_run96 : Option (Grid 12) := box27709_6_gram11_run96Rows.map Grid.ofRows
private theorem box27709_6_gram11_run96_eq : (box27709_6_gram11_run64.bind (run row27709Orientation.signs 30 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841)) = box27709_6_gram11_run96 := by decide +kernel

private theorem box27709_6_gram11_run : box27709_6_gram7_right.bind (run row27709Orientation.signs 126 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193b2a1648198412130321086b992b6b29686956194819365b1b2a1b841984164312130321086b992b6b29661948193b2a1984164312130321092b6b2968193b2a1435198412130321092b632a6b29671b48193b2a154919841213061b9a38792b632a6a1b57395b1959853915395315310b2105210a3877395b195b09150919531) = box27709_6_gram11_run96 :=
  run_from_eq row27709Orientation.signs 32 94 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193b2a1648198412130321086b992b6b29686956194819365b1b2a1b841984164312130321086b992b6b29661948193b2a1984164312130321092b6b2968193b2a1435198412130321092b632a6b29671b48193b2a154919841213061b9a38792b632a6a1b57395b1959853915395315310b2105210a3877395b195b09150919531 box27709_6_gram11_run0_eq (run_from_eq row27709Orientation.signs 32 62 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193b2a1648198412130321086b992b6b29686956194819365b1b2a1b841984164312130321086b992b6b29661948193b2a1984164312130321092b6b2968193b2a1 box27709_6_gram11_run32_eq (run_from_eq row27709Orientation.signs 32 30 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193 box27709_6_gram11_run64_eq (box27709_6_gram11_run96_eq)))

private def box27709_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram11_run96 0 0 1 9 (184447050322485) false).map Grid.toRows)
private def box27709_6_gram11_left : Option (Grid 12) := box27709_6_gram11_leftRows.map Grid.ofRows
private theorem box27709_6_gram11_left_eq : splitChild? row27709Orientation.signs box27709_6_gram11_run96 0 0 1 9 (184447050322485) false = box27709_6_gram11_left := by decide +kernel

private def box27709_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_6_gram11_run96 0 0 1 9 (184447050322485) true).map Grid.toRows)
private def box27709_6_gram11_right : Option (Grid 12) := box27709_6_gram11_rightRows.map Grid.ofRows
private theorem box27709_6_gram11_right_eq : splitChild? row27709Orientation.signs box27709_6_gram11_run96 0 0 1 9 (184447050322485) true = box27709_6_gram11_right := by decide +kernel

private def box27709_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram11_left.bind (run row27709Orientation.signs 4 0x2193329121303210))).map Grid.toRows)
private def box27709_6_gram12_run0 : Option (Grid 12) := box27709_6_gram12_run0Rows.map Grid.ofRows
private theorem box27709_6_gram12_run0_eq : (box27709_6_gram11_left.bind (run row27709Orientation.signs 4 0x2193329121303210)) = box27709_6_gram12_run0 := by decide +kernel

private theorem box27709_6_gram12_run : box27709_6_gram11_left.bind (run row27709Orientation.signs 4 0x2193329121303210) = box27709_6_gram12_run0 :=
  box27709_6_gram12_run0_eq

def box27709_6_gram12 : Tree 12 := .close 4 0x2193329121303210
private theorem box27709_6_gram12_checked : box27709_6_gram12.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27709_6_gram12_run (by decide +kernel)

private def box27709_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram11_right.bind (run row27709Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27709_6_gram13_run0 : Option (Grid 12) := box27709_6_gram13_run0Rows.map Grid.ofRows
private theorem box27709_6_gram13_run0_eq : (box27709_6_gram11_right.bind (run row27709Orientation.signs 1 0x9051)) = box27709_6_gram13_run0 := by decide +kernel

private theorem box27709_6_gram13_run : box27709_6_gram11_right.bind (run row27709Orientation.signs 1 0x9051) = box27709_6_gram13_run0 :=
  box27709_6_gram13_run0_eq

def box27709_6_gram13 : Tree 12 := .close 1 0x9051
private theorem box27709_6_gram13_checked : box27709_6_gram13.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27709_6_gram13_run (by decide +kernel)

def box27709_6_gram11 : Tree 12 := .split 126 0x92b632a6b296b2a121303210a387a18792b632a6b2968193b2a1a36198412130321073a871a8a387a18792b6b29632956194819364b1b2a1a3619841213073a871a8a18792b6b29632956194819364b1b2a1a36198412130321071a8a18792b632956194819364b1b2a164819841213071a892b6b296329561948193b2a1648198412130321086b992b6b29686956194819365b1b2a1b841984164312130321086b992b6b29661948193b2a1984164312130321092b6b2968193b2a1435198412130321092b632a6b29671b48193b2a154919841213061b9a38792b632a6a1b57395b1959853915395315310b2105210a3877395b195b09150919531 1 9 (184447050322485) box27709_6_gram12 box27709_6_gram13
private theorem box27709_6_gram11_checked : box27709_6_gram11.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27709_6_gram11_run box27709_6_gram11_left_eq box27709_6_gram11_right_eq box27709_6_gram12_checked box27709_6_gram13_checked

def box27709_6_gram7 : Tree 12 := .split 10 0xb29692b6b29692b6b29692b661a2b2a161b9a1b5 1 9 (168843118458499) box27709_6_gram8 box27709_6_gram11
private theorem box27709_6_gram7_checked : box27709_6_gram7.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27709_6_gram7_run box27709_6_gram7_left_eq box27709_6_gram7_right_eq box27709_6_gram8_checked box27709_6_gram11_checked

private def box27709_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_6_gram6_right.bind (run row27709Orientation.signs 11 0x21a721a6a1b5b185b8a4a481a45161b971a8a1b561b5))).map Grid.toRows)
private def box27709_6_gram14_run0 : Option (Grid 12) := box27709_6_gram14_run0Rows.map Grid.ofRows
private theorem box27709_6_gram14_run0_eq : (box27709_6_gram6_right.bind (run row27709Orientation.signs 11 0x21a721a6a1b5b185b8a4a481a45161b971a8a1b561b5)) = box27709_6_gram14_run0 := by decide +kernel

private theorem box27709_6_gram14_run : box27709_6_gram6_right.bind (run row27709Orientation.signs 11 0x21a721a6a1b5b185b8a4a481a45161b971a8a1b561b5) = box27709_6_gram14_run0 :=
  box27709_6_gram14_run0_eq

def box27709_6_gram14 : Tree 12 := .close 11 0x21a721a6a1b5b185b8a4a481a45161b971a8a1b561b5
private theorem box27709_6_gram14_checked : box27709_6_gram14.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27709_6_gram14_run (by decide +kernel)

def box27709_6_gram6 : Tree 12 := .split 1 0xb194 1 11 (69031293545485) box27709_6_gram7 box27709_6_gram14
private theorem box27709_6_gram6_checked : box27709_6_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_6_gram6_run box27709_6_gram6_left_eq box27709_6_gram6_right_eq box27709_6_gram7_checked box27709_6_gram14_checked

def box27709_6_gram0 : Tree 12 := .split 14 0xb296b1a52130321092b6a1b5213032102130321032a6918398535481 1 9 (132161589897224) box27709_6_gram1 box27709_6_gram6
private theorem box27709_6_gram0_checked : box27709_6_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_6_start = true :=
  Tree.checkToFrom_split_eq box27709_6_gram0_run box27709_6_gram0_left_eq box27709_6_gram0_right_eq box27709_6_gram1_checked box27709_6_gram6_checked

def box27709_6 : CoherenceTree 12 := .box box27709_6_gram0

theorem box27709_6_checked : box27709_6.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27709_6_gram0)
    box27709_6_start_eq box27709_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
