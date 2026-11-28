module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box5148_8_start : Option (Grid 12) := box5148_8_startRows.map Grid.ofRows
private theorem box5148_8_start_eq : (some (angleStart row5148Pattern row5148Cuts (206743370393976, 207112806300908))) = box5148_8_start := by decide +kernel

private def box5148_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_start.bind (run row5148Orientation.signs 4 0x4031a483a1834381))).map Grid.toRows)
private def box5148_8_gram0_run0 : Option (Grid 12) := box5148_8_gram0_run0Rows.map Grid.ofRows
private theorem box5148_8_gram0_run0_eq : (box5148_8_start.bind (run row5148Orientation.signs 4 0x4031a483a1834381)) = box5148_8_gram0_run0 := by decide +kernel

private theorem box5148_8_gram0_run : box5148_8_start.bind (run row5148Orientation.signs 4 0x4031a483a1834381) = box5148_8_gram0_run0 :=
  box5148_8_gram0_run0_eq

private def box5148_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram0_run0 0 0 2 10 (114671920349500) false).map Grid.toRows)
private def box5148_8_gram0_left : Option (Grid 12) := box5148_8_gram0_leftRows.map Grid.ofRows
private theorem box5148_8_gram0_left_eq : splitChild? row5148Orientation.signs box5148_8_gram0_run0 0 0 2 10 (114671920349500) false = box5148_8_gram0_left := by decide +kernel

private def box5148_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram0_run0 0 0 2 10 (114671920349500) true).map Grid.toRows)
private def box5148_8_gram0_right : Option (Grid 12) := box5148_8_gram0_rightRows.map Grid.ofRows
private theorem box5148_8_gram0_right_eq : splitChild? row5148Orientation.signs box5148_8_gram0_run0 0 0 2 10 (114671920349500) true = box5148_8_gram0_right := by decide +kernel

private def box5148_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram0_left.bind (run row5148Orientation.signs 8 0xb36232106032213032103261213032103261213032612130321021303210))).map Grid.toRows)
private def box5148_8_gram1_run0 : Option (Grid 12) := box5148_8_gram1_run0Rows.map Grid.ofRows
private theorem box5148_8_gram1_run0_eq : (box5148_8_gram0_left.bind (run row5148Orientation.signs 8 0xb36232106032213032103261213032103261213032612130321021303210)) = box5148_8_gram1_run0 := by decide +kernel

private def box5148_8_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram1_run0.bind (run row5148Orientation.signs 7 0xb362321060322130321032612130))).map Grid.toRows)
private def box5148_8_gram1_run8 : Option (Grid 12) := box5148_8_gram1_run8Rows.map Grid.ofRows
private theorem box5148_8_gram1_run8_eq : (box5148_8_gram1_run0.bind (run row5148Orientation.signs 7 0xb362321060322130321032612130)) = box5148_8_gram1_run8 := by decide +kernel

private theorem box5148_8_gram1_run : box5148_8_gram0_left.bind (run row5148Orientation.signs 15 0xb36232106032213032103261213032103261213032612130321021303210) = box5148_8_gram1_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0xb36232106032213032103261213032103261213032612130321021303210 box5148_8_gram1_run0_eq (box5148_8_gram1_run8_eq)

private def box5148_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram1_run8 0 0 3 10 (-83567690755010) false).map Grid.toRows)
private def box5148_8_gram1_left : Option (Grid 12) := box5148_8_gram1_leftRows.map Grid.ofRows
private theorem box5148_8_gram1_left_eq : splitChild? row5148Orientation.signs box5148_8_gram1_run8 0 0 3 10 (-83567690755010) false = box5148_8_gram1_left := by decide +kernel

private def box5148_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram1_run8 0 0 3 10 (-83567690755010) true).map Grid.toRows)
private def box5148_8_gram1_right : Option (Grid 12) := box5148_8_gram1_rightRows.map Grid.ofRows
private theorem box5148_8_gram1_right_eq : splitChild? row5148Orientation.signs box5148_8_gram1_run8 0 0 3 10 (-83567690755010) true = box5148_8_gram1_right := by decide +kernel

private def box5148_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a162a38787a3a683a38787a3a387))).map Grid.toRows)
private def box5148_8_gram2_run0 : Option (Grid 12) := box5148_8_gram2_run0Rows.map Grid.ofRows
private theorem box5148_8_gram2_run0_eq : (box5148_8_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a162a38787a3a683a38787a3a387)) = box5148_8_gram2_run0 := by decide +kernel

private def box5148_8_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram2_run0.bind (run row5148Orientation.signs 1 0xa387))).map Grid.toRows)
private def box5148_8_gram2_run8 : Option (Grid 12) := box5148_8_gram2_run8Rows.map Grid.ofRows
private theorem box5148_8_gram2_run8_eq : (box5148_8_gram2_run0.bind (run row5148Orientation.signs 1 0xa387)) = box5148_8_gram2_run8 := by decide +kernel

private theorem box5148_8_gram2_run : box5148_8_gram1_left.bind (run row5148Orientation.signs 9 0xa38787a3a162a38787a3a683a38787a3a387) = box5148_8_gram2_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa38787a3a162a38787a3a683a38787a3a387 box5148_8_gram2_run0_eq (box5148_8_gram2_run8_eq)

private def box5148_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram2_run8 0 0 2 10 (68451477373796) false).map Grid.toRows)
private def box5148_8_gram2_left : Option (Grid 12) := box5148_8_gram2_leftRows.map Grid.ofRows
private theorem box5148_8_gram2_left_eq : splitChild? row5148Orientation.signs box5148_8_gram2_run8 0 0 2 10 (68451477373796) false = box5148_8_gram2_left := by decide +kernel

private def box5148_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram2_run8 0 0 2 10 (68451477373796) true).map Grid.toRows)
private def box5148_8_gram2_right : Option (Grid 12) := box5148_8_gram2_rightRows.map Grid.ofRows
private theorem box5148_8_gram2_right_eq : splitChild? row5148Orientation.signs box5148_8_gram2_run8 0 0 2 10 (68451477373796) true = box5148_8_gram2_right := by decide +kernel

private def box5148_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram2_left.bind (run row5148Orientation.signs 6 0xba73a3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_8_gram3_run0 : Option (Grid 12) := box5148_8_gram3_run0Rows.map Grid.ofRows
private theorem box5148_8_gram3_run0_eq : (box5148_8_gram2_left.bind (run row5148Orientation.signs 6 0xba73a3b2b3a2ba62ba32a621)) = box5148_8_gram3_run0 := by decide +kernel

private theorem box5148_8_gram3_run : box5148_8_gram2_left.bind (run row5148Orientation.signs 6 0xba73a3b2b3a2ba62ba32a621) = box5148_8_gram3_run0 :=
  box5148_8_gram3_run0_eq

def box5148_8_gram3 : Tree 12 := .close 6 0xba73a3b2b3a2ba62ba32a621
private theorem box5148_8_gram3_checked : box5148_8_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram3_run (by decide +kernel)

private def box5148_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram2_right.bind (run row5148Orientation.signs 3 0xa031a132a162))).map Grid.toRows)
private def box5148_8_gram4_run0 : Option (Grid 12) := box5148_8_gram4_run0Rows.map Grid.ofRows
private theorem box5148_8_gram4_run0_eq : (box5148_8_gram2_right.bind (run row5148Orientation.signs 3 0xa031a132a162)) = box5148_8_gram4_run0 := by decide +kernel

private theorem box5148_8_gram4_run : box5148_8_gram2_right.bind (run row5148Orientation.signs 3 0xa031a132a162) = box5148_8_gram4_run0 :=
  box5148_8_gram4_run0_eq

private def box5148_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram4_run0 0 0 2 3 (82735117221331) false).map Grid.toRows)
private def box5148_8_gram4_left : Option (Grid 12) := box5148_8_gram4_leftRows.map Grid.ofRows
private theorem box5148_8_gram4_left_eq : splitChild? row5148Orientation.signs box5148_8_gram4_run0 0 0 2 3 (82735117221331) false = box5148_8_gram4_left := by decide +kernel

private def box5148_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram4_run0 0 0 2 3 (82735117221331) true).map Grid.toRows)
private def box5148_8_gram4_right : Option (Grid 12) := box5148_8_gram4_rightRows.map Grid.ofRows
private theorem box5148_8_gram4_right_eq : splitChild? row5148Orientation.signs box5148_8_gram4_run0 0 0 2 3 (82735117221331) true = box5148_8_gram4_right := by decide +kernel

private def box5148_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram4_left.bind (run row5148Orientation.signs 6 0xb0a7b063b362a062ba326032))).map Grid.toRows)
private def box5148_8_gram5_run0 : Option (Grid 12) := box5148_8_gram5_run0Rows.map Grid.ofRows
private theorem box5148_8_gram5_run0_eq : (box5148_8_gram4_left.bind (run row5148Orientation.signs 6 0xb0a7b063b362a062ba326032)) = box5148_8_gram5_run0 := by decide +kernel

private theorem box5148_8_gram5_run : box5148_8_gram4_left.bind (run row5148Orientation.signs 6 0xb0a7b063b362a062ba326032) = box5148_8_gram5_run0 :=
  box5148_8_gram5_run0_eq

def box5148_8_gram5 : Tree 12 := .close 6 0xb0a7b063b362a062ba326032
private theorem box5148_8_gram5_checked : box5148_8_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram5_run (by decide +kernel)

private def box5148_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram4_right.bind (run row5148Orientation.signs 6 0xa32121303210a132a3212130))).map Grid.toRows)
private def box5148_8_gram6_run0 : Option (Grid 12) := box5148_8_gram6_run0Rows.map Grid.ofRows
private theorem box5148_8_gram6_run0_eq : (box5148_8_gram4_right.bind (run row5148Orientation.signs 6 0xa32121303210a132a3212130)) = box5148_8_gram6_run0 := by decide +kernel

private theorem box5148_8_gram6_run : box5148_8_gram4_right.bind (run row5148Orientation.signs 6 0xa32121303210a132a3212130) = box5148_8_gram6_run0 :=
  box5148_8_gram6_run0_eq

def box5148_8_gram6 : Tree 12 := .close 6 0xa32121303210a132a3212130
private theorem box5148_8_gram6_checked : box5148_8_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram6_run (by decide +kernel)

def box5148_8_gram4 : Tree 12 := .split 3 0xa031a132a162 2 3 (82735117221331) box5148_8_gram5 box5148_8_gram6
private theorem box5148_8_gram4_checked : box5148_8_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram4_run box5148_8_gram4_left_eq box5148_8_gram4_right_eq box5148_8_gram5_checked box5148_8_gram6_checked

def box5148_8_gram2 : Tree 12 := .split 9 0xa38787a3a162a38787a3a683a38787a3a387 2 10 (68451477373796) box5148_8_gram3 box5148_8_gram4
private theorem box5148_8_gram2_checked : box5148_8_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram2_run box5148_8_gram2_left_eq box5148_8_gram2_right_eq box5148_8_gram3_checked box5148_8_gram4_checked

private def box5148_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063a6b2b362a062ba32603232a0a230a062a073a6b2ba32))).map Grid.toRows)
private def box5148_8_gram7_run0 : Option (Grid 12) := box5148_8_gram7_run0Rows.map Grid.ofRows
private theorem box5148_8_gram7_run0_eq : (box5148_8_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063a6b2b362a062ba32603232a0a230a062a073a6b2ba32)) = box5148_8_gram7_run0 := by decide +kernel

private def box5148_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram7_run0.bind (run row5148Orientation.signs 6 0xb0a7b0a6b063a6b2b362a062))).map Grid.toRows)
private def box5148_8_gram7_run8 : Option (Grid 12) := box5148_8_gram7_run8Rows.map Grid.ofRows
private theorem box5148_8_gram7_run8_eq : (box5148_8_gram7_run0.bind (run row5148Orientation.signs 6 0xb0a7b0a6b063a6b2b362a062)) = box5148_8_gram7_run8 := by decide +kernel

private theorem box5148_8_gram7_run : box5148_8_gram1_right.bind (run row5148Orientation.signs 14 0xb0a7b0a6b063a6b2b362a062ba32603232a0a230a062a073a6b2ba32) = box5148_8_gram7_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0xb0a7b0a6b063a6b2b362a062ba32603232a0a230a062a073a6b2ba32 box5148_8_gram7_run0_eq (box5148_8_gram7_run8_eq)

def box5148_8_gram7 : Tree 12 := .close 14 0xb0a7b0a6b063a6b2b362a062ba32603232a0a230a062a073a6b2ba32
private theorem box5148_8_gram7_checked : box5148_8_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram7_run (by decide +kernel)

def box5148_8_gram1 : Tree 12 := .split 15 0xb36232106032213032103261213032103261213032612130321021303210 3 10 (-83567690755010) box5148_8_gram2 box5148_8_gram7
private theorem box5148_8_gram1_checked : box5148_8_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram1_run box5148_8_gram1_left_eq box5148_8_gram1_right_eq box5148_8_gram2_checked box5148_8_gram7_checked

private def box5148_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram0_right.bind (run row5148Orientation.signs 8 0x32102130321032612130321032612130))).map Grid.toRows)
private def box5148_8_gram8_run0 : Option (Grid 12) := box5148_8_gram8_run0Rows.map Grid.ofRows
private theorem box5148_8_gram8_run0_eq : (box5148_8_gram0_right.bind (run row5148Orientation.signs 8 0x32102130321032612130321032612130)) = box5148_8_gram8_run0 := by decide +kernel

private theorem box5148_8_gram8_run : box5148_8_gram0_right.bind (run row5148Orientation.signs 8 0x32102130321032612130321032612130) = box5148_8_gram8_run0 :=
  box5148_8_gram8_run0_eq

private def box5148_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram8_run0 0 0 3 10 (-83567690755010) false).map Grid.toRows)
private def box5148_8_gram8_left : Option (Grid 12) := box5148_8_gram8_leftRows.map Grid.ofRows
private theorem box5148_8_gram8_left_eq : splitChild? row5148Orientation.signs box5148_8_gram8_run0 0 0 3 10 (-83567690755010) false = box5148_8_gram8_left := by decide +kernel

private def box5148_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram8_run0 0 0 3 10 (-83567690755010) true).map Grid.toRows)
private def box5148_8_gram8_right : Option (Grid 12) := box5148_8_gram8_rightRows.map Grid.ofRows
private theorem box5148_8_gram8_right_eq : splitChild? row5148Orientation.signs box5148_8_gram8_run0 0 0 3 10 (-83567690755010) true = box5148_8_gram8_right := by decide +kernel

private def box5148_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram8_left.bind (run row5148Orientation.signs 5 0xa683a38787a3a387a483))).map Grid.toRows)
private def box5148_8_gram9_run0 : Option (Grid 12) := box5148_8_gram9_run0Rows.map Grid.ofRows
private theorem box5148_8_gram9_run0_eq : (box5148_8_gram8_left.bind (run row5148Orientation.signs 5 0xa683a38787a3a387a483)) = box5148_8_gram9_run0 := by decide +kernel

private theorem box5148_8_gram9_run : box5148_8_gram8_left.bind (run row5148Orientation.signs 5 0xa683a38787a3a387a483) = box5148_8_gram9_run0 :=
  box5148_8_gram9_run0_eq

private def box5148_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram9_run0 0 0 2 10 (160892363325204) false).map Grid.toRows)
private def box5148_8_gram9_left : Option (Grid 12) := box5148_8_gram9_leftRows.map Grid.ofRows
private theorem box5148_8_gram9_left_eq : splitChild? row5148Orientation.signs box5148_8_gram9_run0 0 0 2 10 (160892363325204) false = box5148_8_gram9_left := by decide +kernel

private def box5148_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram9_run0 0 0 2 10 (160892363325204) true).map Grid.toRows)
private def box5148_8_gram9_right : Option (Grid 12) := box5148_8_gram9_rightRows.map Grid.ofRows
private theorem box5148_8_gram9_right_eq : splitChild? row5148Orientation.signs box5148_8_gram9_run0 0 0 2 10 (160892363325204) true = box5148_8_gram9_right := by decide +kernel

private def box5148_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram9_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_8_gram10_run0 : Option (Grid 12) := box5148_8_gram10_run0Rows.map Grid.ofRows
private theorem box5148_8_gram10_run0_eq : (box5148_8_gram9_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_8_gram10_run0 := by decide +kernel

private theorem box5148_8_gram10_run : box5148_8_gram9_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_8_gram10_run0 :=
  box5148_8_gram10_run0_eq

private def box5148_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram10_run0 0 0 2 3 (82735117221331) false).map Grid.toRows)
private def box5148_8_gram10_left : Option (Grid 12) := box5148_8_gram10_leftRows.map Grid.ofRows
private theorem box5148_8_gram10_left_eq : splitChild? row5148Orientation.signs box5148_8_gram10_run0 0 0 2 3 (82735117221331) false = box5148_8_gram10_left := by decide +kernel

private def box5148_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram10_run0 0 0 2 3 (82735117221331) true).map Grid.toRows)
private def box5148_8_gram10_right : Option (Grid 12) := box5148_8_gram10_rightRows.map Grid.ofRows
private theorem box5148_8_gram10_right_eq : splitChild? row5148Orientation.signs box5148_8_gram10_run0 0 0 2 3 (82735117221331) true = box5148_8_gram10_right := by decide +kernel

private def box5148_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram10_left.bind (run row5148Orientation.signs 8 0xb06360323261a03161302130a062a632a1326032ba73b362))).map Grid.toRows)
private def box5148_8_gram11_run0 : Option (Grid 12) := box5148_8_gram11_run0Rows.map Grid.ofRows
private theorem box5148_8_gram11_run0_eq : (box5148_8_gram10_left.bind (run row5148Orientation.signs 8 0xb06360323261a03161302130a062a632a1326032ba73b362)) = box5148_8_gram11_run0 := by decide +kernel

private def box5148_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram11_run0.bind (run row5148Orientation.signs 4 0xb06360323261a031))).map Grid.toRows)
private def box5148_8_gram11_run8 : Option (Grid 12) := box5148_8_gram11_run8Rows.map Grid.ofRows
private theorem box5148_8_gram11_run8_eq : (box5148_8_gram11_run0.bind (run row5148Orientation.signs 4 0xb06360323261a031)) = box5148_8_gram11_run8 := by decide +kernel

private theorem box5148_8_gram11_run : box5148_8_gram10_left.bind (run row5148Orientation.signs 12 0xb06360323261a03161302130a062a632a1326032ba73b362) = box5148_8_gram11_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0xb06360323261a03161302130a062a632a1326032ba73b362 box5148_8_gram11_run0_eq (box5148_8_gram11_run8_eq)

private def box5148_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram11_run8 0 0 3 10 (-111292458142525) false).map Grid.toRows)
private def box5148_8_gram11_left : Option (Grid 12) := box5148_8_gram11_leftRows.map Grid.ofRows
private theorem box5148_8_gram11_left_eq : splitChild? row5148Orientation.signs box5148_8_gram11_run8 0 0 3 10 (-111292458142525) false = box5148_8_gram11_left := by decide +kernel

private def box5148_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram11_run8 0 0 3 10 (-111292458142525) true).map Grid.toRows)
private def box5148_8_gram11_right : Option (Grid 12) := box5148_8_gram11_rightRows.map Grid.ofRows
private theorem box5148_8_gram11_right_eq : splitChild? row5148Orientation.signs box5148_8_gram11_run8 0 0 3 10 (-111292458142525) true = box5148_8_gram11_right := by decide +kernel

private def box5148_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a38787a3b063b3a2a031ba70b3a783a7a062a632a132))).map Grid.toRows)
private def box5148_8_gram12_run0 : Option (Grid 12) := box5148_8_gram12_run0Rows.map Grid.ofRows
private theorem box5148_8_gram12_run0_eq : (box5148_8_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a38787a3b063b3a2a031ba70b3a783a7a062a632a132)) = box5148_8_gram12_run0 := by decide +kernel

private def box5148_8_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram12_run0.bind (run row5148Orientation.signs 7 0x32b6b2a3b3a2ba70a38787a3b063))).map Grid.toRows)
private def box5148_8_gram12_run8 : Option (Grid 12) := box5148_8_gram12_run8Rows.map Grid.ofRows
private theorem box5148_8_gram12_run8_eq : (box5148_8_gram12_run0.bind (run row5148Orientation.signs 7 0x32b6b2a3b3a2ba70a38787a3b063)) = box5148_8_gram12_run8 := by decide +kernel

private theorem box5148_8_gram12_run : box5148_8_gram11_left.bind (run row5148Orientation.signs 15 0x32b6b2a3b3a2ba70a38787a3b063b3a2a031ba70b3a783a7a062a632a132) = box5148_8_gram12_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x32b6b2a3b3a2ba70a38787a3b063b3a2a031ba70b3a783a7a062a632a132 box5148_8_gram12_run0_eq (box5148_8_gram12_run8_eq)

def box5148_8_gram12 : Tree 12 := .close 15 0x32b6b2a3b3a2ba70a38787a3b063b3a2a031ba70b3a783a7a062a632a132
private theorem box5148_8_gram12_checked : box5148_8_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram12_run (by decide +kernel)

private def box5148_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram11_right.bind (run row5148Orientation.signs 5 0xba73a3b2b3a2ba32ba70))).map Grid.toRows)
private def box5148_8_gram13_run0 : Option (Grid 12) := box5148_8_gram13_run0Rows.map Grid.ofRows
private theorem box5148_8_gram13_run0_eq : (box5148_8_gram11_right.bind (run row5148Orientation.signs 5 0xba73a3b2b3a2ba32ba70)) = box5148_8_gram13_run0 := by decide +kernel

private theorem box5148_8_gram13_run : box5148_8_gram11_right.bind (run row5148Orientation.signs 5 0xba73a3b2b3a2ba32ba70) = box5148_8_gram13_run0 :=
  box5148_8_gram13_run0_eq

def box5148_8_gram13 : Tree 12 := .close 5 0xba73a3b2b3a2ba32ba70
private theorem box5148_8_gram13_checked : box5148_8_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram13_run (by decide +kernel)

def box5148_8_gram11 : Tree 12 := .split 12 0xb06360323261a03161302130a062a632a1326032ba73b362 3 10 (-111292458142525) box5148_8_gram12 box5148_8_gram13
private theorem box5148_8_gram11_checked : box5148_8_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram11_run box5148_8_gram11_left_eq box5148_8_gram11_right_eq box5148_8_gram12_checked box5148_8_gram13_checked

private def box5148_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram10_right.bind (run row5148Orientation.signs 8 0xa062a632a132403143214230213042a88263b063b36260324031432142303210432172302130421032104031432121304210321042a88263a1622130))).map Grid.toRows)
private def box5148_8_gram14_run0 : Option (Grid 12) := box5148_8_gram14_run0Rows.map Grid.ofRows
private theorem box5148_8_gram14_run0_eq : (box5148_8_gram10_right.bind (run row5148Orientation.signs 8 0xa062a632a132403143214230213042a88263b063b36260324031432142303210432172302130421032104031432121304210321042a88263a1622130)) = box5148_8_gram14_run0 := by decide +kernel

private def box5148_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram14_run0.bind (run row5148Orientation.signs 8 0xa062a632a132403143214230213042a88263b063b36260324031432142303210432172302130421032104031))).map Grid.toRows)
private def box5148_8_gram14_run8 : Option (Grid 12) := box5148_8_gram14_run8Rows.map Grid.ofRows
private theorem box5148_8_gram14_run8_eq : (box5148_8_gram14_run0.bind (run row5148Orientation.signs 8 0xa062a632a132403143214230213042a88263b063b36260324031432142303210432172302130421032104031)) = box5148_8_gram14_run8 := by decide +kernel

private def box5148_8_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram14_run8.bind (run row5148Orientation.signs 8 0xa062a632a132403143214230213042a88263b063b362603240314321))).map Grid.toRows)
private def box5148_8_gram14_run16 : Option (Grid 12) := box5148_8_gram14_run16Rows.map Grid.ofRows
private theorem box5148_8_gram14_run16_eq : (box5148_8_gram14_run8.bind (run row5148Orientation.signs 8 0xa062a632a132403143214230213042a88263b063b362603240314321)) = box5148_8_gram14_run16 := by decide +kernel

private def box5148_8_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram14_run16.bind (run row5148Orientation.signs 6 0xa062a632a132403143214230))).map Grid.toRows)
private def box5148_8_gram14_run24 : Option (Grid 12) := box5148_8_gram14_run24Rows.map Grid.ofRows
private theorem box5148_8_gram14_run24_eq : (box5148_8_gram14_run16.bind (run row5148Orientation.signs 6 0xa062a632a132403143214230)) = box5148_8_gram14_run24 := by decide +kernel

private theorem box5148_8_gram14_run : box5148_8_gram10_right.bind (run row5148Orientation.signs 30 0xa062a632a132403143214230213042a88263b063b36260324031432142303210432172302130421032104031432121304210321042a88263a1622130) = box5148_8_gram14_run24 :=
  run_from_eq row5148Orientation.signs 8 22 0xa062a632a132403143214230213042a88263b063b36260324031432142303210432172302130421032104031432121304210321042a88263a1622130 box5148_8_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 14 0xa062a632a132403143214230213042a88263b063b36260324031432142303210432172302130421032104031 box5148_8_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 6 0xa062a632a132403143214230213042a88263b063b362603240314321 box5148_8_gram14_run16_eq (box5148_8_gram14_run24_eq)))

private def box5148_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram14_run24 0 0 3 10 (-111292458142525) false).map Grid.toRows)
private def box5148_8_gram14_left : Option (Grid 12) := box5148_8_gram14_leftRows.map Grid.ofRows
private theorem box5148_8_gram14_left_eq : splitChild? row5148Orientation.signs box5148_8_gram14_run24 0 0 3 10 (-111292458142525) false = box5148_8_gram14_left := by decide +kernel

private def box5148_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram14_run24 0 0 3 10 (-111292458142525) true).map Grid.toRows)
private def box5148_8_gram14_right : Option (Grid 12) := box5148_8_gram14_rightRows.map Grid.ofRows
private theorem box5148_8_gram14_right_eq : splitChild? row5148Orientation.signs box5148_8_gram14_run24 0 0 3 10 (-111292458142525) true = box5148_8_gram14_right := by decide +kernel

private def box5148_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram14_left.bind (run row5148Orientation.signs 8 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a23143214230a38787a3748342838243a13240314321423042a883a7a38787a3a483))).map Grid.toRows)
private def box5148_8_gram15_run0 : Option (Grid 12) := box5148_8_gram15_run0Rows.map Grid.ofRows
private theorem box5148_8_gram15_run0_eq : (box5148_8_gram14_left.bind (run row5148Orientation.signs 8 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a23143214230a38787a3748342838243a13240314321423042a883a7a38787a3a483)) = box5148_8_gram15_run0 := by decide +kernel

private def box5148_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram15_run0.bind (run row5148Orientation.signs 8 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a23143214230a38787a3748342838243a132))).map Grid.toRows)
private def box5148_8_gram15_run8 : Option (Grid 12) := box5148_8_gram15_run8Rows.map Grid.ofRows
private theorem box5148_8_gram15_run8_eq : (box5148_8_gram15_run0.bind (run row5148Orientation.signs 8 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a23143214230a38787a3748342838243a132)) = box5148_8_gram15_run8 := by decide +kernel

private def box5148_8_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram15_run8.bind (run row5148Orientation.signs 8 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a231))).map Grid.toRows)
private def box5148_8_gram15_run16 : Option (Grid 12) := box5148_8_gram15_run16Rows.map Grid.ofRows
private theorem box5148_8_gram15_run16_eq : (box5148_8_gram15_run8.bind (run row5148Orientation.signs 8 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a231)) = box5148_8_gram15_run16 := by decide +kernel

private def box5148_8_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram15_run16.bind (run row5148Orientation.signs 6 0x32a7a38772a575a487a374a3))).map Grid.toRows)
private def box5148_8_gram15_run24 : Option (Grid 12) := box5148_8_gram15_run24Rows.map Grid.ofRows
private theorem box5148_8_gram15_run24_eq : (box5148_8_gram15_run16.bind (run row5148Orientation.signs 6 0x32a7a38772a575a487a374a3)) = box5148_8_gram15_run24 := by decide +kernel

private theorem box5148_8_gram15_run : box5148_8_gram14_left.bind (run row5148Orientation.signs 30 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a23143214230a38787a3748342838243a13240314321423042a883a7a38787a3a483) = box5148_8_gram15_run24 :=
  run_from_eq row5148Orientation.signs 8 22 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a23143214230a38787a3748342838243a13240314321423042a883a7a38787a3a483 box5148_8_gram15_run0_eq (run_from_eq row5148Orientation.signs 8 14 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a23143214230a38787a3748342838243a132 box5148_8_gram15_run8_eq (run_from_eq row5148Orientation.signs 8 6 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a231 box5148_8_gram15_run16_eq (box5148_8_gram15_run24_eq)))

def box5148_8_gram15 : Tree 12 := .close 30 0x32a7a38772a575a487a374a372a3a483a2838243724354a2a432a23143214230a38787a3748342838243a13240314321423042a883a7a38787a3a483
private theorem box5148_8_gram15_checked : box5148_8_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram15_run (by decide +kernel)

private def box5148_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram14_right.bind (run row5148Orientation.signs 8 0xba323241ba7042a3a483b063b3a2a432a2314321ba70423042a840a3a483ba73a132a032a431a031403143214230))).map Grid.toRows)
private def box5148_8_gram16_run0 : Option (Grid 12) := box5148_8_gram16_run0Rows.map Grid.ofRows
private theorem box5148_8_gram16_run0_eq : (box5148_8_gram14_right.bind (run row5148Orientation.signs 8 0xba323241ba7042a3a483b063b3a2a432a2314321ba70423042a840a3a483ba73a132a032a431a031403143214230)) = box5148_8_gram16_run0 := by decide +kernel

private def box5148_8_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram16_run0.bind (run row5148Orientation.signs 8 0xba323241ba7042a3a483b063b3a2a432a2314321ba70423042a840a3a483))).map Grid.toRows)
private def box5148_8_gram16_run8 : Option (Grid 12) := box5148_8_gram16_run8Rows.map Grid.ofRows
private theorem box5148_8_gram16_run8_eq : (box5148_8_gram16_run0.bind (run row5148Orientation.signs 8 0xba323241ba7042a3a483b063b3a2a432a2314321ba70423042a840a3a483)) = box5148_8_gram16_run8 := by decide +kernel

private def box5148_8_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram16_run8.bind (run row5148Orientation.signs 7 0xba323241ba7042a3a483b063b3a2))).map Grid.toRows)
private def box5148_8_gram16_run16 : Option (Grid 12) := box5148_8_gram16_run16Rows.map Grid.ofRows
private theorem box5148_8_gram16_run16_eq : (box5148_8_gram16_run8.bind (run row5148Orientation.signs 7 0xba323241ba7042a3a483b063b3a2)) = box5148_8_gram16_run16 := by decide +kernel

private theorem box5148_8_gram16_run : box5148_8_gram14_right.bind (run row5148Orientation.signs 23 0xba323241ba7042a3a483b063b3a2a432a2314321ba70423042a840a3a483ba73a132a032a431a031403143214230) = box5148_8_gram16_run16 :=
  run_from_eq row5148Orientation.signs 8 15 0xba323241ba7042a3a483b063b3a2a432a2314321ba70423042a840a3a483ba73a132a032a431a031403143214230 box5148_8_gram16_run0_eq (run_from_eq row5148Orientation.signs 8 7 0xba323241ba7042a3a483b063b3a2a432a2314321ba70423042a840a3a483 box5148_8_gram16_run8_eq (box5148_8_gram16_run16_eq))

def box5148_8_gram16 : Tree 12 := .close 23 0xba323241ba7042a3a483b063b3a2a432a2314321ba70423042a840a3a483ba73a132a032a431a031403143214230
private theorem box5148_8_gram16_checked : box5148_8_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram16_run (by decide +kernel)

def box5148_8_gram14 : Tree 12 := .split 30 0xa062a632a132403143214230213042a88263b063b36260324031432142303210432172302130421032104031432121304210321042a88263a1622130 3 10 (-111292458142525) box5148_8_gram15 box5148_8_gram16
private theorem box5148_8_gram14_checked : box5148_8_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram14_run box5148_8_gram14_left_eq box5148_8_gram14_right_eq box5148_8_gram15_checked box5148_8_gram16_checked

def box5148_8_gram10 : Tree 12 := .split 1 0xa162 2 3 (82735117221331) box5148_8_gram11 box5148_8_gram14
private theorem box5148_8_gram10_checked : box5148_8_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram10_run box5148_8_gram10_left_eq box5148_8_gram10_right_eq box5148_8_gram11_checked box5148_8_gram14_checked

private def box5148_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_8_gram17_run0 : Option (Grid 12) := box5148_8_gram17_run0Rows.map Grid.ofRows
private theorem box5148_8_gram17_run0_eq : (box5148_8_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_8_gram17_run0 := by decide +kernel

private theorem box5148_8_gram17_run : box5148_8_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_8_gram17_run0 :=
  box5148_8_gram17_run0_eq

private def box5148_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram17_run0 0 0 2 3 (82735117221331) false).map Grid.toRows)
private def box5148_8_gram17_left : Option (Grid 12) := box5148_8_gram17_leftRows.map Grid.ofRows
private theorem box5148_8_gram17_left_eq : splitChild? row5148Orientation.signs box5148_8_gram17_run0 0 0 2 3 (82735117221331) false = box5148_8_gram17_left := by decide +kernel

private def box5148_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram17_run0 0 0 2 3 (82735117221331) true).map Grid.toRows)
private def box5148_8_gram17_right : Option (Grid 12) := box5148_8_gram17_rightRows.map Grid.ofRows
private theorem box5148_8_gram17_right_eq : splitChild? row5148Orientation.signs box5148_8_gram17_run0 0 0 2 3 (82735117221331) true = box5148_8_gram17_right := by decide +kernel

private def box5148_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram17_left.bind (run row5148Orientation.signs 8 0x8062603232612130826385a232616130213082636032326161302130603232612130))).map Grid.toRows)
private def box5148_8_gram18_run0 : Option (Grid 12) := box5148_8_gram18_run0Rows.map Grid.ofRows
private theorem box5148_8_gram18_run0_eq : (box5148_8_gram17_left.bind (run row5148Orientation.signs 8 0x8062603232612130826385a232616130213082636032326161302130603232612130)) = box5148_8_gram18_run0 := by decide +kernel

private def box5148_8_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram18_run0.bind (run row5148Orientation.signs 8 0x8062603232612130826385a2326161302130))).map Grid.toRows)
private def box5148_8_gram18_run8 : Option (Grid 12) := box5148_8_gram18_run8Rows.map Grid.ofRows
private theorem box5148_8_gram18_run8_eq : (box5148_8_gram18_run0.bind (run row5148Orientation.signs 8 0x8062603232612130826385a2326161302130)) = box5148_8_gram18_run8 := by decide +kernel

private def box5148_8_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram18_run8.bind (run row5148Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5148_8_gram18_run16 : Option (Grid 12) := box5148_8_gram18_run16Rows.map Grid.ofRows
private theorem box5148_8_gram18_run16_eq : (box5148_8_gram18_run8.bind (run row5148Orientation.signs 1 0x8062)) = box5148_8_gram18_run16 := by decide +kernel

private theorem box5148_8_gram18_run : box5148_8_gram17_left.bind (run row5148Orientation.signs 17 0x8062603232612130826385a232616130213082636032326161302130603232612130) = box5148_8_gram18_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0x8062603232612130826385a232616130213082636032326161302130603232612130 box5148_8_gram18_run0_eq (run_from_eq row5148Orientation.signs 8 1 0x8062603232612130826385a2326161302130 box5148_8_gram18_run8_eq (box5148_8_gram18_run16_eq))

private def box5148_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram18_run16 0 0 3 10 (-111292458142525) false).map Grid.toRows)
private def box5148_8_gram18_left : Option (Grid 12) := box5148_8_gram18_leftRows.map Grid.ofRows
private theorem box5148_8_gram18_left_eq : splitChild? row5148Orientation.signs box5148_8_gram18_run16 0 0 3 10 (-111292458142525) false = box5148_8_gram18_left := by decide +kernel

private def box5148_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram18_run16 0 0 3 10 (-111292458142525) true).map Grid.toRows)
private def box5148_8_gram18_right : Option (Grid 12) := box5148_8_gram18_rightRows.map Grid.ofRows
private theorem box5148_8_gram18_right_eq : splitChild? row5148Orientation.signs box5148_8_gram18_run16 0 0 3 10 (-111292458142525) true = box5148_8_gram18_right := by decide +kernel

private def box5148_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram18_left.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8a38787a3a6834283826380635062432142a883a7a38787a3a48365a2a6324210))).map Grid.toRows)
private def box5148_8_gram19_run0 : Option (Grid 12) := box5148_8_gram19_run0Rows.map Grid.ofRows
private theorem box5148_8_gram19_run0_eq : (box5148_8_gram18_left.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8a38787a3a6834283826380635062432142a883a7a38787a3a48365a2a6324210)) = box5148_8_gram19_run0 := by decide +kernel

private def box5148_8_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram19_run0.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8a38787a3a68342838263806350624321))).map Grid.toRows)
private def box5148_8_gram19_run8 : Option (Grid 12) := box5148_8_gram19_run8Rows.map Grid.ofRows
private theorem box5148_8_gram19_run8_eq : (box5148_8_gram19_run0.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8a38787a3a68342838263806350624321)) = box5148_8_gram19_run8 := by decide +kernel

private def box5148_8_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram19_run8.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8))).map Grid.toRows)
private def box5148_8_gram19_run16 : Option (Grid 12) := box5148_8_gram19_run16Rows.map Grid.ofRows
private theorem box5148_8_gram19_run16_eq : (box5148_8_gram19_run8.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8)) = box5148_8_gram19_run16 := by decide +kernel

private def box5148_8_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram19_run16.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683))).map Grid.toRows)
private def box5148_8_gram19_run24 : Option (Grid 12) := box5148_8_gram19_run24Rows.map Grid.ofRows
private theorem box5148_8_gram19_run24_eq : (box5148_8_gram19_run16.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683)) = box5148_8_gram19_run24 := by decide +kernel

private def box5148_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram19_run24.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362))).map Grid.toRows)
private def box5148_8_gram19_run32 : Option (Grid 12) := box5148_8_gram19_run32Rows.map Grid.ofRows
private theorem box5148_8_gram19_run32_eq : (box5148_8_gram19_run24.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362)) = box5148_8_gram19_run32 := by decide +kernel

private def box5148_8_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram19_run32.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a3758350838043506285324031432142304210))).map Grid.toRows)
private def box5148_8_gram19_run40 : Option (Grid 12) := box5148_8_gram19_run40Rows.map Grid.ofRows
private theorem box5148_8_gram19_run40_eq : (box5148_8_gram19_run32.bind (run row5148Orientation.signs 8 0x6530652053a7a38787a3758350838043506285324031432142304210)) = box5148_8_gram19_run40 := by decide +kernel

private def box5148_8_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram19_run40.bind (run row5148Orientation.signs 6 0x6530652053a7a38787a37583))).map Grid.toRows)
private def box5148_8_gram19_run48 : Option (Grid 12) := box5148_8_gram19_run48Rows.map Grid.ofRows
private theorem box5148_8_gram19_run48_eq : (box5148_8_gram19_run40.bind (run row5148Orientation.signs 6 0x6530652053a7a38787a37583)) = box5148_8_gram19_run48 := by decide +kernel

private theorem box5148_8_gram19_run : box5148_8_gram18_left.bind (run row5148Orientation.signs 54 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8a38787a3a6834283826380635062432142a883a7a38787a3a48365a2a6324210) = box5148_8_gram19_run48 :=
  run_from_eq row5148Orientation.signs 8 46 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8a38787a3a6834283826380635062432142a883a7a38787a3a48365a2a6324210 box5148_8_gram19_run0_eq (run_from_eq row5148Orientation.signs 8 38 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8a38787a3a68342838263806350624321 box5148_8_gram19_run8_eq (run_from_eq row5148Orientation.signs 8 30 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8 box5148_8_gram19_run16_eq (run_from_eq row5148Orientation.signs 8 22 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683 box5148_8_gram19_run24_eq (run_from_eq row5148Orientation.signs 8 14 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362 box5148_8_gram19_run32_eq (run_from_eq row5148Orientation.signs 8 6 0x6530652053a7a38787a3758350838043506285324031432142304210 box5148_8_gram19_run40_eq (box5148_8_gram19_run48_eq))))))

def box5148_8_gram19 : Tree 12 := .close 54 0x6530652053a7a38787a375835083804350628532403143214230421053a7a38787a375834283408365a25362403143217580421053a7a38787a3a683428385a265a2806240314321758042a8a38787a3a6834283826380635062432142a883a7a38787a3a48365a2a6324210
private theorem box5148_8_gram19_checked : box5148_8_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram19_run (by decide +kernel)

private def box5148_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram18_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683))).map Grid.toRows)
private def box5148_8_gram20_run0 : Option (Grid 12) := box5148_8_gram20_run0Rows.map Grid.ofRows
private theorem box5148_8_gram20_run0_eq : (box5148_8_gram18_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683)) = box5148_8_gram20_run0 := by decide +kernel

private theorem box5148_8_gram20_run : box5148_8_gram18_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683) = box5148_8_gram20_run0 :=
  box5148_8_gram20_run0_eq

private def box5148_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram20_run0 0 0 2 10 (184002584813056) false).map Grid.toRows)
private def box5148_8_gram20_left : Option (Grid 12) := box5148_8_gram20_leftRows.map Grid.ofRows
private theorem box5148_8_gram20_left_eq : splitChild? row5148Orientation.signs box5148_8_gram20_run0 0 0 2 10 (184002584813056) false = box5148_8_gram20_left := by decide +kernel

private def box5148_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram20_run0 0 0 2 10 (184002584813056) true).map Grid.toRows)
private def box5148_8_gram20_right : Option (Grid 12) := box5148_8_gram20_rightRows.map Grid.ofRows
private theorem box5148_8_gram20_right_eq : splitChild? row5148Orientation.signs box5148_8_gram20_run0 0 0 2 10 (184002584813056) true = box5148_8_gram20_right := by decide +kernel

private def box5148_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram20_left.bind (run row5148Orientation.signs 8 0xa53253a7758053a25362506285a265a2))).map Grid.toRows)
private def box5148_8_gram21_run0 : Option (Grid 12) := box5148_8_gram21_run0Rows.map Grid.ofRows
private theorem box5148_8_gram21_run0_eq : (box5148_8_gram20_left.bind (run row5148Orientation.signs 8 0xa53253a7758053a25362506285a265a2)) = box5148_8_gram21_run0 := by decide +kernel

private theorem box5148_8_gram21_run : box5148_8_gram20_left.bind (run row5148Orientation.signs 8 0xa53253a7758053a25362506285a265a2) = box5148_8_gram21_run0 :=
  box5148_8_gram21_run0_eq

def box5148_8_gram21 : Tree 12 := .close 8 0xa53253a7758053a25362506285a265a2
private theorem box5148_8_gram21_checked : box5148_8_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram21_run (by decide +kernel)

private def box5148_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram20_right.bind (run row5148Orientation.signs 8 0xa5323250532053a732a575a375835063a25353625062a352653253a77583758053a753625062758085a265a2a652a632))).map Grid.toRows)
private def box5148_8_gram22_run0 : Option (Grid 12) := box5148_8_gram22_run0Rows.map Grid.ofRows
private theorem box5148_8_gram22_run0_eq : (box5148_8_gram20_right.bind (run row5148Orientation.signs 8 0xa5323250532053a732a575a375835063a25353625062a352653253a77583758053a753625062758085a265a2a652a632)) = box5148_8_gram22_run0 := by decide +kernel

private def box5148_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram22_run0.bind (run row5148Orientation.signs 8 0xa5323250532053a732a575a375835063a25353625062a352653253a775837580))).map Grid.toRows)
private def box5148_8_gram22_run8 : Option (Grid 12) := box5148_8_gram22_run8Rows.map Grid.ofRows
private theorem box5148_8_gram22_run8_eq : (box5148_8_gram22_run0.bind (run row5148Orientation.signs 8 0xa5323250532053a732a575a375835063a25353625062a352653253a775837580)) = box5148_8_gram22_run8 := by decide +kernel

private def box5148_8_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram22_run8.bind (run row5148Orientation.signs 8 0xa5323250532053a732a575a375835063))).map Grid.toRows)
private def box5148_8_gram22_run16 : Option (Grid 12) := box5148_8_gram22_run16Rows.map Grid.ofRows
private theorem box5148_8_gram22_run16_eq : (box5148_8_gram22_run8.bind (run row5148Orientation.signs 8 0xa5323250532053a732a575a375835063)) = box5148_8_gram22_run16 := by decide +kernel

private theorem box5148_8_gram22_run : box5148_8_gram20_right.bind (run row5148Orientation.signs 24 0xa5323250532053a732a575a375835063a25353625062a352653253a77583758053a753625062758085a265a2a652a632) = box5148_8_gram22_run16 :=
  run_from_eq row5148Orientation.signs 8 16 0xa5323250532053a732a575a375835063a25353625062a352653253a77583758053a753625062758085a265a2a652a632 box5148_8_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 8 0xa5323250532053a732a575a375835063a25353625062a352653253a775837580 box5148_8_gram22_run8_eq (box5148_8_gram22_run16_eq))

def box5148_8_gram22 : Tree 12 := .close 24 0xa5323250532053a732a575a375835063a25353625062a352653253a77583758053a753625062758085a265a2a652a632
private theorem box5148_8_gram22_checked : box5148_8_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram22_run (by decide +kernel)

def box5148_8_gram20 : Tree 12 := .split 4 0x506265a287a3a683 2 10 (184002584813056) box5148_8_gram21 box5148_8_gram22
private theorem box5148_8_gram20_checked : box5148_8_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram20_run box5148_8_gram20_left_eq box5148_8_gram20_right_eq box5148_8_gram21_checked box5148_8_gram22_checked

def box5148_8_gram18 : Tree 12 := .split 17 0x8062603232612130826385a232616130213082636032326161302130603232612130 3 10 (-111292458142525) box5148_8_gram19 box5148_8_gram20
private theorem box5148_8_gram18_checked : box5148_8_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram18_run box5148_8_gram18_left_eq box5148_8_gram18_right_eq box5148_8_gram19_checked box5148_8_gram20_checked

private def box5148_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram17_right.bind (run row5148Orientation.signs 8 0x603232108263213032102130321021303210213032102130))).map Grid.toRows)
private def box5148_8_gram23_run0 : Option (Grid 12) := box5148_8_gram23_run0Rows.map Grid.ofRows
private theorem box5148_8_gram23_run0_eq : (box5148_8_gram17_right.bind (run row5148Orientation.signs 8 0x603232108263213032102130321021303210213032102130)) = box5148_8_gram23_run0 := by decide +kernel

private def box5148_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram23_run0.bind (run row5148Orientation.signs 4 0x6032321082632130))).map Grid.toRows)
private def box5148_8_gram23_run8 : Option (Grid 12) := box5148_8_gram23_run8Rows.map Grid.ofRows
private theorem box5148_8_gram23_run8_eq : (box5148_8_gram23_run0.bind (run row5148Orientation.signs 4 0x6032321082632130)) = box5148_8_gram23_run8 := by decide +kernel

private theorem box5148_8_gram23_run : box5148_8_gram17_right.bind (run row5148Orientation.signs 12 0x603232108263213032102130321021303210213032102130) = box5148_8_gram23_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0x603232108263213032102130321021303210213032102130 box5148_8_gram23_run0_eq (box5148_8_gram23_run8_eq)

private def box5148_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram23_run8 0 0 3 10 (-111292458142525) false).map Grid.toRows)
private def box5148_8_gram23_left : Option (Grid 12) := box5148_8_gram23_leftRows.map Grid.ofRows
private theorem box5148_8_gram23_left_eq : splitChild? row5148Orientation.signs box5148_8_gram23_run8 0 0 3 10 (-111292458142525) false = box5148_8_gram23_left := by decide +kernel

private def box5148_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram23_run8 0 0 3 10 (-111292458142525) true).map Grid.toRows)
private def box5148_8_gram23_right : Option (Grid 12) := box5148_8_gram23_rightRows.map Grid.ofRows
private theorem box5148_8_gram23_right_eq : splitChild? row5148Orientation.signs box5148_8_gram23_run8 0 0 3 10 (-111292458142525) true = box5148_8_gram23_right := by decide +kernel

private def box5148_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram23_left.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321423042a8a38787a3a683a483826340314321421042a883a7a38787a382a3a483))).map Grid.toRows)
private def box5148_8_gram24_run0 : Option (Grid 12) := box5148_8_gram24_run0Rows.map Grid.ofRows
private theorem box5148_8_gram24_run0_eq : (box5148_8_gram23_left.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321423042a8a38787a3a683a483826340314321421042a883a7a38787a382a3a483)) = box5148_8_gram24_run0 := by decide +kernel

private def box5148_8_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram24_run0.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321423042a8a38787a3a683a48382634031))).map Grid.toRows)
private def box5148_8_gram24_run8 : Option (Grid 12) := box5148_8_gram24_run8Rows.map Grid.ofRows
private theorem box5148_8_gram24_run8_eq : (box5148_8_gram24_run0.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321423042a8a38787a3a683a48382634031)) = box5148_8_gram24_run8 := by decide +kernel

private def box5148_8_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram24_run8.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321))).map Grid.toRows)
private def box5148_8_gram24_run16 : Option (Grid 12) := box5148_8_gram24_run16Rows.map Grid.ofRows
private theorem box5148_8_gram24_run16_eq : (box5148_8_gram24_run8.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321)) = box5148_8_gram24_run16 := by decide +kernel

private def box5148_8_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram24_run16.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483))).map Grid.toRows)
private def box5148_8_gram24_run24 : Option (Grid 12) := box5148_8_gram24_run24Rows.map Grid.ofRows
private theorem box5148_8_gram24_run24_eq : (box5148_8_gram24_run16.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483)) = box5148_8_gram24_run24 := by decide +kernel

private def box5148_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram24_run24.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a0837083804380624031432175808230423042837083804353625062))).map Grid.toRows)
private def box5148_8_gram24_run32 : Option (Grid 12) := box5148_8_gram24_run32Rows.map Grid.ofRows
private theorem box5148_8_gram24_run32_eq : (box5148_8_gram24_run24.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a0837083804380624031432175808230423042837083804353625062)) = box5148_8_gram24_run32 := by decide +kernel

private def box5148_8_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram24_run32.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321))).map Grid.toRows)
private def box5148_8_gram24_run40 : Option (Grid 12) := box5148_8_gram24_run40Rows.map Grid.ofRows
private theorem box5148_8_gram24_run40_eq : (box5148_8_gram24_run32.bind (run row5148Orientation.signs 8 0x85323241853053a750a7a3874283a08370838043806240314321)) = box5148_8_gram24_run40 := by decide +kernel

private def box5148_8_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram24_run40.bind (run row5148Orientation.signs 5 0x85323241853053a750a7))).map Grid.toRows)
private def box5148_8_gram24_run48 : Option (Grid 12) := box5148_8_gram24_run48Rows.map Grid.ofRows
private theorem box5148_8_gram24_run48_eq : (box5148_8_gram24_run40.bind (run row5148Orientation.signs 5 0x85323241853053a750a7)) = box5148_8_gram24_run48 := by decide +kernel

private theorem box5148_8_gram24_run : box5148_8_gram23_left.bind (run row5148Orientation.signs 53 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321423042a8a38787a3a683a483826340314321421042a883a7a38787a382a3a483) = box5148_8_gram24_run48 :=
  run_from_eq row5148Orientation.signs 8 45 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321423042a8a38787a3a683a483826340314321421042a883a7a38787a382a3a483 box5148_8_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 37 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321423042a8a38787a3a683a48382634031 box5148_8_gram24_run8_eq (run_from_eq row5148Orientation.signs 8 29 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321 box5148_8_gram24_run16_eq (run_from_eq row5148Orientation.signs 8 21 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483 box5148_8_gram24_run24_eq (run_from_eq row5148Orientation.signs 8 13 0x85323241853053a750a7a3874283a0837083804380624031432175808230423042837083804353625062 box5148_8_gram24_run32_eq (run_from_eq row5148Orientation.signs 8 5 0x85323241853053a750a7a3874283a08370838043806240314321 box5148_8_gram24_run40_eq (box5148_8_gram24_run48_eq))))))

def box5148_8_gram24 : Tree 12 := .close 53 0x85323241853053a750a7a3874283a08370838043806240314321758082304230428370838043536250628031403143214021423042a887a3a483814385a265a28162a062806240314321423042a8a38787a3a683a483826340314321421042a883a7a38787a382a3a483
private theorem box5148_8_gram24_checked : box5148_8_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram24_run (by decide +kernel)

private def box5148_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram23_right.bind (run row5148Orientation.signs 2 0x421087a3))).map Grid.toRows)
private def box5148_8_gram25_run0 : Option (Grid 12) := box5148_8_gram25_run0Rows.map Grid.ofRows
private theorem box5148_8_gram25_run0_eq : (box5148_8_gram23_right.bind (run row5148Orientation.signs 2 0x421087a3)) = box5148_8_gram25_run0 := by decide +kernel

private theorem box5148_8_gram25_run : box5148_8_gram23_right.bind (run row5148Orientation.signs 2 0x421087a3) = box5148_8_gram25_run0 :=
  box5148_8_gram25_run0_eq

private def box5148_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram25_run0 0 0 2 10 (184002584813056) false).map Grid.toRows)
private def box5148_8_gram25_left : Option (Grid 12) := box5148_8_gram25_leftRows.map Grid.ofRows
private theorem box5148_8_gram25_left_eq : splitChild? row5148Orientation.signs box5148_8_gram25_run0 0 0 2 10 (184002584813056) false = box5148_8_gram25_left := by decide +kernel

private def box5148_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram25_run0 0 0 2 10 (184002584813056) true).map Grid.toRows)
private def box5148_8_gram25_right : Option (Grid 12) := box5148_8_gram25_rightRows.map Grid.ofRows
private theorem box5148_8_gram25_right_eq : splitChild? row5148Orientation.signs box5148_8_gram25_run0 0 0 2 10 (184002584813056) true = box5148_8_gram25_right := by decide +kernel

private def box5148_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram25_left.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a4837483824340314321423042a8a483a431a031403143214230a1324031432142a865a2a162))).map Grid.toRows)
private def box5148_8_gram26_run0 : Option (Grid 12) := box5148_8_gram26_run0Rows.map Grid.ofRows
private theorem box5148_8_gram26_run0_eq : (box5148_8_gram25_left.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a4837483824340314321423042a8a483a431a031403143214230a1324031432142a865a2a162)) = box5148_8_gram26_run0 := by decide +kernel

private def box5148_8_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram26_run0.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a4837483824340314321423042a8a483a431a0314031))).map Grid.toRows)
private def box5148_8_gram26_run8 : Option (Grid 12) := box5148_8_gram26_run8Rows.map Grid.ofRows
private theorem box5148_8_gram26_run8_eq : (box5148_8_gram26_run0.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a4837483824340314321423042a8a483a431a0314031)) = box5148_8_gram26_run8 := by decide +kernel

private def box5148_8_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram26_run8.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a48374838243))).map Grid.toRows)
private def box5148_8_gram26_run16 : Option (Grid 12) := box5148_8_gram26_run16Rows.map Grid.ofRows
private theorem box5148_8_gram26_run16_eq : (box5148_8_gram26_run8.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a48374838243)) = box5148_8_gram26_run16 := by decide +kernel

private def box5148_8_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram26_run16.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142))).map Grid.toRows)
private def box5148_8_gram26_run24 : Option (Grid 12) := box5148_8_gram26_run24Rows.map Grid.ofRows
private theorem box5148_8_gram26_run24_eq : (box5148_8_gram26_run16.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142)) = box5148_8_gram26_run24 := by decide +kernel

private def box5148_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram26_run24.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a7))).map Grid.toRows)
private def box5148_8_gram26_run32 : Option (Grid 12) := box5148_8_gram26_run32Rows.map Grid.ofRows
private theorem box5148_8_gram26_run32_eq : (box5148_8_gram26_run24.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a7)) = box5148_8_gram26_run32 := by decide +kernel

private def box5148_8_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram26_run32.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a432403282414031))).map Grid.toRows)
private def box5148_8_gram26_run40 : Option (Grid 12) := box5148_8_gram26_run40Rows.map Grid.ofRows
private theorem box5148_8_gram26_run40_eq : (box5148_8_gram26_run32.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a432403282414031)) = box5148_8_gram26_run40 := by decide +kernel

private def box5148_8_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram26_run40.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a2))).map Grid.toRows)
private def box5148_8_gram26_run48 : Option (Grid 12) := box5148_8_gram26_run48Rows.map Grid.ofRows
private theorem box5148_8_gram26_run48_eq : (box5148_8_gram26_run40.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a2)) = box5148_8_gram26_run48 := by decide +kernel

private def box5148_8_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram26_run48.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7))).map Grid.toRows)
private def box5148_8_gram26_run56 : Option (Grid 12) := box5148_8_gram26_run56Rows.map Grid.ofRows
private theorem box5148_8_gram26_run56_eq : (box5148_8_gram26_run48.bind (run row5148Orientation.signs 8 0x503232513241514054305420512042a840a853a750a7)) = box5148_8_gram26_run56 := by decide +kernel

private def box5148_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram26_run56.bind (run row5148Orientation.signs 3 0x503232513241))).map Grid.toRows)
private def box5148_8_gram26_run64 : Option (Grid 12) := box5148_8_gram26_run64Rows.map Grid.ofRows
private theorem box5148_8_gram26_run64_eq : (box5148_8_gram26_run56.bind (run row5148Orientation.signs 3 0x503232513241)) = box5148_8_gram26_run64 := by decide +kernel

private theorem box5148_8_gram26_run : box5148_8_gram25_left.bind (run row5148Orientation.signs 67 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a4837483824340314321423042a8a483a431a031403143214230a1324031432142a865a2a162) = box5148_8_gram26_run64 :=
  run_from_eq row5148Orientation.signs 8 59 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a4837483824340314321423042a8a483a431a031403143214230a1324031432142a865a2a162 box5148_8_gram26_run0_eq (run_from_eq row5148Orientation.signs 8 51 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a4837483824340314321423042a8a483a431a0314031 box5148_8_gram26_run8_eq (run_from_eq row5148Orientation.signs 8 43 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a48374838243 box5148_8_gram26_run16_eq (run_from_eq row5148Orientation.signs 8 35 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142 box5148_8_gram26_run24_eq (run_from_eq row5148Orientation.signs 8 27 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a7 box5148_8_gram26_run32_eq (run_from_eq row5148Orientation.signs 8 19 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a432403282414031 box5148_8_gram26_run40_eq (run_from_eq row5148Orientation.signs 8 11 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a2 box5148_8_gram26_run48_eq (run_from_eq row5148Orientation.signs 8 3 0x503232513241514054305420512042a840a853a750a7 box5148_8_gram26_run56_eq (box5148_8_gram26_run64_eq))))))))

def box5148_8_gram26 : Tree 12 := .close 67 0x503232513241514054305420512042a840a853a750a7a084a48375438243a0438043704354a253a2536280625062a4324032824140316521432175404230512074a842a853a774a354a3a48382438143816250625142a43240314321423042a8a4837483824340314321423042a8a483a431a031403143214230a1324031432142a865a2a162
private theorem box5148_8_gram26_checked : box5148_8_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram26_run (by decide +kernel)

private def box5148_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram25_right.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a75063506265327580532050635062653253205063653253a7758085a253628062506282a365a2a652a632))).map Grid.toRows)
private def box5148_8_gram27_run0 : Option (Grid 12) := box5148_8_gram27_run0Rows.map Grid.ofRows
private theorem box5148_8_gram27_run0_eq : (box5148_8_gram25_right.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a75063506265327580532050635062653253205063653253a7758085a253628062506282a365a2a652a632)) = box5148_8_gram27_run0 := by decide +kernel

private def box5148_8_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram27_run0.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a75063506265327580532050635062653253205063653253a77580))).map Grid.toRows)
private def box5148_8_gram27_run8 : Option (Grid 12) := box5148_8_gram27_run8Rows.map Grid.ofRows
private theorem box5148_8_gram27_run8_eq : (box5148_8_gram27_run0.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a75063506265327580532050635062653253205063653253a77580)) = box5148_8_gram27_run8 := by decide +kernel

private def box5148_8_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram27_run8.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a750635062653275805320))).map Grid.toRows)
private def box5148_8_gram27_run16 : Option (Grid 12) := box5148_8_gram27_run16Rows.map Grid.ofRows
private theorem box5148_8_gram27_run16_eq : (box5148_8_gram27_run8.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a750635062653275805320)) = box5148_8_gram27_run16 := by decide +kernel

private def box5148_8_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram27_run16.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a7506350626532))).map Grid.toRows)
private def box5148_8_gram27_run24 : Option (Grid 12) := box5148_8_gram27_run24Rows.map Grid.ofRows
private theorem box5148_8_gram27_run24_eq : (box5148_8_gram27_run16.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a7506350626532)) = box5148_8_gram27_run24 := by decide +kernel

private def box5148_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram27_run24.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063))).map Grid.toRows)
private def box5148_8_gram27_run32 : Option (Grid 12) := box5148_8_gram27_run32Rows.map Grid.ofRows
private theorem box5148_8_gram27_run32_eq : (box5148_8_gram27_run24.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063)) = box5148_8_gram27_run32 := by decide +kernel

private def box5148_8_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram27_run32.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580))).map Grid.toRows)
private def box5148_8_gram27_run40 : Option (Grid 12) := box5148_8_gram27_run40Rows.map Grid.ofRows
private theorem box5148_8_gram27_run40_eq : (box5148_8_gram27_run32.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580)) = box5148_8_gram27_run40 := by decide +kernel

private def box5148_8_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram27_run40.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a35063))).map Grid.toRows)
private def box5148_8_gram27_run48 : Option (Grid 12) := box5148_8_gram27_run48Rows.map Grid.ofRows
private theorem box5148_8_gram27_run48_eq : (box5148_8_gram27_run40.bind (run row5148Orientation.signs 8 0x53a7758350637580532053a785a35063)) = box5148_8_gram27_run48 := by decide +kernel

private theorem box5148_8_gram27_run : box5148_8_gram25_right.bind (run row5148Orientation.signs 56 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a75063506265327580532050635062653253205063653253a7758085a253628062506282a365a2a652a632) = box5148_8_gram27_run48 :=
  run_from_eq row5148Orientation.signs 8 48 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a75063506265327580532050635062653253205063653253a7758085a253628062506282a365a2a652a632 box5148_8_gram27_run0_eq (run_from_eq row5148Orientation.signs 8 40 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a75063506265327580532050635062653253205063653253a77580 box5148_8_gram27_run8_eq (run_from_eq row5148Orientation.signs 8 32 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a750635062653275805320 box5148_8_gram27_run16_eq (run_from_eq row5148Orientation.signs 8 24 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a7506350626532 box5148_8_gram27_run24_eq (run_from_eq row5148Orientation.signs 8 16 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063 box5148_8_gram27_run32_eq (run_from_eq row5148Orientation.signs 8 8 0x53a7758350637580532053a785a350637580532053a785a35063506265327580 box5148_8_gram27_run40_eq (box5148_8_gram27_run48_eq))))))

private def box5148_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram27_run48 0 0 3 10 (-97430074448768) false).map Grid.toRows)
private def box5148_8_gram27_left : Option (Grid 12) := box5148_8_gram27_leftRows.map Grid.ofRows
private theorem box5148_8_gram27_left_eq : splitChild? row5148Orientation.signs box5148_8_gram27_run48 0 0 3 10 (-97430074448768) false = box5148_8_gram27_left := by decide +kernel

private def box5148_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram27_run48 0 0 3 10 (-97430074448768) true).map Grid.toRows)
private def box5148_8_gram27_right : Option (Grid 12) := box5148_8_gram27_rightRows.map Grid.ofRows
private theorem box5148_8_gram27_right_eq : splitChild? row5148Orientation.signs box5148_8_gram27_run48 0 0 3 10 (-97430074448768) true = box5148_8_gram27_right := by decide +kernel

private def box5148_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram27_left.bind (run row5148Orientation.signs 4 0x1063615251325120))).map Grid.toRows)
private def box5148_8_gram28_run0 : Option (Grid 12) := box5148_8_gram28_run0Rows.map Grid.ofRows
private theorem box5148_8_gram28_run0_eq : (box5148_8_gram27_left.bind (run row5148Orientation.signs 4 0x1063615251325120)) = box5148_8_gram28_run0 := by decide +kernel

private theorem box5148_8_gram28_run : box5148_8_gram27_left.bind (run row5148Orientation.signs 4 0x1063615251325120) = box5148_8_gram28_run0 :=
  box5148_8_gram28_run0_eq

def box5148_8_gram28 : Tree 12 := .close 4 0x1063615251325120
private theorem box5148_8_gram28_checked : box5148_8_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram28_run (by decide +kernel)

private def box5148_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram27_right.bind (run row5148Orientation.signs 4 0x1063615251325120))).map Grid.toRows)
private def box5148_8_gram29_run0 : Option (Grid 12) := box5148_8_gram29_run0Rows.map Grid.ofRows
private theorem box5148_8_gram29_run0_eq : (box5148_8_gram27_right.bind (run row5148Orientation.signs 4 0x1063615251325120)) = box5148_8_gram29_run0 := by decide +kernel

private theorem box5148_8_gram29_run : box5148_8_gram27_right.bind (run row5148Orientation.signs 4 0x1063615251325120) = box5148_8_gram29_run0 :=
  box5148_8_gram29_run0_eq

def box5148_8_gram29 : Tree 12 := .close 4 0x1063615251325120
private theorem box5148_8_gram29_checked : box5148_8_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram29_run (by decide +kernel)

def box5148_8_gram27 : Tree 12 := .split 56 0x53a7758350637580532053a785a350637580532053a785a35063506265327580532085a3506350626532532053a75063506265327580532053a75063506265327580532053a75063506265327580532050635062653253205063653253a7758085a253628062506282a365a2a652a632 3 10 (-97430074448768) box5148_8_gram28 box5148_8_gram29
private theorem box5148_8_gram27_checked : box5148_8_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram27_run box5148_8_gram27_left_eq box5148_8_gram27_right_eq box5148_8_gram28_checked box5148_8_gram29_checked

def box5148_8_gram25 : Tree 12 := .split 2 0x421087a3 2 10 (184002584813056) box5148_8_gram26 box5148_8_gram27
private theorem box5148_8_gram25_checked : box5148_8_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram25_run box5148_8_gram25_left_eq box5148_8_gram25_right_eq box5148_8_gram26_checked box5148_8_gram27_checked

def box5148_8_gram23 : Tree 12 := .split 12 0x603232108263213032102130321021303210213032102130 3 10 (-111292458142525) box5148_8_gram24 box5148_8_gram25
private theorem box5148_8_gram23_checked : box5148_8_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram23_run box5148_8_gram23_left_eq box5148_8_gram23_right_eq box5148_8_gram24_checked box5148_8_gram25_checked

def box5148_8_gram17 : Tree 12 := .split 1 0xa652 2 3 (82735117221331) box5148_8_gram18 box5148_8_gram23
private theorem box5148_8_gram17_checked : box5148_8_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram17_run box5148_8_gram17_left_eq box5148_8_gram17_right_eq box5148_8_gram18_checked box5148_8_gram23_checked

def box5148_8_gram9 : Tree 12 := .split 5 0xa683a38787a3a387a483 2 10 (160892363325204) box5148_8_gram10 box5148_8_gram17
private theorem box5148_8_gram9_checked : box5148_8_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram9_run box5148_8_gram9_left_eq box5148_8_gram9_right_eq box5148_8_gram10_checked box5148_8_gram17_checked

private def box5148_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_8_gram30_run0 : Option (Grid 12) := box5148_8_gram30_run0Rows.map Grid.ofRows
private theorem box5148_8_gram30_run0_eq : (box5148_8_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_8_gram30_run0 := by decide +kernel

private theorem box5148_8_gram30_run : box5148_8_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_8_gram30_run0 :=
  box5148_8_gram30_run0_eq

private def box5148_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram30_run0 0 0 2 10 (160892363325204) false).map Grid.toRows)
private def box5148_8_gram30_left : Option (Grid 12) := box5148_8_gram30_leftRows.map Grid.ofRows
private theorem box5148_8_gram30_left_eq : splitChild? row5148Orientation.signs box5148_8_gram30_run0 0 0 2 10 (160892363325204) false = box5148_8_gram30_left := by decide +kernel

private def box5148_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram30_run0 0 0 2 10 (160892363325204) true).map Grid.toRows)
private def box5148_8_gram30_right : Option (Grid 12) := box5148_8_gram30_rightRows.map Grid.ofRows
private theorem box5148_8_gram30_right_eq : splitChild? row5148Orientation.signs box5148_8_gram30_run0 0 0 2 10 (160892363325204) true = box5148_8_gram30_right := by decide +kernel

private def box5148_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram30_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_8_gram31_run0 : Option (Grid 12) := box5148_8_gram31_run0Rows.map Grid.ofRows
private theorem box5148_8_gram31_run0_eq : (box5148_8_gram30_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_8_gram31_run0 := by decide +kernel

private theorem box5148_8_gram31_run : box5148_8_gram30_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_8_gram31_run0 :=
  box5148_8_gram31_run0_eq

private def box5148_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram31_run0 0 0 2 3 (82735117221331) false).map Grid.toRows)
private def box5148_8_gram31_left : Option (Grid 12) := box5148_8_gram31_leftRows.map Grid.ofRows
private theorem box5148_8_gram31_left_eq : splitChild? row5148Orientation.signs box5148_8_gram31_run0 0 0 2 3 (82735117221331) false = box5148_8_gram31_left := by decide +kernel

private def box5148_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram31_run0 0 0 2 3 (82735117221331) true).map Grid.toRows)
private def box5148_8_gram31_right : Option (Grid 12) := box5148_8_gram31_rightRows.map Grid.ofRows
private theorem box5148_8_gram31_right_eq : splitChild? row5148Orientation.signs box5148_8_gram31_run0 0 0 2 3 (82735117221331) true = box5148_8_gram31_right := by decide +kernel

private def box5148_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram31_left.bind (run row5148Orientation.signs 8 0xa320a0b7b063a062ba32603232612163a6b2b362ba32))).map Grid.toRows)
private def box5148_8_gram32_run0 : Option (Grid 12) := box5148_8_gram32_run0Rows.map Grid.ofRows
private theorem box5148_8_gram32_run0_eq : (box5148_8_gram31_left.bind (run row5148Orientation.signs 8 0xa320a0b7b063a062ba32603232612163a6b2b362ba32)) = box5148_8_gram32_run0 := by decide +kernel

private def box5148_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram32_run0.bind (run row5148Orientation.signs 3 0xa320a0b7b063))).map Grid.toRows)
private def box5148_8_gram32_run8 : Option (Grid 12) := box5148_8_gram32_run8Rows.map Grid.ofRows
private theorem box5148_8_gram32_run8_eq : (box5148_8_gram32_run0.bind (run row5148Orientation.signs 3 0xa320a0b7b063)) = box5148_8_gram32_run8 := by decide +kernel

private theorem box5148_8_gram32_run : box5148_8_gram31_left.bind (run row5148Orientation.signs 11 0xa320a0b7b063a062ba32603232612163a6b2b362ba32) = box5148_8_gram32_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0xa320a0b7b063a062ba32603232612163a6b2b362ba32 box5148_8_gram32_run0_eq (box5148_8_gram32_run8_eq)

def box5148_8_gram32 : Tree 12 := .close 11 0xa320a0b7b063a062ba32603232612163a6b2b362ba32
private theorem box5148_8_gram32_checked : box5148_8_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram32_run (by decide +kernel)

private def box5148_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram31_right.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a840a3a4838263a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130))).map Grid.toRows)
private def box5148_8_gram33_run0 : Option (Grid 12) := box5148_8_gram33_run0Rows.map Grid.ofRows
private theorem box5148_8_gram33_run0_eq : (box5148_8_gram31_right.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a840a3a4838263a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130)) = box5148_8_gram33_run0 := by decide +kernel

private def box5148_8_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram33_run0.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a840a3a4838263a0626032a4314031432121304210321042a88263))).map Grid.toRows)
private def box5148_8_gram33_run8 : Option (Grid 12) := box5148_8_gram33_run8Rows.map Grid.ofRows
private theorem box5148_8_gram33_run8_eq : (box5148_8_gram33_run0.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a840a3a4838263a0626032a4314031432121304210321042a88263)) = box5148_8_gram33_run8 := by decide +kernel

private def box5148_8_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram33_run8.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a840a3a4838263a0626032))).map Grid.toRows)
private def box5148_8_gram33_run16 : Option (Grid 12) := box5148_8_gram33_run16Rows.map Grid.ofRows
private theorem box5148_8_gram33_run16_eq : (box5148_8_gram33_run8.bind (run row5148Orientation.signs 8 0xa48343a2a4324321423042a840a3a4838263a0626032)) = box5148_8_gram33_run16 := by decide +kernel

private def box5148_8_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram33_run16.bind (run row5148Orientation.signs 3 0xa48343a2a432))).map Grid.toRows)
private def box5148_8_gram33_run24 : Option (Grid 12) := box5148_8_gram33_run24Rows.map Grid.ofRows
private theorem box5148_8_gram33_run24_eq : (box5148_8_gram33_run16.bind (run row5148Orientation.signs 3 0xa48343a2a432)) = box5148_8_gram33_run24 := by decide +kernel

private theorem box5148_8_gram33_run : box5148_8_gram31_right.bind (run row5148Orientation.signs 27 0xa48343a2a4324321423042a840a3a4838263a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130) = box5148_8_gram33_run24 :=
  run_from_eq row5148Orientation.signs 8 19 0xa48343a2a4324321423042a840a3a4838263a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130 box5148_8_gram33_run0_eq (run_from_eq row5148Orientation.signs 8 11 0xa48343a2a4324321423042a840a3a4838263a0626032a4314031432121304210321042a88263 box5148_8_gram33_run8_eq (run_from_eq row5148Orientation.signs 8 3 0xa48343a2a4324321423042a840a3a4838263a0626032 box5148_8_gram33_run16_eq (box5148_8_gram33_run24_eq)))

def box5148_8_gram33 : Tree 12 := .close 27 0xa48343a2a4324321423042a840a3a4838263a0626032a4314031432121304210321042a88263a6b2ba32a132a43121303210a1322130
private theorem box5148_8_gram33_checked : box5148_8_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram33_run (by decide +kernel)

def box5148_8_gram31 : Tree 12 := .split 1 0xa162 2 3 (82735117221331) box5148_8_gram32 box5148_8_gram33
private theorem box5148_8_gram31_checked : box5148_8_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram31_run box5148_8_gram31_left_eq box5148_8_gram31_right_eq box5148_8_gram32_checked box5148_8_gram33_checked

private def box5148_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram30_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_8_gram34_run0 : Option (Grid 12) := box5148_8_gram34_run0Rows.map Grid.ofRows
private theorem box5148_8_gram34_run0_eq : (box5148_8_gram30_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_8_gram34_run0 := by decide +kernel

private theorem box5148_8_gram34_run : box5148_8_gram30_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_8_gram34_run0 :=
  box5148_8_gram34_run0_eq

private def box5148_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram34_run0 0 0 2 3 (82735117221331) false).map Grid.toRows)
private def box5148_8_gram34_left : Option (Grid 12) := box5148_8_gram34_leftRows.map Grid.ofRows
private theorem box5148_8_gram34_left_eq : splitChild? row5148Orientation.signs box5148_8_gram34_run0 0 0 2 3 (82735117221331) false = box5148_8_gram34_left := by decide +kernel

private def box5148_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram34_run0 0 0 2 3 (82735117221331) true).map Grid.toRows)
private def box5148_8_gram34_right : Option (Grid 12) := box5148_8_gram34_rightRows.map Grid.ofRows
private theorem box5148_8_gram34_right_eq : splitChild? row5148Orientation.signs box5148_8_gram34_run0 0 0 2 3 (82735117221331) true = box5148_8_gram34_right := by decide +kernel

private def box5148_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram34_left.bind (run row5148Orientation.signs 8 0x326161302130b06385a26032326121308263b362))).map Grid.toRows)
private def box5148_8_gram35_run0 : Option (Grid 12) := box5148_8_gram35_run0Rows.map Grid.ofRows
private theorem box5148_8_gram35_run0_eq : (box5148_8_gram34_left.bind (run row5148Orientation.signs 8 0x326161302130b06385a26032326121308263b362)) = box5148_8_gram35_run0 := by decide +kernel

private def box5148_8_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram35_run0.bind (run row5148Orientation.signs 2 0x32616130))).map Grid.toRows)
private def box5148_8_gram35_run8 : Option (Grid 12) := box5148_8_gram35_run8Rows.map Grid.ofRows
private theorem box5148_8_gram35_run8_eq : (box5148_8_gram35_run0.bind (run row5148Orientation.signs 2 0x32616130)) = box5148_8_gram35_run8 := by decide +kernel

private theorem box5148_8_gram35_run : box5148_8_gram34_left.bind (run row5148Orientation.signs 10 0x326161302130b06385a26032326121308263b362) = box5148_8_gram35_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x326161302130b06385a26032326121308263b362 box5148_8_gram35_run0_eq (box5148_8_gram35_run8_eq)

private def box5148_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram35_run8 0 0 3 10 (-52899362576551) false).map Grid.toRows)
private def box5148_8_gram35_left : Option (Grid 12) := box5148_8_gram35_leftRows.map Grid.ofRows
private theorem box5148_8_gram35_left_eq : splitChild? row5148Orientation.signs box5148_8_gram35_run8 0 0 3 10 (-52899362576551) false = box5148_8_gram35_left := by decide +kernel

private def box5148_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram35_run8 0 0 3 10 (-52899362576551) true).map Grid.toRows)
private def box5148_8_gram35_right : Option (Grid 12) := box5148_8_gram35_rightRows.map Grid.ofRows
private theorem box5148_8_gram35_right_eq : splitChild? row5148Orientation.signs box5148_8_gram35_run8 0 0 3 10 (-52899362576551) true = box5148_8_gram35_right := by decide +kernel

private def box5148_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram35_left.bind (run row5148Orientation.signs 2 0x87a3ba73))).map Grid.toRows)
private def box5148_8_gram36_run0 : Option (Grid 12) := box5148_8_gram36_run0Rows.map Grid.ofRows
private theorem box5148_8_gram36_run0_eq : (box5148_8_gram35_left.bind (run row5148Orientation.signs 2 0x87a3ba73)) = box5148_8_gram36_run0 := by decide +kernel

private theorem box5148_8_gram36_run : box5148_8_gram35_left.bind (run row5148Orientation.signs 2 0x87a3ba73) = box5148_8_gram36_run0 :=
  box5148_8_gram36_run0_eq

private def box5148_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram36_run0 0 0 2 10 (184002584813056) false).map Grid.toRows)
private def box5148_8_gram36_left : Option (Grid 12) := box5148_8_gram36_leftRows.map Grid.ofRows
private theorem box5148_8_gram36_left_eq : splitChild? row5148Orientation.signs box5148_8_gram36_run0 0 0 2 10 (184002584813056) false = box5148_8_gram36_left := by decide +kernel

private def box5148_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram36_run0 0 0 2 10 (184002584813056) true).map Grid.toRows)
private def box5148_8_gram36_right : Option (Grid 12) := box5148_8_gram36_rightRows.map Grid.ofRows
private theorem box5148_8_gram36_right_eq : splitChild? row5148Orientation.signs box5148_8_gram36_run0 0 0 2 10 (184002584813056) true = box5148_8_gram36_right := by decide +kernel

private def box5148_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram36_left.bind (run row5148Orientation.signs 8 0xa3b2b3a2ba32ba70a0b7b3a7a062ba32a632))).map Grid.toRows)
private def box5148_8_gram37_run0 : Option (Grid 12) := box5148_8_gram37_run0Rows.map Grid.ofRows
private theorem box5148_8_gram37_run0_eq : (box5148_8_gram36_left.bind (run row5148Orientation.signs 8 0xa3b2b3a2ba32ba70a0b7b3a7a062ba32a632)) = box5148_8_gram37_run0 := by decide +kernel

private def box5148_8_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram37_run0.bind (run row5148Orientation.signs 1 0xa3b2))).map Grid.toRows)
private def box5148_8_gram37_run8 : Option (Grid 12) := box5148_8_gram37_run8Rows.map Grid.ofRows
private theorem box5148_8_gram37_run8_eq : (box5148_8_gram37_run0.bind (run row5148Orientation.signs 1 0xa3b2)) = box5148_8_gram37_run8 := by decide +kernel

private theorem box5148_8_gram37_run : box5148_8_gram36_left.bind (run row5148Orientation.signs 9 0xa3b2b3a2ba32ba70a0b7b3a7a062ba32a632) = box5148_8_gram37_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa3b2b3a2ba32ba70a0b7b3a7a062ba32a632 box5148_8_gram37_run0_eq (box5148_8_gram37_run8_eq)

def box5148_8_gram37 : Tree 12 := .close 9 0xa3b2b3a2ba32ba70a0b7b3a7a062ba32a632
private theorem box5148_8_gram37_checked : box5148_8_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram37_run (by decide +kernel)

private def box5148_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram36_right.bind (run row5148Orientation.signs 8 0xa37575a3758353a2a35253a785a375a353a2536285a265a2a652))).map Grid.toRows)
private def box5148_8_gram38_run0 : Option (Grid 12) := box5148_8_gram38_run0Rows.map Grid.ofRows
private theorem box5148_8_gram38_run0_eq : (box5148_8_gram36_right.bind (run row5148Orientation.signs 8 0xa37575a3758353a2a35253a785a375a353a2536285a265a2a652)) = box5148_8_gram38_run0 := by decide +kernel

private def box5148_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram38_run0.bind (run row5148Orientation.signs 5 0xa37575a3758353a2a352))).map Grid.toRows)
private def box5148_8_gram38_run8 : Option (Grid 12) := box5148_8_gram38_run8Rows.map Grid.ofRows
private theorem box5148_8_gram38_run8_eq : (box5148_8_gram38_run0.bind (run row5148Orientation.signs 5 0xa37575a3758353a2a352)) = box5148_8_gram38_run8 := by decide +kernel

private theorem box5148_8_gram38_run : box5148_8_gram36_right.bind (run row5148Orientation.signs 13 0xa37575a3758353a2a35253a785a375a353a2536285a265a2a652) = box5148_8_gram38_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0xa37575a3758353a2a35253a785a375a353a2536285a265a2a652 box5148_8_gram38_run0_eq (box5148_8_gram38_run8_eq)

def box5148_8_gram38 : Tree 12 := .close 13 0xa37575a3758353a2a35253a785a375a353a2536285a265a2a652
private theorem box5148_8_gram38_checked : box5148_8_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram38_run (by decide +kernel)

def box5148_8_gram36 : Tree 12 := .split 2 0x87a3ba73 2 10 (184002584813056) box5148_8_gram37 box5148_8_gram38
private theorem box5148_8_gram36_checked : box5148_8_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram36_run box5148_8_gram36_left_eq box5148_8_gram36_right_eq box5148_8_gram37_checked box5148_8_gram38_checked

private def box5148_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram35_right.bind (run row5148Orientation.signs 4 0x5320506265a253a7))).map Grid.toRows)
private def box5148_8_gram39_run0 : Option (Grid 12) := box5148_8_gram39_run0Rows.map Grid.ofRows
private theorem box5148_8_gram39_run0_eq : (box5148_8_gram35_right.bind (run row5148Orientation.signs 4 0x5320506265a253a7)) = box5148_8_gram39_run0 := by decide +kernel

private theorem box5148_8_gram39_run : box5148_8_gram35_right.bind (run row5148Orientation.signs 4 0x5320506265a253a7) = box5148_8_gram39_run0 :=
  box5148_8_gram39_run0_eq

private def box5148_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram39_run0 0 0 2 10 (184002584813056) false).map Grid.toRows)
private def box5148_8_gram39_left : Option (Grid 12) := box5148_8_gram39_leftRows.map Grid.ofRows
private theorem box5148_8_gram39_left_eq : splitChild? row5148Orientation.signs box5148_8_gram39_run0 0 0 2 10 (184002584813056) false = box5148_8_gram39_left := by decide +kernel

private def box5148_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram39_run0 0 0 2 10 (184002584813056) true).map Grid.toRows)
private def box5148_8_gram39_right : Option (Grid 12) := box5148_8_gram39_rightRows.map Grid.ofRows
private theorem box5148_8_gram39_right_eq : splitChild? row5148Orientation.signs box5148_8_gram39_run0 0 0 2 10 (184002584813056) true = box5148_8_gram39_right := by decide +kernel

private def box5148_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram39_left.bind (run row5148Orientation.signs 1 0x82a3))).map Grid.toRows)
private def box5148_8_gram40_run0 : Option (Grid 12) := box5148_8_gram40_run0Rows.map Grid.ofRows
private theorem box5148_8_gram40_run0_eq : (box5148_8_gram39_left.bind (run row5148Orientation.signs 1 0x82a3)) = box5148_8_gram40_run0 := by decide +kernel

private theorem box5148_8_gram40_run : box5148_8_gram39_left.bind (run row5148Orientation.signs 1 0x82a3) = box5148_8_gram40_run0 :=
  box5148_8_gram40_run0_eq

def box5148_8_gram40 : Tree 12 := .close 1 0x82a3
private theorem box5148_8_gram40_checked : box5148_8_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram40_run (by decide +kernel)

private def box5148_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram39_right.bind (run row5148Orientation.signs 6 0x83628352328685a382a353a2))).map Grid.toRows)
private def box5148_8_gram41_run0 : Option (Grid 12) := box5148_8_gram41_run0Rows.map Grid.ofRows
private theorem box5148_8_gram41_run0_eq : (box5148_8_gram39_right.bind (run row5148Orientation.signs 6 0x83628352328685a382a353a2)) = box5148_8_gram41_run0 := by decide +kernel

private theorem box5148_8_gram41_run : box5148_8_gram39_right.bind (run row5148Orientation.signs 6 0x83628352328685a382a353a2) = box5148_8_gram41_run0 :=
  box5148_8_gram41_run0_eq

def box5148_8_gram41 : Tree 12 := .close 6 0x83628352328685a382a353a2
private theorem box5148_8_gram41_checked : box5148_8_gram41.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram41_run (by decide +kernel)

def box5148_8_gram39 : Tree 12 := .split 4 0x5320506265a253a7 2 10 (184002584813056) box5148_8_gram40 box5148_8_gram41
private theorem box5148_8_gram39_checked : box5148_8_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram39_run box5148_8_gram39_left_eq box5148_8_gram39_right_eq box5148_8_gram40_checked box5148_8_gram41_checked

def box5148_8_gram35 : Tree 12 := .split 10 0x326161302130b06385a26032326121308263b362 3 10 (-52899362576551) box5148_8_gram36 box5148_8_gram39
private theorem box5148_8_gram35_checked : box5148_8_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram35_run box5148_8_gram35_left_eq box5148_8_gram35_right_eq box5148_8_gram36_checked box5148_8_gram39_checked

private def box5148_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram34_right.bind (run row5148Orientation.signs 8 0x43813210826381622130532032102130321082635062613260322130321021303210213032102130))).map Grid.toRows)
private def box5148_8_gram42_run0 : Option (Grid 12) := box5148_8_gram42_run0Rows.map Grid.ofRows
private theorem box5148_8_gram42_run0_eq : (box5148_8_gram34_right.bind (run row5148Orientation.signs 8 0x43813210826381622130532032102130321082635062613260322130321021303210213032102130)) = box5148_8_gram42_run0 := by decide +kernel

private def box5148_8_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram42_run0.bind (run row5148Orientation.signs 8 0x438132108263816221305320321021303210826350626132))).map Grid.toRows)
private def box5148_8_gram42_run8 : Option (Grid 12) := box5148_8_gram42_run8Rows.map Grid.ofRows
private theorem box5148_8_gram42_run8_eq : (box5148_8_gram42_run0.bind (run row5148Orientation.signs 8 0x438132108263816221305320321021303210826350626132)) = box5148_8_gram42_run8 := by decide +kernel

private def box5148_8_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram42_run8.bind (run row5148Orientation.signs 4 0x4381321082638162))).map Grid.toRows)
private def box5148_8_gram42_run16 : Option (Grid 12) := box5148_8_gram42_run16Rows.map Grid.ofRows
private theorem box5148_8_gram42_run16_eq : (box5148_8_gram42_run8.bind (run row5148Orientation.signs 4 0x4381321082638162)) = box5148_8_gram42_run16 := by decide +kernel

private theorem box5148_8_gram42_run : box5148_8_gram34_right.bind (run row5148Orientation.signs 20 0x43813210826381622130532032102130321082635062613260322130321021303210213032102130) = box5148_8_gram42_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0x43813210826381622130532032102130321082635062613260322130321021303210213032102130 box5148_8_gram42_run0_eq (run_from_eq row5148Orientation.signs 8 4 0x438132108263816221305320321021303210826350626132 box5148_8_gram42_run8_eq (box5148_8_gram42_run16_eq))

private def box5148_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram42_run16 0 0 3 10 (-52899362576551) false).map Grid.toRows)
private def box5148_8_gram42_left : Option (Grid 12) := box5148_8_gram42_leftRows.map Grid.ofRows
private theorem box5148_8_gram42_left_eq : splitChild? row5148Orientation.signs box5148_8_gram42_run16 0 0 3 10 (-52899362576551) false = box5148_8_gram42_left := by decide +kernel

private def box5148_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram42_run16 0 0 3 10 (-52899362576551) true).map Grid.toRows)
private def box5148_8_gram42_right : Option (Grid 12) := box5148_8_gram42_rightRows.map Grid.ofRows
private theorem box5148_8_gram42_right_eq : splitChild? row5148Orientation.signs box5148_8_gram42_run16 0 0 3 10 (-52899362576551) true = box5148_8_gram42_right := by decide +kernel

private def box5148_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram42_left.bind (run row5148Orientation.signs 3 0x421087a34031))).map Grid.toRows)
private def box5148_8_gram43_run0 : Option (Grid 12) := box5148_8_gram43_run0Rows.map Grid.ofRows
private theorem box5148_8_gram43_run0_eq : (box5148_8_gram42_left.bind (run row5148Orientation.signs 3 0x421087a34031)) = box5148_8_gram43_run0 := by decide +kernel

private theorem box5148_8_gram43_run : box5148_8_gram42_left.bind (run row5148Orientation.signs 3 0x421087a34031) = box5148_8_gram43_run0 :=
  box5148_8_gram43_run0_eq

private def box5148_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram43_run0 0 0 2 10 (184002584813056) false).map Grid.toRows)
private def box5148_8_gram43_left : Option (Grid 12) := box5148_8_gram43_leftRows.map Grid.ofRows
private theorem box5148_8_gram43_left_eq : splitChild? row5148Orientation.signs box5148_8_gram43_run0 0 0 2 10 (184002584813056) false = box5148_8_gram43_left := by decide +kernel

private def box5148_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram43_run0 0 0 2 10 (184002584813056) true).map Grid.toRows)
private def box5148_8_gram43_right : Option (Grid 12) := box5148_8_gram43_rightRows.map Grid.ofRows
private theorem box5148_8_gram43_right_eq : splitChild? row5148Orientation.signs box5148_8_gram43_run0 0 0 2 10 (184002584813056) true = box5148_8_gram43_right := by decide +kernel

private def box5148_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram43_left.bind (run row5148Orientation.signs 8 0x713272a532a572a37583723153a772a585a375a371a353a25362a13285a265a2a162))).map Grid.toRows)
private def box5148_8_gram44_run0 : Option (Grid 12) := box5148_8_gram44_run0Rows.map Grid.ofRows
private theorem box5148_8_gram44_run0_eq : (box5148_8_gram43_left.bind (run row5148Orientation.signs 8 0x713272a532a572a37583723153a772a585a375a371a353a25362a13285a265a2a162)) = box5148_8_gram44_run0 := by decide +kernel

private def box5148_8_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram44_run0.bind (run row5148Orientation.signs 8 0x713272a532a572a37583723153a772a585a3))).map Grid.toRows)
private def box5148_8_gram44_run8 : Option (Grid 12) := box5148_8_gram44_run8Rows.map Grid.ofRows
private theorem box5148_8_gram44_run8_eq : (box5148_8_gram44_run0.bind (run row5148Orientation.signs 8 0x713272a532a572a37583723153a772a585a3)) = box5148_8_gram44_run8 := by decide +kernel

private def box5148_8_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram44_run8.bind (run row5148Orientation.signs 1 0x7132))).map Grid.toRows)
private def box5148_8_gram44_run16 : Option (Grid 12) := box5148_8_gram44_run16Rows.map Grid.ofRows
private theorem box5148_8_gram44_run16_eq : (box5148_8_gram44_run8.bind (run row5148Orientation.signs 1 0x7132)) = box5148_8_gram44_run16 := by decide +kernel

private theorem box5148_8_gram44_run : box5148_8_gram43_left.bind (run row5148Orientation.signs 17 0x713272a532a572a37583723153a772a585a375a371a353a25362a13285a265a2a162) = box5148_8_gram44_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0x713272a532a572a37583723153a772a585a375a371a353a25362a13285a265a2a162 box5148_8_gram44_run0_eq (run_from_eq row5148Orientation.signs 8 1 0x713272a532a572a37583723153a772a585a3 box5148_8_gram44_run8_eq (box5148_8_gram44_run16_eq))

def box5148_8_gram44 : Tree 12 := .close 17 0x713272a532a572a37583723153a772a585a375a371a353a25362a13285a265a2a162
private theorem box5148_8_gram44_checked : box5148_8_gram44.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram44_run (by decide +kernel)

private def box5148_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram43_right.bind (run row5148Orientation.signs 8 0x218482a3a24381438162a342a43232414321423042a3a48342838243a43240314321423042a8a48340314321423042a8a4834031432142a8a431a132a162a652))).map Grid.toRows)
private def box5148_8_gram45_run0 : Option (Grid 12) := box5148_8_gram45_run0Rows.map Grid.ofRows
private theorem box5148_8_gram45_run0_eq : (box5148_8_gram43_right.bind (run row5148Orientation.signs 8 0x218482a3a24381438162a342a43232414321423042a3a48342838243a43240314321423042a8a48340314321423042a8a4834031432142a8a431a132a162a652)) = box5148_8_gram45_run0 := by decide +kernel

private def box5148_8_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram45_run0.bind (run row5148Orientation.signs 8 0x218482a3a24381438162a342a43232414321423042a3a48342838243a43240314321423042a8a48340314321423042a8))).map Grid.toRows)
private def box5148_8_gram45_run8 : Option (Grid 12) := box5148_8_gram45_run8Rows.map Grid.ofRows
private theorem box5148_8_gram45_run8_eq : (box5148_8_gram45_run0.bind (run row5148Orientation.signs 8 0x218482a3a24381438162a342a43232414321423042a3a48342838243a43240314321423042a8a48340314321423042a8)) = box5148_8_gram45_run8 := by decide +kernel

private def box5148_8_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram45_run8.bind (run row5148Orientation.signs 8 0x218482a3a24381438162a342a43232414321423042a3a48342838243a4324031))).map Grid.toRows)
private def box5148_8_gram45_run16 : Option (Grid 12) := box5148_8_gram45_run16Rows.map Grid.ofRows
private theorem box5148_8_gram45_run16_eq : (box5148_8_gram45_run8.bind (run row5148Orientation.signs 8 0x218482a3a24381438162a342a43232414321423042a3a48342838243a4324031)) = box5148_8_gram45_run16 := by decide +kernel

private def box5148_8_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram45_run16.bind (run row5148Orientation.signs 8 0x218482a3a24381438162a342a4323241))).map Grid.toRows)
private def box5148_8_gram45_run24 : Option (Grid 12) := box5148_8_gram45_run24Rows.map Grid.ofRows
private theorem box5148_8_gram45_run24_eq : (box5148_8_gram45_run16.bind (run row5148Orientation.signs 8 0x218482a3a24381438162a342a4323241)) = box5148_8_gram45_run24 := by decide +kernel

private theorem box5148_8_gram45_run : box5148_8_gram43_right.bind (run row5148Orientation.signs 32 0x218482a3a24381438162a342a43232414321423042a3a48342838243a43240314321423042a8a48340314321423042a8a4834031432142a8a431a132a162a652) = box5148_8_gram45_run24 :=
  run_from_eq row5148Orientation.signs 8 24 0x218482a3a24381438162a342a43232414321423042a3a48342838243a43240314321423042a8a48340314321423042a8a4834031432142a8a431a132a162a652 box5148_8_gram45_run0_eq (run_from_eq row5148Orientation.signs 8 16 0x218482a3a24381438162a342a43232414321423042a3a48342838243a43240314321423042a8a48340314321423042a8 box5148_8_gram45_run8_eq (run_from_eq row5148Orientation.signs 8 8 0x218482a3a24381438162a342a43232414321423042a3a48342838243a4324031 box5148_8_gram45_run16_eq (box5148_8_gram45_run24_eq)))

def box5148_8_gram45 : Tree 12 := .close 32 0x218482a3a24381438162a342a43232414321423042a3a48342838243a43240314321423042a8a48340314321423042a8a4834031432142a8a431a132a162a652
private theorem box5148_8_gram45_checked : box5148_8_gram45.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram45_run (by decide +kernel)

def box5148_8_gram43 : Tree 12 := .split 3 0x421087a34031 2 10 (184002584813056) box5148_8_gram44 box5148_8_gram45
private theorem box5148_8_gram43_checked : box5148_8_gram43.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box5148_8_gram43_run box5148_8_gram43_left_eq box5148_8_gram43_right_eq box5148_8_gram44_checked box5148_8_gram45_checked

private def box5148_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram42_right.bind (run row5148Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box5148_8_gram46_run0 : Option (Grid 12) := box5148_8_gram46_run0Rows.map Grid.ofRows
private theorem box5148_8_gram46_run0_eq : (box5148_8_gram42_right.bind (run row5148Orientation.signs 2 0x42104031)) = box5148_8_gram46_run0 := by decide +kernel

private theorem box5148_8_gram46_run : box5148_8_gram42_right.bind (run row5148Orientation.signs 2 0x42104031) = box5148_8_gram46_run0 :=
  box5148_8_gram46_run0_eq

private def box5148_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram46_run0 0 0 2 10 (184002584813056) false).map Grid.toRows)
private def box5148_8_gram46_left : Option (Grid 12) := box5148_8_gram46_leftRows.map Grid.ofRows
private theorem box5148_8_gram46_left_eq : splitChild? row5148Orientation.signs box5148_8_gram46_run0 0 0 2 10 (184002584813056) false = box5148_8_gram46_left := by decide +kernel

private def box5148_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_8_gram46_run0 0 0 2 10 (184002584813056) true).map Grid.toRows)
private def box5148_8_gram46_right : Option (Grid 12) := box5148_8_gram46_rightRows.map Grid.ofRows
private theorem box5148_8_gram46_right_eq : splitChild? row5148Orientation.signs box5148_8_gram46_run0 0 0 2 10 (184002584813056) true = box5148_8_gram46_right := by decide +kernel

private def box5148_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram46_left.bind (run row5148Orientation.signs 8 0x81728762816287327132613272317621328672a575a382a371a353a2a162))).map Grid.toRows)
private def box5148_8_gram47_run0 : Option (Grid 12) := box5148_8_gram47_run0Rows.map Grid.ofRows
private theorem box5148_8_gram47_run0_eq : (box5148_8_gram46_left.bind (run row5148Orientation.signs 8 0x81728762816287327132613272317621328672a575a382a371a353a2a162)) = box5148_8_gram47_run0 := by decide +kernel

private def box5148_8_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram47_run0.bind (run row5148Orientation.signs 7 0x8172876281628732713261327231))).map Grid.toRows)
private def box5148_8_gram47_run8 : Option (Grid 12) := box5148_8_gram47_run8Rows.map Grid.ofRows
private theorem box5148_8_gram47_run8_eq : (box5148_8_gram47_run0.bind (run row5148Orientation.signs 7 0x8172876281628732713261327231)) = box5148_8_gram47_run8 := by decide +kernel

private theorem box5148_8_gram47_run : box5148_8_gram46_left.bind (run row5148Orientation.signs 15 0x81728762816287327132613272317621328672a575a382a371a353a2a162) = box5148_8_gram47_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x81728762816287327132613272317621328672a575a382a371a353a2a162 box5148_8_gram47_run0_eq (box5148_8_gram47_run8_eq)

def box5148_8_gram47 : Tree 12 := .close 15 0x81728762816287327132613272317621328672a575a382a371a353a2a162
private theorem box5148_8_gram47_checked : box5148_8_gram47.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box5148_8_gram47_run (by decide +kernel)

private def box5148_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram46_right.bind (run row5148Orientation.signs 8 0x8432824132414321423042a840a3a4838132a4314031432142a882a3a162a062a652))).map Grid.toRows)
private def box5148_8_gram48_run0 : Option (Grid 12) := box5148_8_gram48_run0Rows.map Grid.ofRows
private theorem box5148_8_gram48_run0_eq : (box5148_8_gram46_right.bind (run row5148Orientation.signs 8 0x8432824132414321423042a840a3a4838132a4314031432142a882a3a162a062a652)) = box5148_8_gram48_run0 := by decide +kernel

private def box5148_8_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram48_run0.bind (run row5148Orientation.signs 8 0x8432824132414321423042a840a3a4838132))).map Grid.toRows)
private def box5148_8_gram48_run8 : Option (Grid 12) := box5148_8_gram48_run8Rows.map Grid.ofRows
private theorem box5148_8_gram48_run8_eq : (box5148_8_gram48_run0.bind (run row5148Orientation.signs 8 0x8432824132414321423042a840a3a4838132)) = box5148_8_gram48_run8 := by decide +kernel

private def box5148_8_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_8_gram48_run8.bind (run row5148Orientation.signs 1 0x8432))).map Grid.toRows)
private def box5148_8_gram48_run16 : Option (Grid 12) := box5148_8_gram48_run16Rows.map Grid.ofRows
private theorem box5148_8_gram48_run16_eq : (box5148_8_gram48_run8.bind (run row5148Orientation.signs 1 0x8432)) = box5148_8_gram48_run16 := by decide +kernel

private theorem box5148_8_gram48_run : box5148_8_gram46_right.bind (run row5148Orientation.signs 17 0x8432824132414321423042a840a3a4838132a4314031432142a882a3a162a062a652) = box5148_8_gram48_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0x8432824132414321423042a840a3a4838132a4314031432142a882a3a162a062a652 box5148_8_gram48_run0_eq (run_from_eq row5148Orientation.signs 8 1 0x8432824132414321423042a840a3a4838132 box5148_8_gram48_run8_eq (box5148_8_gram48_run16_eq))

def box5148_8_gram48 : Tree 12 := .close 17 0x8432824132414321423042a840a3a4838132a4314031432142a882a3a162a062a652
private theorem box5148_8_gram48_checked : box5148_8_gram48.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box5148_8_gram48_run (by decide +kernel)

def box5148_8_gram46 : Tree 12 := .split 2 0x42104031 2 10 (184002584813056) box5148_8_gram47 box5148_8_gram48
private theorem box5148_8_gram46_checked : box5148_8_gram46.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram46_run box5148_8_gram46_left_eq box5148_8_gram46_right_eq box5148_8_gram47_checked box5148_8_gram48_checked

def box5148_8_gram42 : Tree 12 := .split 20 0x43813210826381622130532032102130321082635062613260322130321021303210213032102130 3 10 (-52899362576551) box5148_8_gram43 box5148_8_gram46
private theorem box5148_8_gram42_checked : box5148_8_gram42.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram42_run box5148_8_gram42_left_eq box5148_8_gram42_right_eq box5148_8_gram43_checked box5148_8_gram46_checked

def box5148_8_gram34 : Tree 12 := .split 1 0xa652 2 3 (82735117221331) box5148_8_gram35 box5148_8_gram42
private theorem box5148_8_gram34_checked : box5148_8_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram34_run box5148_8_gram34_left_eq box5148_8_gram34_right_eq box5148_8_gram35_checked box5148_8_gram42_checked

def box5148_8_gram30 : Tree 12 := .split 2 0x53a7a073 2 10 (160892363325204) box5148_8_gram31 box5148_8_gram34
private theorem box5148_8_gram30_checked : box5148_8_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram30_run box5148_8_gram30_left_eq box5148_8_gram30_right_eq box5148_8_gram31_checked box5148_8_gram34_checked

def box5148_8_gram8 : Tree 12 := .split 8 0x32102130321032612130321032612130 3 10 (-83567690755010) box5148_8_gram9 box5148_8_gram30
private theorem box5148_8_gram8_checked : box5148_8_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_8_gram8_run box5148_8_gram8_left_eq box5148_8_gram8_right_eq box5148_8_gram9_checked box5148_8_gram30_checked

def box5148_8_gram0 : Tree 12 := .split 4 0x4031a483a1834381 2 10 (114671920349500) box5148_8_gram1 box5148_8_gram8
private theorem box5148_8_gram0_checked : box5148_8_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_8_start = true :=
  Tree.checkToFrom_split_eq box5148_8_gram0_run box5148_8_gram0_left_eq box5148_8_gram0_right_eq box5148_8_gram1_checked box5148_8_gram8_checked

def box5148_8 : CoherenceTree 12 := .box box5148_8_gram0

theorem box5148_8_checked : box5148_8.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5148_8_gram0)
    box5148_8_start_eq box5148_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
