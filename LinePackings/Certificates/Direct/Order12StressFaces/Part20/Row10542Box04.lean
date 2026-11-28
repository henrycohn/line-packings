module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10542_4_start : Option (Grid 12) := box10542_4_startRows.map Grid.ofRows
private theorem box10542_4_start_eq : (some (angleStart row10542Pattern row10542Cuts (205265626766245, 205635062673177))) = box10542_4_start := by decide +kernel

private def box10542_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_start.bind (run row10542Orientation.signs 20 0x40312130431032104031213043103210b0919031403121303210a9b4b194a0839083439121303210))).map Grid.toRows)
private def box10542_4_gram0_run0 : Option (Grid 12) := box10542_4_gram0_run0Rows.map Grid.ofRows
private theorem box10542_4_gram0_run0_eq : (box10542_4_start.bind (run row10542Orientation.signs 20 0x40312130431032104031213043103210b0919031403121303210a9b4b194a0839083439121303210)) = box10542_4_gram0_run0 := by decide +kernel

private theorem box10542_4_gram0_run : box10542_4_start.bind (run row10542Orientation.signs 20 0x40312130431032104031213043103210b0919031403121303210a9b4b194a0839083439121303210) = box10542_4_gram0_run0 :=
  box10542_4_gram0_run0_eq

private def box10542_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram0_run0 0 0 1 10 (118765772229291) false).map Grid.toRows)
private def box10542_4_gram0_left : Option (Grid 12) := box10542_4_gram0_leftRows.map Grid.ofRows
private theorem box10542_4_gram0_left_eq : splitChild? row10542Orientation.signs box10542_4_gram0_run0 0 0 1 10 (118765772229291) false = box10542_4_gram0_left := by decide +kernel

private def box10542_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram0_run0 0 0 1 10 (118765772229291) true).map Grid.toRows)
private def box10542_4_gram0_right : Option (Grid 12) := box10542_4_gram0_rightRows.map Grid.ofRows
private theorem box10542_4_gram0_right_eq : splitChild? row10542Orientation.signs box10542_4_gram0_run0 0 0 1 10 (118765772229291) true = box10542_4_gram0_right := by decide +kernel

private def box10542_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram0_left.bind (run row10542Orientation.signs 11 0x8143431040314310a1b4403143104031431040314310))).map Grid.toRows)
private def box10542_4_gram1_run0 : Option (Grid 12) := box10542_4_gram1_run0Rows.map Grid.ofRows
private theorem box10542_4_gram1_run0_eq : (box10542_4_gram0_left.bind (run row10542Orientation.signs 11 0x8143431040314310a1b4403143104031431040314310)) = box10542_4_gram1_run0 := by decide +kernel

private theorem box10542_4_gram1_run : box10542_4_gram0_left.bind (run row10542Orientation.signs 11 0x8143431040314310a1b4403143104031431040314310) = box10542_4_gram1_run0 :=
  box10542_4_gram1_run0_eq

private def box10542_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram1_run0 0 0 1 8 (149280413499074) false).map Grid.toRows)
private def box10542_4_gram1_left : Option (Grid 12) := box10542_4_gram1_leftRows.map Grid.ofRows
private theorem box10542_4_gram1_left_eq : splitChild? row10542Orientation.signs box10542_4_gram1_run0 0 0 1 8 (149280413499074) false = box10542_4_gram1_left := by decide +kernel

private def box10542_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram1_run0 0 0 1 8 (149280413499074) true).map Grid.toRows)
private def box10542_4_gram1_right : Option (Grid 12) := box10542_4_gram1_rightRows.map Grid.ofRows
private theorem box10542_4_gram1_right_eq : splitChild? row10542Orientation.signs box10542_4_gram1_run0 0 0 1 8 (149280413499074) true = box10542_4_gram1_right := by decide +kernel

private def box10542_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram1_left.bind (run row10542Orientation.signs 17 0x43104098906243919271804197319231403160a8a0b493849184b08481434381a081))).map Grid.toRows)
private def box10542_4_gram2_run0 : Option (Grid 12) := box10542_4_gram2_run0Rows.map Grid.ofRows
private theorem box10542_4_gram2_run0_eq : (box10542_4_gram1_left.bind (run row10542Orientation.signs 17 0x43104098906243919271804197319231403160a8a0b493849184b08481434381a081)) = box10542_4_gram2_run0 := by decide +kernel

private theorem box10542_4_gram2_run : box10542_4_gram1_left.bind (run row10542Orientation.signs 17 0x43104098906243919271804197319231403160a8a0b493849184b08481434381a081) = box10542_4_gram2_run0 :=
  box10542_4_gram2_run0_eq

def box10542_4_gram2 : Tree 12 := .close 17 0x43104098906243919271804197319231403160a8a0b493849184b08481434381a081
private theorem box10542_4_gram2_checked : box10542_4_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram2_run (by decide +kernel)

private def box10542_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram1_right.bind (run row10542Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10542_4_gram3_run0 : Option (Grid 12) := box10542_4_gram3_run0Rows.map Grid.ofRows
private theorem box10542_4_gram3_run0_eq : (box10542_4_gram1_right.bind (run row10542Orientation.signs 2 0x43919184)) = box10542_4_gram3_run0 := by decide +kernel

private theorem box10542_4_gram3_run : box10542_4_gram1_right.bind (run row10542Orientation.signs 2 0x43919184) = box10542_4_gram3_run0 :=
  box10542_4_gram3_run0_eq

private def box10542_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram3_run0 0 0 1 10 (75409955495286) false).map Grid.toRows)
private def box10542_4_gram3_left : Option (Grid 12) := box10542_4_gram3_leftRows.map Grid.ofRows
private theorem box10542_4_gram3_left_eq : splitChild? row10542Orientation.signs box10542_4_gram3_run0 0 0 1 10 (75409955495286) false = box10542_4_gram3_left := by decide +kernel

private def box10542_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram3_run0 0 0 1 10 (75409955495286) true).map Grid.toRows)
private def box10542_4_gram3_right : Option (Grid 12) := box10542_4_gram3_rightRows.map Grid.ofRows
private theorem box10542_4_gram3_right_eq : splitChild? row10542Orientation.signs box10542_4_gram3_run0 0 0 1 10 (75409955495286) true = box10542_4_gram3_right := by decide +kernel

private def box10542_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram3_left.bind (run row10542Orientation.signs 7 0x91a79786a984a87387a1a391a941))).map Grid.toRows)
private def box10542_4_gram4_run0 : Option (Grid 12) := box10542_4_gram4_run0Rows.map Grid.ofRows
private theorem box10542_4_gram4_run0_eq : (box10542_4_gram3_left.bind (run row10542Orientation.signs 7 0x91a79786a984a87387a1a391a941)) = box10542_4_gram4_run0 := by decide +kernel

private theorem box10542_4_gram4_run : box10542_4_gram3_left.bind (run row10542Orientation.signs 7 0x91a79786a984a87387a1a391a941) = box10542_4_gram4_run0 :=
  box10542_4_gram4_run0_eq

def box10542_4_gram4 : Tree 12 := .close 7 0x91a79786a984a87387a1a391a941
private theorem box10542_4_gram4_checked : box10542_4_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram4_run (by decide +kernel)

private def box10542_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_4_gram5_run0 : Option (Grid 12) := box10542_4_gram5_run0Rows.map Grid.ofRows
private theorem box10542_4_gram5_run0_eq : (box10542_4_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_4_gram5_run0 := by decide +kernel

private theorem box10542_4_gram5_run : box10542_4_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_4_gram5_run0 :=
  box10542_4_gram5_run0_eq

private def box10542_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram5_run0 0 0 1 8 (177457738086125) false).map Grid.toRows)
private def box10542_4_gram5_left : Option (Grid 12) := box10542_4_gram5_leftRows.map Grid.ofRows
private theorem box10542_4_gram5_left_eq : splitChild? row10542Orientation.signs box10542_4_gram5_run0 0 0 1 8 (177457738086125) false = box10542_4_gram5_left := by decide +kernel

private def box10542_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram5_run0 0 0 1 8 (177457738086125) true).map Grid.toRows)
private def box10542_4_gram5_right : Option (Grid 12) := box10542_4_gram5_rightRows.map Grid.ofRows
private theorem box10542_4_gram5_right_eq : splitChild? row10542Orientation.signs box10542_4_gram5_run0 0 0 1 8 (177457738086125) true = box10542_4_gram5_right := by decide +kernel

private def box10542_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram5_left.bind (run row10542Orientation.signs 12 0x93212130321021baa286ba41a6808230b1849184a0818031))).map Grid.toRows)
private def box10542_4_gram6_run0 : Option (Grid 12) := box10542_4_gram6_run0Rows.map Grid.ofRows
private theorem box10542_4_gram6_run0_eq : (box10542_4_gram5_left.bind (run row10542Orientation.signs 12 0x93212130321021baa286ba41a6808230b1849184a0818031)) = box10542_4_gram6_run0 := by decide +kernel

private theorem box10542_4_gram6_run : box10542_4_gram5_left.bind (run row10542Orientation.signs 12 0x93212130321021baa286ba41a6808230b1849184a0818031) = box10542_4_gram6_run0 :=
  box10542_4_gram6_run0_eq

def box10542_4_gram6 : Tree 12 := .close 12 0x93212130321021baa286ba41a6808230b1849184a0818031
private theorem box10542_4_gram6_checked : box10542_4_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram6_run (by decide +kernel)

private def box10542_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram5_right.bind (run row10542Orientation.signs 9 0xa680a081a04140318230b184918443818031))).map Grid.toRows)
private def box10542_4_gram7_run0 : Option (Grid 12) := box10542_4_gram7_run0Rows.map Grid.ofRows
private theorem box10542_4_gram7_run0_eq : (box10542_4_gram5_right.bind (run row10542Orientation.signs 9 0xa680a081a04140318230b184918443818031)) = box10542_4_gram7_run0 := by decide +kernel

private theorem box10542_4_gram7_run : box10542_4_gram5_right.bind (run row10542Orientation.signs 9 0xa680a081a04140318230b184918443818031) = box10542_4_gram7_run0 :=
  box10542_4_gram7_run0_eq

private def box10542_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram7_run0 0 0 1 10 (97087863862288) false).map Grid.toRows)
private def box10542_4_gram7_left : Option (Grid 12) := box10542_4_gram7_leftRows.map Grid.ofRows
private theorem box10542_4_gram7_left_eq : splitChild? row10542Orientation.signs box10542_4_gram7_run0 0 0 1 10 (97087863862288) false = box10542_4_gram7_left := by decide +kernel

private def box10542_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram7_run0 0 0 1 10 (97087863862288) true).map Grid.toRows)
private def box10542_4_gram7_right : Option (Grid 12) := box10542_4_gram7_rightRows.map Grid.ofRows
private theorem box10542_4_gram7_right_eq : splitChild? row10542Orientation.signs box10542_4_gram7_run0 0 0 1 10 (97087863862288) true = box10542_4_gram7_right := by decide +kernel

private def box10542_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram7_left.bind (run row10542Orientation.signs 4 0xa87387a1a391a941))).map Grid.toRows)
private def box10542_4_gram8_run0 : Option (Grid 12) := box10542_4_gram8_run0Rows.map Grid.ofRows
private theorem box10542_4_gram8_run0_eq : (box10542_4_gram7_left.bind (run row10542Orientation.signs 4 0xa87387a1a391a941)) = box10542_4_gram8_run0 := by decide +kernel

private theorem box10542_4_gram8_run : box10542_4_gram7_left.bind (run row10542Orientation.signs 4 0xa87387a1a391a941) = box10542_4_gram8_run0 :=
  box10542_4_gram8_run0_eq

def box10542_4_gram8 : Tree 12 := .close 4 0xa87387a1a391a941
private theorem box10542_4_gram8_checked : box10542_4_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram8_run (by decide +kernel)

private def box10542_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram7_right.bind (run row10542Orientation.signs 12 0x906292312130321021ba60a8a2b5ba85b2a1a286ba41a841))).map Grid.toRows)
private def box10542_4_gram9_run0 : Option (Grid 12) := box10542_4_gram9_run0Rows.map Grid.ofRows
private theorem box10542_4_gram9_run0_eq : (box10542_4_gram7_right.bind (run row10542Orientation.signs 12 0x906292312130321021ba60a8a2b5ba85b2a1a286ba41a841)) = box10542_4_gram9_run0 := by decide +kernel

private theorem box10542_4_gram9_run : box10542_4_gram7_right.bind (run row10542Orientation.signs 12 0x906292312130321021ba60a8a2b5ba85b2a1a286ba41a841) = box10542_4_gram9_run0 :=
  box10542_4_gram9_run0_eq

def box10542_4_gram9 : Tree 12 := .close 12 0x906292312130321021ba60a8a2b5ba85b2a1a286ba41a841
private theorem box10542_4_gram9_checked : box10542_4_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box10542_4_gram9_run (by decide +kernel)

def box10542_4_gram7 : Tree 12 := .split 9 0xa680a081a04140318230b184918443818031 1 10 (97087863862288) box10542_4_gram8 box10542_4_gram9
private theorem box10542_4_gram7_checked : box10542_4_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box10542_4_gram7_run box10542_4_gram7_left_eq box10542_4_gram7_right_eq box10542_4_gram8_checked box10542_4_gram9_checked

def box10542_4_gram5 : Tree 12 := .split 1 0xa041 1 8 (177457738086125) box10542_4_gram6 box10542_4_gram7
private theorem box10542_4_gram5_checked : box10542_4_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_4_gram5_run box10542_4_gram5_left_eq box10542_4_gram5_right_eq box10542_4_gram6_checked box10542_4_gram7_checked

def box10542_4_gram3 : Tree 12 := .split 2 0x43919184 1 10 (75409955495286) box10542_4_gram4 box10542_4_gram5
private theorem box10542_4_gram3_checked : box10542_4_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_4_gram3_run box10542_4_gram3_left_eq box10542_4_gram3_right_eq box10542_4_gram4_checked box10542_4_gram5_checked

def box10542_4_gram1 : Tree 12 := .split 11 0x8143431040314310a1b4403143104031431040314310 1 8 (149280413499074) box10542_4_gram2 box10542_4_gram3
private theorem box10542_4_gram1_checked : box10542_4_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_4_gram1_run box10542_4_gram1_left_eq box10542_4_gram1_right_eq box10542_4_gram2_checked box10542_4_gram3_checked

private def box10542_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram0_right.bind (run row10542Orientation.signs 3 0x8143a0414310))).map Grid.toRows)
private def box10542_4_gram10_run0 : Option (Grid 12) := box10542_4_gram10_run0Rows.map Grid.ofRows
private theorem box10542_4_gram10_run0_eq : (box10542_4_gram0_right.bind (run row10542Orientation.signs 3 0x8143a0414310)) = box10542_4_gram10_run0 := by decide +kernel

private theorem box10542_4_gram10_run : box10542_4_gram0_right.bind (run row10542Orientation.signs 3 0x8143a0414310) = box10542_4_gram10_run0 :=
  box10542_4_gram10_run0_eq

private def box10542_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram10_run0 0 0 1 8 (149280413499074) false).map Grid.toRows)
private def box10542_4_gram10_left : Option (Grid 12) := box10542_4_gram10_leftRows.map Grid.ofRows
private theorem box10542_4_gram10_left_eq : splitChild? row10542Orientation.signs box10542_4_gram10_run0 0 0 1 8 (149280413499074) false = box10542_4_gram10_left := by decide +kernel

private def box10542_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram10_run0 0 0 1 8 (149280413499074) true).map Grid.toRows)
private def box10542_4_gram10_right : Option (Grid 12) := box10542_4_gram10_rightRows.map Grid.ofRows
private theorem box10542_4_gram10_right_eq : splitChild? row10542Orientation.signs box10542_4_gram10_run0 0 0 1 8 (149280413499074) true = box10542_4_gram10_right := by decide +kernel

private def box10542_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10542_4_gram11_run0 : Option (Grid 12) := box10542_4_gram11_run0Rows.map Grid.ofRows
private theorem box10542_4_gram11_run0_eq : (box10542_4_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381)) = box10542_4_gram11_run0 := by decide +kernel

private theorem box10542_4_gram11_run : box10542_4_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381) = box10542_4_gram11_run0 :=
  box10542_4_gram11_run0_eq

def box10542_4_gram11 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10542_4_gram11_checked : box10542_4_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram11_run (by decide +kernel)

private theorem box10542_4_gram12_run : box10542_4_gram10_right.bind (run row10542Orientation.signs 0 0x0) = box10542_4_gram10_right :=
  run_from_zero row10542Orientation.signs 0 box10542_4_gram10_right

private def box10542_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram10_right 0 0 1 10 (162200417451234) false).map Grid.toRows)
private def box10542_4_gram12_left : Option (Grid 12) := box10542_4_gram12_leftRows.map Grid.ofRows
private theorem box10542_4_gram12_left_eq : splitChild? row10542Orientation.signs box10542_4_gram10_right 0 0 1 10 (162200417451234) false = box10542_4_gram12_left := by decide +kernel

private def box10542_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram10_right 0 0 1 10 (162200417451234) true).map Grid.toRows)
private def box10542_4_gram12_right : Option (Grid 12) := box10542_4_gram12_rightRows.map Grid.ofRows
private theorem box10542_4_gram12_right_eq : splitChild? row10542Orientation.signs box10542_4_gram10_right 0 0 1 10 (162200417451234) true = box10542_4_gram12_right := by decide +kernel

private theorem box10542_4_gram13_run : box10542_4_gram12_left.bind (run row10542Orientation.signs 0 0x0) = box10542_4_gram12_left :=
  run_from_zero row10542Orientation.signs 0 box10542_4_gram12_left

private def box10542_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram12_left 0 0 1 8 (177457738086125) false).map Grid.toRows)
private def box10542_4_gram13_left : Option (Grid 12) := box10542_4_gram13_leftRows.map Grid.ofRows
private theorem box10542_4_gram13_left_eq : splitChild? row10542Orientation.signs box10542_4_gram12_left 0 0 1 8 (177457738086125) false = box10542_4_gram13_left := by decide +kernel

private def box10542_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram12_left 0 0 1 8 (177457738086125) true).map Grid.toRows)
private def box10542_4_gram13_right : Option (Grid 12) := box10542_4_gram13_rightRows.map Grid.ofRows
private theorem box10542_4_gram13_right_eq : splitChild? row10542Orientation.signs box10542_4_gram12_left 0 0 1 8 (177457738086125) true = box10542_4_gram13_right := by decide +kernel

private def box10542_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram13_left.bind (run row10542Orientation.signs 21 0x9062923121b0b094b0849084906292314031431093b860a8b384b39143914031b18491844381a0818031))).map Grid.toRows)
private def box10542_4_gram14_run0 : Option (Grid 12) := box10542_4_gram14_run0Rows.map Grid.ofRows
private theorem box10542_4_gram14_run0_eq : (box10542_4_gram13_left.bind (run row10542Orientation.signs 21 0x9062923121b0b094b0849084906292314031431093b860a8b384b39143914031b18491844381a0818031)) = box10542_4_gram14_run0 := by decide +kernel

private theorem box10542_4_gram14_run : box10542_4_gram13_left.bind (run row10542Orientation.signs 21 0x9062923121b0b094b0849084906292314031431093b860a8b384b39143914031b18491844381a0818031) = box10542_4_gram14_run0 :=
  box10542_4_gram14_run0_eq

def box10542_4_gram14 : Tree 12 := .close 21 0x9062923121b0b094b0849084906292314031431093b860a8b384b39143914031b18491844381a0818031
private theorem box10542_4_gram14_checked : box10542_4_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram14_run (by decide +kernel)

private def box10542_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram13_right.bind (run row10542Orientation.signs 10 0x93b8b384b391439140318230b184918443818031))).map Grid.toRows)
private def box10542_4_gram15_run0 : Option (Grid 12) := box10542_4_gram15_run0Rows.map Grid.ofRows
private theorem box10542_4_gram15_run0_eq : (box10542_4_gram13_right.bind (run row10542Orientation.signs 10 0x93b8b384b391439140318230b184918443818031)) = box10542_4_gram15_run0 := by decide +kernel

private theorem box10542_4_gram15_run : box10542_4_gram13_right.bind (run row10542Orientation.signs 10 0x93b8b384b391439140318230b184918443818031) = box10542_4_gram15_run0 :=
  box10542_4_gram15_run0_eq

private def box10542_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram15_run0 0 0 1 10 (140483094840262) false).map Grid.toRows)
private def box10542_4_gram15_left : Option (Grid 12) := box10542_4_gram15_leftRows.map Grid.ofRows
private theorem box10542_4_gram15_left_eq : splitChild? row10542Orientation.signs box10542_4_gram15_run0 0 0 1 10 (140483094840262) false = box10542_4_gram15_left := by decide +kernel

private def box10542_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram15_run0 0 0 1 10 (140483094840262) true).map Grid.toRows)
private def box10542_4_gram15_right : Option (Grid 12) := box10542_4_gram15_rightRows.map Grid.ofRows
private theorem box10542_4_gram15_right_eq : splitChild? row10542Orientation.signs box10542_4_gram15_run0 0 0 1 10 (140483094840262) true = box10542_4_gram15_right := by decide +kernel

private def box10542_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram15_left.bind (run row10542Orientation.signs 10 0xba8585baba8585baa680a083a391ba41a941a841))).map Grid.toRows)
private def box10542_4_gram16_run0 : Option (Grid 12) := box10542_4_gram16_run0Rows.map Grid.ofRows
private theorem box10542_4_gram16_run0_eq : (box10542_4_gram15_left.bind (run row10542Orientation.signs 10 0xba8585baba8585baa680a083a391ba41a941a841)) = box10542_4_gram16_run0 := by decide +kernel

private theorem box10542_4_gram16_run : box10542_4_gram15_left.bind (run row10542Orientation.signs 10 0xba8585baba8585baa680a083a391ba41a941a841) = box10542_4_gram16_run0 :=
  box10542_4_gram16_run0_eq

private def box10542_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram16_run0 0 0 1 8 (191546400379651) false).map Grid.toRows)
private def box10542_4_gram16_left : Option (Grid 12) := box10542_4_gram16_leftRows.map Grid.ofRows
private theorem box10542_4_gram16_left_eq : splitChild? row10542Orientation.signs box10542_4_gram16_run0 0 0 1 8 (191546400379651) false = box10542_4_gram16_left := by decide +kernel

private def box10542_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram16_run0 0 0 1 8 (191546400379651) true).map Grid.toRows)
private def box10542_4_gram16_right : Option (Grid 12) := box10542_4_gram16_rightRows.map Grid.ofRows
private theorem box10542_4_gram16_right_eq : splitChild? row10542Orientation.signs box10542_4_gram16_run0 0 0 1 8 (191546400379651) true = box10542_4_gram16_right := by decide +kernel

private def box10542_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram16_left.bind (run row10542Orientation.signs 12 0x4098809490629231403193b860a8b38491844381a0818031))).map Grid.toRows)
private def box10542_4_gram17_run0 : Option (Grid 12) := box10542_4_gram17_run0Rows.map Grid.ofRows
private theorem box10542_4_gram17_run0_eq : (box10542_4_gram16_left.bind (run row10542Orientation.signs 12 0x4098809490629231403193b860a8b38491844381a0818031)) = box10542_4_gram17_run0 := by decide +kernel

private theorem box10542_4_gram17_run : box10542_4_gram16_left.bind (run row10542Orientation.signs 12 0x4098809490629231403193b860a8b38491844381a0818031) = box10542_4_gram17_run0 :=
  box10542_4_gram17_run0_eq

def box10542_4_gram17 : Tree 12 := .close 12 0x4098809490629231403193b860a8b38491844381a0818031
private theorem box10542_4_gram17_checked : box10542_4_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram17_run (by decide +kernel)

private def box10542_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram16_right.bind (run row10542Orientation.signs 11 0x906292319031321021baa2b5b2a160a8a286b184a841))).map Grid.toRows)
private def box10542_4_gram18_run0 : Option (Grid 12) := box10542_4_gram18_run0Rows.map Grid.ofRows
private theorem box10542_4_gram18_run0_eq : (box10542_4_gram16_right.bind (run row10542Orientation.signs 11 0x906292319031321021baa2b5b2a160a8a286b184a841)) = box10542_4_gram18_run0 := by decide +kernel

private theorem box10542_4_gram18_run : box10542_4_gram16_right.bind (run row10542Orientation.signs 11 0x906292319031321021baa2b5b2a160a8a286b184a841) = box10542_4_gram18_run0 :=
  box10542_4_gram18_run0_eq

def box10542_4_gram18 : Tree 12 := .close 11 0x906292319031321021baa2b5b2a160a8a286b184a841
private theorem box10542_4_gram18_checked : box10542_4_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box10542_4_gram18_run (by decide +kernel)

def box10542_4_gram16 : Tree 12 := .split 10 0xba8585baba8585baa680a083a391ba41a941a841 1 8 (191546400379651) box10542_4_gram17 box10542_4_gram18
private theorem box10542_4_gram16_checked : box10542_4_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box10542_4_gram16_run box10542_4_gram16_left_eq box10542_4_gram16_right_eq box10542_4_gram17_checked box10542_4_gram18_checked

private def box10542_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram15_right.bind (run row10542Orientation.signs 8 0xba8585baba8585ba60a8ba41a841a041))).map Grid.toRows)
private def box10542_4_gram19_run0 : Option (Grid 12) := box10542_4_gram19_run0Rows.map Grid.ofRows
private theorem box10542_4_gram19_run0_eq : (box10542_4_gram15_right.bind (run row10542Orientation.signs 8 0xba8585baba8585ba60a8ba41a841a041)) = box10542_4_gram19_run0 := by decide +kernel

private theorem box10542_4_gram19_run : box10542_4_gram15_right.bind (run row10542Orientation.signs 8 0xba8585baba8585ba60a8ba41a841a041) = box10542_4_gram19_run0 :=
  box10542_4_gram19_run0_eq

private def box10542_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram19_run0 0 0 1 8 (191546400379651) false).map Grid.toRows)
private def box10542_4_gram19_left : Option (Grid 12) := box10542_4_gram19_leftRows.map Grid.ofRows
private theorem box10542_4_gram19_left_eq : splitChild? row10542Orientation.signs box10542_4_gram19_run0 0 0 1 8 (191546400379651) false = box10542_4_gram19_left := by decide +kernel

private def box10542_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram19_run0 0 0 1 8 (191546400379651) true).map Grid.toRows)
private def box10542_4_gram19_right : Option (Grid 12) := box10542_4_gram19_rightRows.map Grid.ofRows
private theorem box10542_4_gram19_right_eq : splitChild? row10542Orientation.signs box10542_4_gram19_run0 0 0 1 8 (191546400379651) true = box10542_4_gram19_right := by decide +kernel

private def box10542_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram19_left.bind (run row10542Orientation.signs 15 0x10b9b098b094906292319031403193b860a8b38491844381a081a8418031))).map Grid.toRows)
private def box10542_4_gram20_run0 : Option (Grid 12) := box10542_4_gram20_run0Rows.map Grid.ofRows
private theorem box10542_4_gram20_run0_eq : (box10542_4_gram19_left.bind (run row10542Orientation.signs 15 0x10b9b098b094906292319031403193b860a8b38491844381a081a8418031)) = box10542_4_gram20_run0 := by decide +kernel

private theorem box10542_4_gram20_run : box10542_4_gram19_left.bind (run row10542Orientation.signs 15 0x10b9b098b094906292319031403193b860a8b38491844381a081a8418031) = box10542_4_gram20_run0 :=
  box10542_4_gram20_run0_eq

def box10542_4_gram20 : Tree 12 := .close 15 0x10b9b098b094906292319031403193b860a8b38491844381a081a8418031
private theorem box10542_4_gram20_checked : box10542_4_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram20_run (by decide +kernel)

private def box10542_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram19_right.bind (run row10542Orientation.signs 32 0x9052923190313240421050ba95b893b895a850a84296a8b5ba85b384b084a083b391a3914391ba41a94192314031648085ba93b8b384b18491844381a8418031))).map Grid.toRows)
private def box10542_4_gram21_run0 : Option (Grid 12) := box10542_4_gram21_run0Rows.map Grid.ofRows
private theorem box10542_4_gram21_run0_eq : (box10542_4_gram19_right.bind (run row10542Orientation.signs 32 0x9052923190313240421050ba95b893b895a850a84296a8b5ba85b384b084a083b391a3914391ba41a94192314031648085ba93b8b384b18491844381a8418031)) = box10542_4_gram21_run0 := by decide +kernel

private theorem box10542_4_gram21_run : box10542_4_gram19_right.bind (run row10542Orientation.signs 32 0x9052923190313240421050ba95b893b895a850a84296a8b5ba85b384b084a083b391a3914391ba41a94192314031648085ba93b8b384b18491844381a8418031) = box10542_4_gram21_run0 :=
  box10542_4_gram21_run0_eq

def box10542_4_gram21 : Tree 12 := .close 32 0x9052923190313240421050ba95b893b895a850a84296a8b5ba85b384b084a083b391a3914391ba41a94192314031648085ba93b8b384b18491844381a8418031
private theorem box10542_4_gram21_checked : box10542_4_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box10542_4_gram21_run (by decide +kernel)

def box10542_4_gram19 : Tree 12 := .split 8 0xba8585baba8585ba60a8ba41a841a041 1 8 (191546400379651) box10542_4_gram20 box10542_4_gram21
private theorem box10542_4_gram19_checked : box10542_4_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box10542_4_gram19_run box10542_4_gram19_left_eq box10542_4_gram19_right_eq box10542_4_gram20_checked box10542_4_gram21_checked

def box10542_4_gram15 : Tree 12 := .split 10 0x93b8b384b391439140318230b184918443818031 1 10 (140483094840262) box10542_4_gram16 box10542_4_gram19
private theorem box10542_4_gram15_checked : box10542_4_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box10542_4_gram15_run box10542_4_gram15_left_eq box10542_4_gram15_right_eq box10542_4_gram16_checked box10542_4_gram19_checked

def box10542_4_gram13 : Tree 12 := .split 0 0x0 1 8 (177457738086125) box10542_4_gram14 box10542_4_gram15
private theorem box10542_4_gram13_checked : box10542_4_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box10542_4_gram13_run box10542_4_gram13_left_eq box10542_4_gram13_right_eq box10542_4_gram14_checked box10542_4_gram15_checked

private def box10542_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram12_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_4_gram22_run0 : Option (Grid 12) := box10542_4_gram22_run0Rows.map Grid.ofRows
private theorem box10542_4_gram22_run0_eq : (box10542_4_gram12_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_4_gram22_run0 := by decide +kernel

private theorem box10542_4_gram22_run : box10542_4_gram12_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_4_gram22_run0 :=
  box10542_4_gram22_run0_eq

private def box10542_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram22_run0 0 0 1 8 (177457738086125) false).map Grid.toRows)
private def box10542_4_gram22_left : Option (Grid 12) := box10542_4_gram22_leftRows.map Grid.ofRows
private theorem box10542_4_gram22_left_eq : splitChild? row10542Orientation.signs box10542_4_gram22_run0 0 0 1 8 (177457738086125) false = box10542_4_gram22_left := by decide +kernel

private def box10542_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram22_run0 0 0 1 8 (177457738086125) true).map Grid.toRows)
private def box10542_4_gram22_right : Option (Grid 12) := box10542_4_gram22_rightRows.map Grid.ofRows
private theorem box10542_4_gram22_right_eq : splitChild? row10542Orientation.signs box10542_4_gram22_run0 0 0 1 8 (177457738086125) true = box10542_4_gram22_right := by decide +kernel

private def box10542_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram22_left.bind (run row10542Orientation.signs 28 0x431040b9b098b09480949084906292714031431060a897a372a380a3a391a9414031a680a840a9b4a183a3914391ba41b1849184a0838031))).map Grid.toRows)
private def box10542_4_gram23_run0 : Option (Grid 12) := box10542_4_gram23_run0Rows.map Grid.ofRows
private theorem box10542_4_gram23_run0_eq : (box10542_4_gram22_left.bind (run row10542Orientation.signs 28 0x431040b9b098b09480949084906292714031431060a897a372a380a3a391a9414031a680a840a9b4a183a3914391ba41b1849184a0838031)) = box10542_4_gram23_run0 := by decide +kernel

private theorem box10542_4_gram23_run : box10542_4_gram22_left.bind (run row10542Orientation.signs 28 0x431040b9b098b09480949084906292714031431060a897a372a380a3a391a9414031a680a840a9b4a183a3914391ba41b1849184a0838031) = box10542_4_gram23_run0 :=
  box10542_4_gram23_run0_eq

def box10542_4_gram23 : Tree 12 := .close 28 0x431040b9b098b09480949084906292714031431060a897a372a380a3a391a9414031a680a840a9b4a183a3914391ba41b1849184a0838031
private theorem box10542_4_gram23_checked : box10542_4_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram23_run (by decide +kernel)

private def box10542_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram22_right.bind (run row10542Orientation.signs 6 0xb39143914031b18491844381))).map Grid.toRows)
private def box10542_4_gram24_run0 : Option (Grid 12) := box10542_4_gram24_run0Rows.map Grid.ofRows
private theorem box10542_4_gram24_run0_eq : (box10542_4_gram22_right.bind (run row10542Orientation.signs 6 0xb39143914031b18491844381)) = box10542_4_gram24_run0 := by decide +kernel

private theorem box10542_4_gram24_run : box10542_4_gram22_right.bind (run row10542Orientation.signs 6 0xb39143914031b18491844381) = box10542_4_gram24_run0 :=
  box10542_4_gram24_run0_eq

private def box10542_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram24_run0 0 0 1 10 (183917740062205) false).map Grid.toRows)
private def box10542_4_gram24_left : Option (Grid 12) := box10542_4_gram24_leftRows.map Grid.ofRows
private theorem box10542_4_gram24_left_eq : splitChild? row10542Orientation.signs box10542_4_gram24_run0 0 0 1 10 (183917740062205) false = box10542_4_gram24_left := by decide +kernel

private def box10542_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram24_run0 0 0 1 10 (183917740062205) true).map Grid.toRows)
private def box10542_4_gram24_right : Option (Grid 12) := box10542_4_gram24_rightRows.map Grid.ofRows
private theorem box10542_4_gram24_right_eq : splitChild? row10542Orientation.signs box10542_4_gram24_run0 0 0 1 10 (183917740062205) true = box10542_4_gram24_right := by decide +kernel

private def box10542_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram24_left.bind (run row10542Orientation.signs 12 0x85baba8585baba8585baba8585ba60a8ba85a8b5a391ba41))).map Grid.toRows)
private def box10542_4_gram25_run0 : Option (Grid 12) := box10542_4_gram25_run0Rows.map Grid.ofRows
private theorem box10542_4_gram25_run0_eq : (box10542_4_gram24_left.bind (run row10542Orientation.signs 12 0x85baba8585baba8585baba8585ba60a8ba85a8b5a391ba41)) = box10542_4_gram25_run0 := by decide +kernel

private theorem box10542_4_gram25_run : box10542_4_gram24_left.bind (run row10542Orientation.signs 12 0x85baba8585baba8585baba8585ba60a8ba85a8b5a391ba41) = box10542_4_gram25_run0 :=
  box10542_4_gram25_run0_eq

private def box10542_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram25_run0 0 0 1 8 (191546400379651) false).map Grid.toRows)
private def box10542_4_gram25_left : Option (Grid 12) := box10542_4_gram25_leftRows.map Grid.ofRows
private theorem box10542_4_gram25_left_eq : splitChild? row10542Orientation.signs box10542_4_gram25_run0 0 0 1 8 (191546400379651) false = box10542_4_gram25_left := by decide +kernel

private def box10542_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_4_gram25_run0 0 0 1 8 (191546400379651) true).map Grid.toRows)
private def box10542_4_gram25_right : Option (Grid 12) := box10542_4_gram25_rightRows.map Grid.ofRows
private theorem box10542_4_gram25_right_eq : splitChild? row10542Orientation.signs box10542_4_gram25_run0 0 0 1 8 (191546400379651) true = box10542_4_gram25_right := by decide +kernel

private def box10542_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram25_left.bind (run row10542Orientation.signs 16 0x906260529231903150ba93b860a850a8b3849184b084a08343814081a8418031))).map Grid.toRows)
private def box10542_4_gram26_run0 : Option (Grid 12) := box10542_4_gram26_run0Rows.map Grid.ofRows
private theorem box10542_4_gram26_run0_eq : (box10542_4_gram25_left.bind (run row10542Orientation.signs 16 0x906260529231903150ba93b860a850a8b3849184b084a08343814081a8418031)) = box10542_4_gram26_run0 := by decide +kernel

private theorem box10542_4_gram26_run : box10542_4_gram25_left.bind (run row10542Orientation.signs 16 0x906260529231903150ba93b860a850a8b3849184b084a08343814081a8418031) = box10542_4_gram26_run0 :=
  box10542_4_gram26_run0_eq

def box10542_4_gram26 : Tree 12 := .close 16 0x906260529231903150ba93b860a850a8b3849184b084a08343814081a8418031
private theorem box10542_4_gram26_checked : box10542_4_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box10542_4_gram26_run (by decide +kernel)

private def box10542_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram25_right.bind (run row10542Orientation.signs 28 0x9052923190313240421050ba95b850a8429695a3b043b391a391ba41a94192314031648085ba93b853b853a8b384b18491844381a8418031))).map Grid.toRows)
private def box10542_4_gram27_run0 : Option (Grid 12) := box10542_4_gram27_run0Rows.map Grid.ofRows
private theorem box10542_4_gram27_run0_eq : (box10542_4_gram25_right.bind (run row10542Orientation.signs 28 0x9052923190313240421050ba95b850a8429695a3b043b391a391ba41a94192314031648085ba93b853b853a8b384b18491844381a8418031)) = box10542_4_gram27_run0 := by decide +kernel

private theorem box10542_4_gram27_run : box10542_4_gram25_right.bind (run row10542Orientation.signs 28 0x9052923190313240421050ba95b850a8429695a3b043b391a391ba41a94192314031648085ba93b853b853a8b384b18491844381a8418031) = box10542_4_gram27_run0 :=
  box10542_4_gram27_run0_eq

def box10542_4_gram27 : Tree 12 := .close 28 0x9052923190313240421050ba95b850a8429695a3b043b391a391ba41a94192314031648085ba93b853b853a8b384b18491844381a8418031
private theorem box10542_4_gram27_checked : box10542_4_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box10542_4_gram27_run (by decide +kernel)

def box10542_4_gram25 : Tree 12 := .split 12 0x85baba8585baba8585baba8585ba60a8ba85a8b5a391ba41 1 8 (191546400379651) box10542_4_gram26 box10542_4_gram27
private theorem box10542_4_gram25_checked : box10542_4_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box10542_4_gram25_run box10542_4_gram25_left_eq box10542_4_gram25_right_eq box10542_4_gram26_checked box10542_4_gram27_checked

private def box10542_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_4_gram24_right.bind (run row10542Orientation.signs 1 0xa031))).map Grid.toRows)
private def box10542_4_gram28_run0 : Option (Grid 12) := box10542_4_gram28_run0Rows.map Grid.ofRows
private theorem box10542_4_gram28_run0_eq : (box10542_4_gram24_right.bind (run row10542Orientation.signs 1 0xa031)) = box10542_4_gram28_run0 := by decide +kernel

private theorem box10542_4_gram28_run : box10542_4_gram24_right.bind (run row10542Orientation.signs 1 0xa031) = box10542_4_gram28_run0 :=
  box10542_4_gram28_run0_eq

def box10542_4_gram28 : Tree 12 := .close 1 0xa031
private theorem box10542_4_gram28_checked : box10542_4_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box10542_4_gram28_run (by decide +kernel)

def box10542_4_gram24 : Tree 12 := .split 6 0xb39143914031b18491844381 1 10 (183917740062205) box10542_4_gram25 box10542_4_gram28
private theorem box10542_4_gram24_checked : box10542_4_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box10542_4_gram24_run box10542_4_gram24_left_eq box10542_4_gram24_right_eq box10542_4_gram25_checked box10542_4_gram28_checked

def box10542_4_gram22 : Tree 12 := .split 1 0xa041 1 8 (177457738086125) box10542_4_gram23 box10542_4_gram24
private theorem box10542_4_gram22_checked : box10542_4_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box10542_4_gram22_run box10542_4_gram22_left_eq box10542_4_gram22_right_eq box10542_4_gram23_checked box10542_4_gram24_checked

def box10542_4_gram12 : Tree 12 := .split 0 0x0 1 10 (162200417451234) box10542_4_gram13 box10542_4_gram22
private theorem box10542_4_gram12_checked : box10542_4_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box10542_4_gram12_run box10542_4_gram12_left_eq box10542_4_gram12_right_eq box10542_4_gram13_checked box10542_4_gram22_checked

def box10542_4_gram10 : Tree 12 := .split 3 0x8143a0414310 1 8 (149280413499074) box10542_4_gram11 box10542_4_gram12
private theorem box10542_4_gram10_checked : box10542_4_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_4_gram10_run box10542_4_gram10_left_eq box10542_4_gram10_right_eq box10542_4_gram11_checked box10542_4_gram12_checked

def box10542_4_gram0 : Tree 12 := .split 20 0x40312130431032104031213043103210b0919031403121303210a9b4b194a0839083439121303210 1 10 (118765772229291) box10542_4_gram1 box10542_4_gram10
private theorem box10542_4_gram0_checked : box10542_4_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_4_start = true :=
  Tree.checkToFrom_split_eq box10542_4_gram0_run box10542_4_gram0_left_eq box10542_4_gram0_right_eq box10542_4_gram1_checked box10542_4_gram10_checked

def box10542_4 : CoherenceTree 12 := .box box10542_4_gram0

theorem box10542_4_checked : box10542_4.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10542_4_gram0)
    box10542_4_start_eq box10542_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
