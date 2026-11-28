module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11302_6_start : Option (Grid 12) := box11302_6_startRows.map Grid.ofRows
private theorem box11302_6_start_eq : (some (angleStart row11302Pattern row11302Cuts (206004498580110, 206373934487043))) = box11302_6_start := by decide +kernel

private def box11302_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_start.bind (run row11302Orientation.signs 4 0x5320321065422140))).map Grid.toRows)
private def box11302_6_gram0_run0 : Option (Grid 12) := box11302_6_gram0_run0Rows.map Grid.ofRows
private theorem box11302_6_gram0_run0_eq : (box11302_6_start.bind (run row11302Orientation.signs 4 0x5320321065422140)) = box11302_6_gram0_run0 := by decide +kernel

private theorem box11302_6_gram0_run : box11302_6_start.bind (run row11302Orientation.signs 4 0x5320321065422140) = box11302_6_gram0_run0 :=
  box11302_6_gram0_run0_eq

private def box11302_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram0_run0 0 0 3 6 (113219021286510) false).map Grid.toRows)
private def box11302_6_gram0_left : Option (Grid 12) := box11302_6_gram0_leftRows.map Grid.ofRows
private theorem box11302_6_gram0_left_eq : splitChild? row11302Orientation.signs box11302_6_gram0_run0 0 0 3 6 (113219021286510) false = box11302_6_gram0_left := by decide +kernel

private def box11302_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram0_run0 0 0 3 6 (113219021286510) true).map Grid.toRows)
private def box11302_6_gram0_right : Option (Grid 12) := box11302_6_gram0_rightRows.map Grid.ofRows
private theorem box11302_6_gram0_right_eq : splitChild? row11302Orientation.signs box11302_6_gram0_run0 0 0 3 6 (113219021286510) true = box11302_6_gram0_right := by decide +kernel

private def box11302_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_6_gram1_run0 : Option (Grid 12) := box11302_6_gram1_run0Rows.map Grid.ofRows
private theorem box11302_6_gram1_run0_eq : (box11302_6_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_6_gram1_run0 := by decide +kernel

private theorem box11302_6_gram1_run : box11302_6_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_6_gram1_run0 :=
  box11302_6_gram1_run0_eq

private def box11302_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram1_run0 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11302_6_gram1_left : Option (Grid 12) := box11302_6_gram1_leftRows.map Grid.ofRows
private theorem box11302_6_gram1_left_eq : splitChild? row11302Orientation.signs box11302_6_gram1_run0 0 0 3 4 (101688156262597) false = box11302_6_gram1_left := by decide +kernel

private def box11302_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram1_run0 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11302_6_gram1_right : Option (Grid 12) := box11302_6_gram1_rightRows.map Grid.ofRows
private theorem box11302_6_gram1_right_eq : splitChild? row11302Orientation.signs box11302_6_gram1_run0 0 0 3 4 (101688156262597) true = box11302_6_gram1_right := by decide +kernel

private def box11302_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram1_left.bind (run row11302Orientation.signs 3 0x854050424031))).map Grid.toRows)
private def box11302_6_gram2_run0 : Option (Grid 12) := box11302_6_gram2_run0Rows.map Grid.ofRows
private theorem box11302_6_gram2_run0_eq : (box11302_6_gram1_left.bind (run row11302Orientation.signs 3 0x854050424031)) = box11302_6_gram2_run0 := by decide +kernel

private theorem box11302_6_gram2_run : box11302_6_gram1_left.bind (run row11302Orientation.signs 3 0x854050424031) = box11302_6_gram2_run0 :=
  box11302_6_gram2_run0_eq

private def box11302_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram2_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box11302_6_gram2_left : Option (Grid 12) := box11302_6_gram2_leftRows.map Grid.ofRows
private theorem box11302_6_gram2_left_eq : splitChild? row11302Orientation.signs box11302_6_gram2_run0 0 0 3 6 (66641564686244) false = box11302_6_gram2_left := by decide +kernel

private def box11302_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram2_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box11302_6_gram2_right : Option (Grid 12) := box11302_6_gram2_rightRows.map Grid.ofRows
private theorem box11302_6_gram2_right_eq : splitChild? row11302Orientation.signs box11302_6_gram2_run0 0 0 3 6 (66641564686244) true = box11302_6_gram2_right := by decide +kernel

private def box11302_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram2_left.bind (run row11302Orientation.signs 2 0x84318163))).map Grid.toRows)
private def box11302_6_gram3_run0 : Option (Grid 12) := box11302_6_gram3_run0Rows.map Grid.ofRows
private theorem box11302_6_gram3_run0_eq : (box11302_6_gram2_left.bind (run row11302Orientation.signs 2 0x84318163)) = box11302_6_gram3_run0 := by decide +kernel

private theorem box11302_6_gram3_run : box11302_6_gram2_left.bind (run row11302Orientation.signs 2 0x84318163) = box11302_6_gram3_run0 :=
  box11302_6_gram3_run0_eq

private def box11302_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram3_run0 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11302_6_gram3_left : Option (Grid 12) := box11302_6_gram3_leftRows.map Grid.ofRows
private theorem box11302_6_gram3_left_eq : splitChild? row11302Orientation.signs box11302_6_gram3_run0 0 0 3 4 (60876132174287) false = box11302_6_gram3_left := by decide +kernel

private def box11302_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram3_run0 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11302_6_gram3_right : Option (Grid 12) := box11302_6_gram3_rightRows.map Grid.ofRows
private theorem box11302_6_gram3_right_eq : splitChild? row11302Orientation.signs box11302_6_gram3_run0 0 0 3 4 (60876132174287) true = box11302_6_gram3_right := by decide +kernel

private def box11302_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram3_left.bind (run row11302Orientation.signs 5 0x80548463504240818431))).map Grid.toRows)
private def box11302_6_gram4_run0 : Option (Grid 12) := box11302_6_gram4_run0Rows.map Grid.ofRows
private theorem box11302_6_gram4_run0_eq : (box11302_6_gram3_left.bind (run row11302Orientation.signs 5 0x80548463504240818431)) = box11302_6_gram4_run0 := by decide +kernel

private theorem box11302_6_gram4_run : box11302_6_gram3_left.bind (run row11302Orientation.signs 5 0x80548463504240818431) = box11302_6_gram4_run0 :=
  box11302_6_gram4_run0_eq

def box11302_6_gram4 : Tree 12 := .close 5 0x80548463504240818431
private theorem box11302_6_gram4_checked : box11302_6_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_6_gram4_run (by decide +kernel)

private def box11302_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram3_right.bind (run row11302Orientation.signs 4 0x4310408550424031))).map Grid.toRows)
private def box11302_6_gram5_run0 : Option (Grid 12) := box11302_6_gram5_run0Rows.map Grid.ofRows
private theorem box11302_6_gram5_run0_eq : (box11302_6_gram3_right.bind (run row11302Orientation.signs 4 0x4310408550424031)) = box11302_6_gram5_run0 := by decide +kernel

private theorem box11302_6_gram5_run : box11302_6_gram3_right.bind (run row11302Orientation.signs 4 0x4310408550424031) = box11302_6_gram5_run0 :=
  box11302_6_gram5_run0_eq

def box11302_6_gram5 : Tree 12 := .close 4 0x4310408550424031
private theorem box11302_6_gram5_checked : box11302_6_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_6_gram5_run (by decide +kernel)

def box11302_6_gram3 : Tree 12 := .split 2 0x84318163 3 4 (60876132174287) box11302_6_gram4 box11302_6_gram5
private theorem box11302_6_gram3_checked : box11302_6_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_6_gram3_run box11302_6_gram3_left_eq box11302_6_gram3_right_eq box11302_6_gram4_checked box11302_6_gram5_checked

private def box11302_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram2_right.bind (run row11302Orientation.signs 2 0x87616031))).map Grid.toRows)
private def box11302_6_gram6_run0 : Option (Grid 12) := box11302_6_gram6_run0Rows.map Grid.ofRows
private theorem box11302_6_gram6_run0_eq : (box11302_6_gram2_right.bind (run row11302Orientation.signs 2 0x87616031)) = box11302_6_gram6_run0 := by decide +kernel

private theorem box11302_6_gram6_run : box11302_6_gram2_right.bind (run row11302Orientation.signs 2 0x87616031) = box11302_6_gram6_run0 :=
  box11302_6_gram6_run0_eq

private def box11302_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram6_run0 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11302_6_gram6_left : Option (Grid 12) := box11302_6_gram6_leftRows.map Grid.ofRows
private theorem box11302_6_gram6_left_eq : splitChild? row11302Orientation.signs box11302_6_gram6_run0 0 0 3 4 (60876132174287) false = box11302_6_gram6_left := by decide +kernel

private def box11302_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram6_run0 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11302_6_gram6_right : Option (Grid 12) := box11302_6_gram6_rightRows.map Grid.ofRows
private theorem box11302_6_gram6_right_eq : splitChild? row11302Orientation.signs box11302_6_gram6_run0 0 0 3 4 (60876132174287) true = box11302_6_gram6_right := by decide +kernel

private def box11302_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram6_left.bind (run row11302Orientation.signs 32 0x86528261652165806130213086206520321051988295819491643254504360828562506260314031432165808450613053988295936432548453504360828542534251425042826140314321213032105398829581628542603282619241823121303210829532548273916253429271726121303210325421305398325485403240539893648143534250424031))).map Grid.toRows)
private def box11302_6_gram7_run0 : Option (Grid 12) := box11302_6_gram7_run0Rows.map Grid.ofRows
private theorem box11302_6_gram7_run0_eq : (box11302_6_gram6_left.bind (run row11302Orientation.signs 32 0x86528261652165806130213086206520321051988295819491643254504360828562506260314031432165808450613053988295936432548453504360828542534251425042826140314321213032105398829581628542603282619241823121303210829532548273916253429271726121303210325421305398325485403240539893648143534250424031)) = box11302_6_gram7_run0 := by decide +kernel

private def box11302_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram7_run0.bind (run row11302Orientation.signs 32 0x865282616521658061302130862065203210519882958194916432545043608285625062603140314321658084506130539882959364325484535043608285425342514250428261403143212130))).map Grid.toRows)
private def box11302_6_gram7_run32 : Option (Grid 12) := box11302_6_gram7_run32Rows.map Grid.ofRows
private theorem box11302_6_gram7_run32_eq : (box11302_6_gram7_run0.bind (run row11302Orientation.signs 32 0x865282616521658061302130862065203210519882958194916432545043608285625062603140314321658084506130539882959364325484535043608285425342514250428261403143212130)) = box11302_6_gram7_run32 := by decide +kernel

private def box11302_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram7_run32.bind (run row11302Orientation.signs 7 0x8652826165216580613021308620))).map Grid.toRows)
private def box11302_6_gram7_run64 : Option (Grid 12) := box11302_6_gram7_run64Rows.map Grid.ofRows
private theorem box11302_6_gram7_run64_eq : (box11302_6_gram7_run32.bind (run row11302Orientation.signs 7 0x8652826165216580613021308620)) = box11302_6_gram7_run64 := by decide +kernel

private theorem box11302_6_gram7_run : box11302_6_gram6_left.bind (run row11302Orientation.signs 71 0x86528261652165806130213086206520321051988295819491643254504360828562506260314031432165808450613053988295936432548453504360828542534251425042826140314321213032105398829581628542603282619241823121303210829532548273916253429271726121303210325421305398325485403240539893648143534250424031) = box11302_6_gram7_run64 :=
  run_from_eq row11302Orientation.signs 32 39 0x86528261652165806130213086206520321051988295819491643254504360828562506260314031432165808450613053988295936432548453504360828542534251425042826140314321213032105398829581628542603282619241823121303210829532548273916253429271726121303210325421305398325485403240539893648143534250424031 box11302_6_gram7_run0_eq (run_from_eq row11302Orientation.signs 32 7 0x865282616521658061302130862065203210519882958194916432545043608285625062603140314321658084506130539882959364325484535043608285425342514250428261403143212130 box11302_6_gram7_run32_eq (box11302_6_gram7_run64_eq))

def box11302_6_gram7 : Tree 12 := .close 71 0x86528261652165806130213086206520321051988295819491643254504360828562506260314031432165808450613053988295936432548453504360828542534251425042826140314321213032105398829581628542603282619241823121303210829532548273916253429271726121303210325421305398325485403240539893648143534250424031
private theorem box11302_6_gram7_checked : box11302_6_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box11302_6_gram7_run (by decide +kernel)

private def box11302_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram6_right.bind (run row11302Orientation.signs 11 0x86208295827372639243603285403240936450424031))).map Grid.toRows)
private def box11302_6_gram8_run0 : Option (Grid 12) := box11302_6_gram8_run0Rows.map Grid.ofRows
private theorem box11302_6_gram8_run0_eq : (box11302_6_gram6_right.bind (run row11302Orientation.signs 11 0x86208295827372639243603285403240936450424031)) = box11302_6_gram8_run0 := by decide +kernel

private theorem box11302_6_gram8_run : box11302_6_gram6_right.bind (run row11302Orientation.signs 11 0x86208295827372639243603285403240936450424031) = box11302_6_gram8_run0 :=
  box11302_6_gram8_run0_eq

def box11302_6_gram8 : Tree 12 := .close 11 0x86208295827372639243603285403240936450424031
private theorem box11302_6_gram8_checked : box11302_6_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_6_gram8_run (by decide +kernel)

def box11302_6_gram6 : Tree 12 := .split 2 0x87616031 3 4 (60876132174287) box11302_6_gram7 box11302_6_gram8
private theorem box11302_6_gram6_checked : box11302_6_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_6_gram6_run box11302_6_gram6_left_eq box11302_6_gram6_right_eq box11302_6_gram7_checked box11302_6_gram8_checked

def box11302_6_gram2 : Tree 12 := .split 3 0x854050424031 3 6 (66641564686244) box11302_6_gram3 box11302_6_gram6
private theorem box11302_6_gram2_checked : box11302_6_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_6_gram2_run box11302_6_gram2_left_eq box11302_6_gram2_right_eq box11302_6_gram3_checked box11302_6_gram6_checked

private def box11302_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_6_gram9_run0 : Option (Grid 12) := box11302_6_gram9_run0Rows.map Grid.ofRows
private theorem box11302_6_gram9_run0_eq : (box11302_6_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_6_gram9_run0 := by decide +kernel

private theorem box11302_6_gram9_run : box11302_6_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_6_gram9_run0 :=
  box11302_6_gram9_run0_eq

def box11302_6_gram9 : Tree 12 := .close 1 0x3041
private theorem box11302_6_gram9_checked : box11302_6_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_6_gram9_run (by decide +kernel)

def box11302_6_gram1 : Tree 12 := .split 1 0x5362 3 4 (101688156262597) box11302_6_gram2 box11302_6_gram9
private theorem box11302_6_gram1_checked : box11302_6_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_6_gram1_run box11302_6_gram1_left_eq box11302_6_gram1_right_eq box11302_6_gram2_checked box11302_6_gram9_checked

private def box11302_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram0_right.bind (run row11302Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11302_6_gram10_run0 : Option (Grid 12) := box11302_6_gram10_run0Rows.map Grid.ofRows
private theorem box11302_6_gram10_run0_eq : (box11302_6_gram0_right.bind (run row11302Orientation.signs 1 0x4362)) = box11302_6_gram10_run0 := by decide +kernel

private theorem box11302_6_gram10_run : box11302_6_gram0_right.bind (run row11302Orientation.signs 1 0x4362) = box11302_6_gram10_run0 :=
  box11302_6_gram10_run0_eq

private def box11302_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram10_run0 0 0 3 4 (73746612632833) false).map Grid.toRows)
private def box11302_6_gram10_left : Option (Grid 12) := box11302_6_gram10_leftRows.map Grid.ofRows
private theorem box11302_6_gram10_left_eq : splitChild? row11302Orientation.signs box11302_6_gram10_run0 0 0 3 4 (73746612632833) false = box11302_6_gram10_left := by decide +kernel

private def box11302_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram10_run0 0 0 3 4 (73746612632833) true).map Grid.toRows)
private def box11302_6_gram10_right : Option (Grid 12) := box11302_6_gram10_rightRows.map Grid.ofRows
private theorem box11302_6_gram10_right_eq : splitChild? row11302Orientation.signs box11302_6_gram10_run0 0 0 3 4 (73746612632833) true = box11302_6_gram10_right := by decide +kernel

private def box11302_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram10_left.bind (run row11302Orientation.signs 6 0x321021306394326450424031))).map Grid.toRows)
private def box11302_6_gram11_run0 : Option (Grid 12) := box11302_6_gram11_run0Rows.map Grid.ofRows
private theorem box11302_6_gram11_run0_eq : (box11302_6_gram10_left.bind (run row11302Orientation.signs 6 0x321021306394326450424031)) = box11302_6_gram11_run0 := by decide +kernel

private theorem box11302_6_gram11_run : box11302_6_gram10_left.bind (run row11302Orientation.signs 6 0x321021306394326450424031) = box11302_6_gram11_run0 :=
  box11302_6_gram11_run0_eq

private def box11302_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram11_run0 0 0 3 6 (143774275547885) false).map Grid.toRows)
private def box11302_6_gram11_left : Option (Grid 12) := box11302_6_gram11_leftRows.map Grid.ofRows
private theorem box11302_6_gram11_left_eq : splitChild? row11302Orientation.signs box11302_6_gram11_run0 0 0 3 6 (143774275547885) false = box11302_6_gram11_left := by decide +kernel

private def box11302_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram11_run0 0 0 3 6 (143774275547885) true).map Grid.toRows)
private def box11302_6_gram11_right : Option (Grid 12) := box11302_6_gram11_rightRows.map Grid.ofRows
private theorem box11302_6_gram11_right_eq : splitChild? row11302Orientation.signs box11302_6_gram11_run0 0 0 3 6 (143774275547885) true = box11302_6_gram11_right := by decide +kernel

private def box11302_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram11_left.bind (run row11302Orientation.signs 1 0x8163))).map Grid.toRows)
private def box11302_6_gram12_run0 : Option (Grid 12) := box11302_6_gram12_run0Rows.map Grid.ofRows
private theorem box11302_6_gram12_run0_eq : (box11302_6_gram11_left.bind (run row11302Orientation.signs 1 0x8163)) = box11302_6_gram12_run0 := by decide +kernel

private theorem box11302_6_gram12_run : box11302_6_gram11_left.bind (run row11302Orientation.signs 1 0x8163) = box11302_6_gram12_run0 :=
  box11302_6_gram12_run0_eq

private def box11302_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram12_run0 0 0 3 4 (46905360359405) false).map Grid.toRows)
private def box11302_6_gram12_left : Option (Grid 12) := box11302_6_gram12_leftRows.map Grid.ofRows
private theorem box11302_6_gram12_left_eq : splitChild? row11302Orientation.signs box11302_6_gram12_run0 0 0 3 4 (46905360359405) false = box11302_6_gram12_left := by decide +kernel

private def box11302_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram12_run0 0 0 3 4 (46905360359405) true).map Grid.toRows)
private def box11302_6_gram12_right : Option (Grid 12) := box11302_6_gram12_rightRows.map Grid.ofRows
private theorem box11302_6_gram12_right_eq : splitChild? row11302Orientation.signs box11302_6_gram12_run0 0 0 3 4 (46905360359405) true = box11302_6_gram12_right := by decide +kernel

private def box11302_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram12_left.bind (run row11302Orientation.signs 14 0x82618231213082953254924353428540324053989364504284314031))).map Grid.toRows)
private def box11302_6_gram13_run0 : Option (Grid 12) := box11302_6_gram13_run0Rows.map Grid.ofRows
private theorem box11302_6_gram13_run0_eq : (box11302_6_gram12_left.bind (run row11302Orientation.signs 14 0x82618231213082953254924353428540324053989364504284314031)) = box11302_6_gram13_run0 := by decide +kernel

private theorem box11302_6_gram13_run : box11302_6_gram12_left.bind (run row11302Orientation.signs 14 0x82618231213082953254924353428540324053989364504284314031) = box11302_6_gram13_run0 :=
  box11302_6_gram13_run0_eq

private def box11302_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram13_run0 0 0 3 6 (128496648417197) false).map Grid.toRows)
private def box11302_6_gram13_left : Option (Grid 12) := box11302_6_gram13_leftRows.map Grid.ofRows
private theorem box11302_6_gram13_left_eq : splitChild? row11302Orientation.signs box11302_6_gram13_run0 0 0 3 6 (128496648417197) false = box11302_6_gram13_left := by decide +kernel

private def box11302_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_6_gram13_run0 0 0 3 6 (128496648417197) true).map Grid.toRows)
private def box11302_6_gram13_right : Option (Grid 12) := box11302_6_gram13_rightRows.map Grid.ofRows
private theorem box11302_6_gram13_right_eq : splitChild? row11302Orientation.signs box11302_6_gram13_run0 0 0 3 6 (128496648417197) true = box11302_6_gram13_right := by decide +kernel

private def box11302_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram13_left.bind (run row11302Orientation.signs 12 0x518381625342514242302130512032545043539893643210))).map Grid.toRows)
private def box11302_6_gram14_run0 : Option (Grid 12) := box11302_6_gram14_run0Rows.map Grid.ofRows
private theorem box11302_6_gram14_run0_eq : (box11302_6_gram13_left.bind (run row11302Orientation.signs 12 0x518381625342514242302130512032545043539893643210)) = box11302_6_gram14_run0 := by decide +kernel

private theorem box11302_6_gram14_run : box11302_6_gram13_left.bind (run row11302Orientation.signs 12 0x518381625342514242302130512032545043539893643210) = box11302_6_gram14_run0 :=
  box11302_6_gram14_run0_eq

def box11302_6_gram14 : Tree 12 := .close 12 0x518381625342514242302130512032545043539893643210
private theorem box11302_6_gram14_checked : box11302_6_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box11302_6_gram14_run (by decide +kernel)

private def box11302_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram13_right.bind (run row11302Orientation.signs 13 0x6085608285625062658085608260508660838063654360826031))).map Grid.toRows)
private def box11302_6_gram15_run0 : Option (Grid 12) := box11302_6_gram15_run0Rows.map Grid.ofRows
private theorem box11302_6_gram15_run0_eq : (box11302_6_gram13_right.bind (run row11302Orientation.signs 13 0x6085608285625062658085608260508660838063654360826031)) = box11302_6_gram15_run0 := by decide +kernel

private theorem box11302_6_gram15_run : box11302_6_gram13_right.bind (run row11302Orientation.signs 13 0x6085608285625062658085608260508660838063654360826031) = box11302_6_gram15_run0 :=
  box11302_6_gram15_run0_eq

def box11302_6_gram15 : Tree 12 := .close 13 0x6085608285625062658085608260508660838063654360826031
private theorem box11302_6_gram15_checked : box11302_6_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11302_6_gram15_run (by decide +kernel)

def box11302_6_gram13 : Tree 12 := .split 14 0x82618231213082953254924353428540324053989364504284314031 3 6 (128496648417197) box11302_6_gram14 box11302_6_gram15
private theorem box11302_6_gram13_checked : box11302_6_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box11302_6_gram13_run box11302_6_gram13_left_eq box11302_6_gram13_right_eq box11302_6_gram14_checked box11302_6_gram15_checked

private def box11302_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram12_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_6_gram16_run0 : Option (Grid 12) := box11302_6_gram16_run0Rows.map Grid.ofRows
private theorem box11302_6_gram16_run0_eq : (box11302_6_gram12_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_6_gram16_run0 := by decide +kernel

private theorem box11302_6_gram16_run : box11302_6_gram12_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_6_gram16_run0 :=
  box11302_6_gram16_run0_eq

def box11302_6_gram16 : Tree 12 := .close 3 0x432032644031
private theorem box11302_6_gram16_checked : box11302_6_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box11302_6_gram16_run (by decide +kernel)

def box11302_6_gram12 : Tree 12 := .split 1 0x8163 3 4 (46905360359405) box11302_6_gram13 box11302_6_gram16
private theorem box11302_6_gram12_checked : box11302_6_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box11302_6_gram12_run box11302_6_gram12_left_eq box11302_6_gram12_right_eq box11302_6_gram13_checked box11302_6_gram16_checked

private def box11302_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram11_right.bind (run row11302Orientation.signs 32 0x8542824184215421423021305120321050988295326490439062854260328261924182318031403143218540423021303210936432646083827384637263916381632163))).map Grid.toRows)
private def box11302_6_gram17_run0 : Option (Grid 12) := box11302_6_gram17_run0Rows.map Grid.ofRows
private theorem box11302_6_gram17_run0_eq : (box11302_6_gram11_right.bind (run row11302Orientation.signs 32 0x8542824184215421423021305120321050988295326490439062854260328261924182318031403143218540423021303210936432646083827384637263916381632163)) = box11302_6_gram17_run0 := by decide +kernel

private def box11302_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram17_run0.bind (run row11302Orientation.signs 2 0x85428241))).map Grid.toRows)
private def box11302_6_gram17_run32 : Option (Grid 12) := box11302_6_gram17_run32Rows.map Grid.ofRows
private theorem box11302_6_gram17_run32_eq : (box11302_6_gram17_run0.bind (run row11302Orientation.signs 2 0x85428241)) = box11302_6_gram17_run32 := by decide +kernel

private theorem box11302_6_gram17_run : box11302_6_gram11_right.bind (run row11302Orientation.signs 34 0x8542824184215421423021305120321050988295326490439062854260328261924182318031403143218540423021303210936432646083827384637263916381632163) = box11302_6_gram17_run32 :=
  run_from_eq row11302Orientation.signs 32 2 0x8542824184215421423021305120321050988295326490439062854260328261924182318031403143218540423021303210936432646083827384637263916381632163 box11302_6_gram17_run0_eq (box11302_6_gram17_run32_eq)

def box11302_6_gram17 : Tree 12 := .close 34 0x8542824184215421423021305120321050988295326490439062854260328261924182318031403143218540423021303210936432646083827384637263916381632163
private theorem box11302_6_gram17_checked : box11302_6_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box11302_6_gram17_run (by decide +kernel)

def box11302_6_gram11 : Tree 12 := .split 6 0x321021306394326450424031 3 6 (143774275547885) box11302_6_gram12 box11302_6_gram17
private theorem box11302_6_gram11_checked : box11302_6_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box11302_6_gram11_run box11302_6_gram11_left_eq box11302_6_gram11_right_eq box11302_6_gram12_checked box11302_6_gram17_checked

private def box11302_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_6_gram10_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_6_gram18_run0 : Option (Grid 12) := box11302_6_gram18_run0Rows.map Grid.ofRows
private theorem box11302_6_gram18_run0_eq : (box11302_6_gram10_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_6_gram18_run0 := by decide +kernel

private theorem box11302_6_gram18_run : box11302_6_gram10_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_6_gram18_run0 :=
  box11302_6_gram18_run0_eq

def box11302_6_gram18 : Tree 12 := .close 2 0x31203264
private theorem box11302_6_gram18_checked : box11302_6_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box11302_6_gram18_run (by decide +kernel)

def box11302_6_gram10 : Tree 12 := .split 1 0x4362 3 4 (73746612632833) box11302_6_gram11 box11302_6_gram18
private theorem box11302_6_gram10_checked : box11302_6_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_6_gram10_run box11302_6_gram10_left_eq box11302_6_gram10_right_eq box11302_6_gram11_checked box11302_6_gram18_checked

def box11302_6_gram0 : Tree 12 := .split 4 0x5320321065422140 3 6 (113219021286510) box11302_6_gram1 box11302_6_gram10
private theorem box11302_6_gram0_checked : box11302_6_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_6_start = true :=
  Tree.checkToFrom_split_eq box11302_6_gram0_run box11302_6_gram0_left_eq box11302_6_gram0_right_eq box11302_6_gram1_checked box11302_6_gram10_checked

def box11302_6 : CoherenceTree 12 := .box box11302_6_gram0

theorem box11302_6_checked : box11302_6.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11302_6_gram0)
    box11302_6_start_eq box11302_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
