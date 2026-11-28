module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21998_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box21998_1_start : Option (Grid 12) := box21998_1_startRows.map Grid.ofRows
private theorem box21998_1_start_eq : (some (angleStart row21998Pattern row21998Cuts (204157319045446, 204526754952379))) = box21998_1_start := by decide +kernel

private def box21998_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_start.bind (run row21998Orientation.signs 12 0x213032102153213032108496b09321538531946021303210))).map Grid.toRows)
private def box21998_1_gram0_run0 : Option (Grid 12) := box21998_1_gram0_run0Rows.map Grid.ofRows
private theorem box21998_1_gram0_run0_eq : (box21998_1_start.bind (run row21998Orientation.signs 12 0x213032102153213032108496b09321538531946021303210)) = box21998_1_gram0_run0 := by decide +kernel

private theorem box21998_1_gram0_run : box21998_1_start.bind (run row21998Orientation.signs 12 0x213032102153213032108496b09321538531946021303210) = box21998_1_gram0_run0 :=
  box21998_1_gram0_run0_eq

private def box21998_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram0_run0 0 0 2 8 (105149771529920) false).map Grid.toRows)
private def box21998_1_gram0_left : Option (Grid 12) := box21998_1_gram0_leftRows.map Grid.ofRows
private theorem box21998_1_gram0_left_eq : splitChild? row21998Orientation.signs box21998_1_gram0_run0 0 0 2 8 (105149771529920) false = box21998_1_gram0_left := by decide +kernel

private def box21998_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram0_run0 0 0 2 8 (105149771529920) true).map Grid.toRows)
private def box21998_1_gram0_right : Option (Grid 12) := box21998_1_gram0_rightRows.map Grid.ofRows
private theorem box21998_1_gram0_right_eq : splitChild? row21998Orientation.signs box21998_1_gram0_run0 0 0 2 8 (105149771529920) true = box21998_1_gram0_right := by decide +kernel

private def box21998_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram0_left.bind (run row21998Orientation.signs 22 0x80b9b051b13250212130321021533210b253b83221303210b253215321303210215321303210215321303210))).map Grid.toRows)
private def box21998_1_gram1_run0 : Option (Grid 12) := box21998_1_gram1_run0Rows.map Grid.ofRows
private theorem box21998_1_gram1_run0_eq : (box21998_1_gram0_left.bind (run row21998Orientation.signs 22 0x80b9b051b13250212130321021533210b253b83221303210b253215321303210215321303210215321303210)) = box21998_1_gram1_run0 := by decide +kernel

private theorem box21998_1_gram1_run : box21998_1_gram0_left.bind (run row21998Orientation.signs 22 0x80b9b051b13250212130321021533210b253b83221303210b253215321303210215321303210215321303210) = box21998_1_gram1_run0 :=
  box21998_1_gram1_run0_eq

private def box21998_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram1_run0 0 0 0 8 (131393519660693) false).map Grid.toRows)
private def box21998_1_gram1_left : Option (Grid 12) := box21998_1_gram1_leftRows.map Grid.ofRows
private theorem box21998_1_gram1_left_eq : splitChild? row21998Orientation.signs box21998_1_gram1_run0 0 0 0 8 (131393519660693) false = box21998_1_gram1_left := by decide +kernel

private def box21998_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram1_run0 0 0 0 8 (131393519660693) true).map Grid.toRows)
private def box21998_1_gram1_right : Option (Grid 12) := box21998_1_gram1_rightRows.map Grid.ofRows
private theorem box21998_1_gram1_right_eq : splitChild? row21998Orientation.signs box21998_1_gram1_run0 0 0 0 8 (131393519660693) true = box21998_1_gram1_right := by decide +kernel

private def box21998_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram1_left.bind (run row21998Orientation.signs 32 0x218782b67194b25386b291b2b682b3829781532192b0b6908690749097809180218094608130b12071208210321074ba80b9b098978392839083b753b253215391b2b1327032b0515321b49021809460321080b9b3987398b198b09892b397839283908373827182b832b1328021918021808210))).map Grid.toRows)
private def box21998_1_gram2_run0 : Option (Grid 12) := box21998_1_gram2_run0Rows.map Grid.ofRows
private theorem box21998_1_gram2_run0_eq : (box21998_1_gram1_left.bind (run row21998Orientation.signs 32 0x218782b67194b25386b291b2b682b3829781532192b0b6908690749097809180218094608130b12071208210321074ba80b9b098978392839083b753b253215391b2b1327032b0515321b49021809460321080b9b3987398b198b09892b397839283908373827182b832b1328021918021808210)) = box21998_1_gram2_run0 := by decide +kernel

private def box21998_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram2_run0.bind (run row21998Orientation.signs 26 0x218782b67194b25386b291b2b682b3829781532192b0b6908690749097809180218094608130b12071208210321074ba80b9b098))).map Grid.toRows)
private def box21998_1_gram2_run32 : Option (Grid 12) := box21998_1_gram2_run32Rows.map Grid.ofRows
private theorem box21998_1_gram2_run32_eq : (box21998_1_gram2_run0.bind (run row21998Orientation.signs 26 0x218782b67194b25386b291b2b682b3829781532192b0b6908690749097809180218094608130b12071208210321074ba80b9b098)) = box21998_1_gram2_run32 := by decide +kernel

private theorem box21998_1_gram2_run : box21998_1_gram1_left.bind (run row21998Orientation.signs 58 0x218782b67194b25386b291b2b682b3829781532192b0b6908690749097809180218094608130b12071208210321074ba80b9b098978392839083b753b253215391b2b1327032b0515321b49021809460321080b9b3987398b198b09892b397839283908373827182b832b1328021918021808210) = box21998_1_gram2_run32 :=
  run_from_eq row21998Orientation.signs 32 26 0x218782b67194b25386b291b2b682b3829781532192b0b6908690749097809180218094608130b12071208210321074ba80b9b098978392839083b753b253215391b2b1327032b0515321b49021809460321080b9b3987398b198b09892b397839283908373827182b832b1328021918021808210 box21998_1_gram2_run0_eq (box21998_1_gram2_run32_eq)

def box21998_1_gram2 : Tree 12 := .close 58 0x218782b67194b25386b291b2b682b3829781532192b0b6908690749097809180218094608130b12071208210321074ba80b9b098978392839083b753b253215391b2b1327032b0515321b49021809460321080b9b3987398b198b09892b397839283908373827182b832b1328021918021808210
private theorem box21998_1_gram2_checked : box21998_1_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box21998_1_gram2_run (by decide +kernel)

private def box21998_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram1_right.bind (run row21998Orientation.signs 2 0x71207082))).map Grid.toRows)
private def box21998_1_gram3_run0 : Option (Grid 12) := box21998_1_gram3_run0Rows.map Grid.ofRows
private theorem box21998_1_gram3_run0_eq : (box21998_1_gram1_right.bind (run row21998Orientation.signs 2 0x71207082)) = box21998_1_gram3_run0 := by decide +kernel

private theorem box21998_1_gram3_run : box21998_1_gram1_right.bind (run row21998Orientation.signs 2 0x71207082) = box21998_1_gram3_run0 :=
  box21998_1_gram3_run0_eq

private def box21998_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram3_run0 0 0 2 8 (59915252879780) false).map Grid.toRows)
private def box21998_1_gram3_left : Option (Grid 12) := box21998_1_gram3_leftRows.map Grid.ofRows
private theorem box21998_1_gram3_left_eq : splitChild? row21998Orientation.signs box21998_1_gram3_run0 0 0 2 8 (59915252879780) false = box21998_1_gram3_left := by decide +kernel

private def box21998_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram3_run0 0 0 2 8 (59915252879780) true).map Grid.toRows)
private def box21998_1_gram3_right : Option (Grid 12) := box21998_1_gram3_rightRows.map Grid.ofRows
private theorem box21998_1_gram3_right_eq : splitChild? row21998Orientation.signs box21998_1_gram3_run0 0 0 2 8 (59915252879780) true = box21998_1_gram3_right := by decide +kernel

private def box21998_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram3_left.bind (run row21998Orientation.signs 12 0xb2939283b253b38232b99283b253b38232b99283b253b382))).map Grid.toRows)
private def box21998_1_gram4_run0 : Option (Grid 12) := box21998_1_gram4_run0Rows.map Grid.ofRows
private theorem box21998_1_gram4_run0_eq : (box21998_1_gram3_left.bind (run row21998Orientation.signs 12 0xb2939283b253b38232b99283b253b38232b99283b253b382)) = box21998_1_gram4_run0 := by decide +kernel

private theorem box21998_1_gram4_run : box21998_1_gram3_left.bind (run row21998Orientation.signs 12 0xb2939283b253b38232b99283b253b38232b99283b253b382) = box21998_1_gram4_run0 :=
  box21998_1_gram4_run0_eq

def box21998_1_gram4 : Tree 12 := .close 12 0xb2939283b253b38232b99283b253b38232b99283b253b382
private theorem box21998_1_gram4_checked : box21998_1_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box21998_1_gram4_run (by decide +kernel)

private def box21998_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram3_right.bind (run row21998Orientation.signs 5 0xb7329783715373827182))).map Grid.toRows)
private def box21998_1_gram5_run0 : Option (Grid 12) := box21998_1_gram5_run0Rows.map Grid.ofRows
private theorem box21998_1_gram5_run0_eq : (box21998_1_gram3_right.bind (run row21998Orientation.signs 5 0xb7329783715373827182)) = box21998_1_gram5_run0 := by decide +kernel

private theorem box21998_1_gram5_run : box21998_1_gram3_right.bind (run row21998Orientation.signs 5 0xb7329783715373827182) = box21998_1_gram5_run0 :=
  box21998_1_gram5_run0_eq

private def box21998_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram5_run0 0 0 0 8 (167960137306536) false).map Grid.toRows)
private def box21998_1_gram5_left : Option (Grid 12) := box21998_1_gram5_leftRows.map Grid.ofRows
private theorem box21998_1_gram5_left_eq : splitChild? row21998Orientation.signs box21998_1_gram5_run0 0 0 0 8 (167960137306536) false = box21998_1_gram5_left := by decide +kernel

private def box21998_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram5_run0 0 0 0 8 (167960137306536) true).map Grid.toRows)
private def box21998_1_gram5_right : Option (Grid 12) := box21998_1_gram5_rightRows.map Grid.ofRows
private theorem box21998_1_gram5_right_eq : splitChild? row21998Orientation.signs box21998_1_gram5_run0 0 0 0 8 (167960137306536) true = box21998_1_gram5_right := by decide +kernel

private def box21998_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram5_left.bind (run row21998Orientation.signs 10 0x97837392974074ba9283b4909460b09390837082))).map Grid.toRows)
private def box21998_1_gram6_run0 : Option (Grid 12) := box21998_1_gram6_run0Rows.map Grid.ofRows
private theorem box21998_1_gram6_run0_eq : (box21998_1_gram5_left.bind (run row21998Orientation.signs 10 0x97837392974074ba9283b4909460b09390837082)) = box21998_1_gram6_run0 := by decide +kernel

private theorem box21998_1_gram6_run : box21998_1_gram5_left.bind (run row21998Orientation.signs 10 0x97837392974074ba9283b4909460b09390837082) = box21998_1_gram6_run0 :=
  box21998_1_gram6_run0_eq

def box21998_1_gram6 : Tree 12 := .close 10 0x97837392974074ba9283b4909460b09390837082
private theorem box21998_1_gram6_checked : box21998_1_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box21998_1_gram6_run (by decide +kernel)

private def box21998_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram5_right.bind (run row21998Orientation.signs 32 0x71647682718261828172764281327691749197814281847182714231213071204310321074ba84a7a897218771947094a974849174919781b490946074ba71944091b4907490946074ba4091b49094604091946040919781b05161909130b198908391808130))).map Grid.toRows)
private def box21998_1_gram7_run0 : Option (Grid 12) := box21998_1_gram7_run0Rows.map Grid.ofRows
private theorem box21998_1_gram7_run0_eq : (box21998_1_gram5_right.bind (run row21998Orientation.signs 32 0x71647682718261828172764281327691749197814281847182714231213071204310321074ba84a7a897218771947094a974849174919781b490946074ba71944091b4907490946074ba4091b49094604091946040919781b05161909130b198908391808130)) = box21998_1_gram7_run0 := by decide +kernel

private def box21998_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram7_run0.bind (run row21998Orientation.signs 19 0x71647682718261828172764281327691749197814281847182714231213071204310321074ba))).map Grid.toRows)
private def box21998_1_gram7_run32 : Option (Grid 12) := box21998_1_gram7_run32Rows.map Grid.ofRows
private theorem box21998_1_gram7_run32_eq : (box21998_1_gram7_run0.bind (run row21998Orientation.signs 19 0x71647682718261828172764281327691749197814281847182714231213071204310321074ba)) = box21998_1_gram7_run32 := by decide +kernel

private theorem box21998_1_gram7_run : box21998_1_gram5_right.bind (run row21998Orientation.signs 51 0x71647682718261828172764281327691749197814281847182714231213071204310321074ba84a7a897218771947094a974849174919781b490946074ba71944091b4907490946074ba4091b49094604091946040919781b05161909130b198908391808130) = box21998_1_gram7_run32 :=
  run_from_eq row21998Orientation.signs 32 19 0x71647682718261828172764281327691749197814281847182714231213071204310321074ba84a7a897218771947094a974849174919781b490946074ba71944091b4907490946074ba4091b49094604091946040919781b05161909130b198908391808130 box21998_1_gram7_run0_eq (box21998_1_gram7_run32_eq)

def box21998_1_gram7 : Tree 12 := .close 51 0x71647682718261828172764281327691749197814281847182714231213071204310321074ba84a7a897218771947094a974849174919781b490946074ba71944091b4907490946074ba4091b49094604091946040919781b05161909130b198908391808130
private theorem box21998_1_gram7_checked : box21998_1_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box21998_1_gram7_run (by decide +kernel)

def box21998_1_gram5 : Tree 12 := .split 5 0xb7329783715373827182 0 8 (167960137306536) box21998_1_gram6 box21998_1_gram7
private theorem box21998_1_gram5_checked : box21998_1_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_1_gram5_run box21998_1_gram5_left_eq box21998_1_gram5_right_eq box21998_1_gram6_checked box21998_1_gram7_checked

def box21998_1_gram3 : Tree 12 := .split 2 0x71207082 2 8 (59915252879780) box21998_1_gram4 box21998_1_gram5
private theorem box21998_1_gram3_checked : box21998_1_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box21998_1_gram3_run box21998_1_gram3_left_eq box21998_1_gram3_right_eq box21998_1_gram4_checked box21998_1_gram5_checked

def box21998_1_gram1 : Tree 12 := .split 22 0x80b9b051b13250212130321021533210b253b83221303210b253215321303210215321303210215321303210 0 8 (131393519660693) box21998_1_gram2 box21998_1_gram3
private theorem box21998_1_gram1_checked : box21998_1_gram1.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box21998_1_gram1_run box21998_1_gram1_left_eq box21998_1_gram1_right_eq box21998_1_gram2_checked box21998_1_gram3_checked

private def box21998_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram0_right.bind (run row21998Orientation.signs 22 0xb051712091b595838532b132803270325021213032102153b253825321303210215321303210215321303210))).map Grid.toRows)
private def box21998_1_gram8_run0 : Option (Grid 12) := box21998_1_gram8_run0Rows.map Grid.ofRows
private theorem box21998_1_gram8_run0_eq : (box21998_1_gram0_right.bind (run row21998Orientation.signs 22 0xb051712091b595838532b132803270325021213032102153b253825321303210215321303210215321303210)) = box21998_1_gram8_run0 := by decide +kernel

private theorem box21998_1_gram8_run : box21998_1_gram0_right.bind (run row21998Orientation.signs 22 0xb051712091b595838532b132803270325021213032102153b253825321303210215321303210215321303210) = box21998_1_gram8_run0 :=
  box21998_1_gram8_run0_eq

private def box21998_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram8_run0 0 0 0 8 (148886931367452) false).map Grid.toRows)
private def box21998_1_gram8_left : Option (Grid 12) := box21998_1_gram8_leftRows.map Grid.ofRows
private theorem box21998_1_gram8_left_eq : splitChild? row21998Orientation.signs box21998_1_gram8_run0 0 0 0 8 (148886931367452) false = box21998_1_gram8_left := by decide +kernel

private def box21998_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram8_run0 0 0 0 8 (148886931367452) true).map Grid.toRows)
private def box21998_1_gram8_right : Option (Grid 12) := box21998_1_gram8_rightRows.map Grid.ofRows
private theorem box21998_1_gram8_right_eq : splitChild? row21998Orientation.signs box21998_1_gram8_run0 0 0 0 8 (148886931367452) true = box21998_1_gram8_right := by decide +kernel

private def box21998_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram8_left.bind (run row21998Orientation.signs 5 0x80212180823081208210))).map Grid.toRows)
private def box21998_1_gram9_run0 : Option (Grid 12) := box21998_1_gram9_run0Rows.map Grid.ofRows
private theorem box21998_1_gram9_run0_eq : (box21998_1_gram8_left.bind (run row21998Orientation.signs 5 0x80212180823081208210)) = box21998_1_gram9_run0 := by decide +kernel

private theorem box21998_1_gram9_run : box21998_1_gram8_left.bind (run row21998Orientation.signs 5 0x80212180823081208210) = box21998_1_gram9_run0 :=
  box21998_1_gram9_run0_eq

def box21998_1_gram9 : Tree 12 := .close 5 0x80212180823081208210
private theorem box21998_1_gram9_checked : box21998_1_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box21998_1_gram9_run (by decide +kernel)

private def box21998_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram8_right.bind (run row21998Orientation.signs 2 0xb4909083))).map Grid.toRows)
private def box21998_1_gram10_run0 : Option (Grid 12) := box21998_1_gram10_run0Rows.map Grid.ofRows
private theorem box21998_1_gram10_run0_eq : (box21998_1_gram8_right.bind (run row21998Orientation.signs 2 0xb4909083)) = box21998_1_gram10_run0 := by decide +kernel

private theorem box21998_1_gram10_run : box21998_1_gram8_right.bind (run row21998Orientation.signs 2 0xb4909083) = box21998_1_gram10_run0 :=
  box21998_1_gram10_run0_eq

private def box21998_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram10_run0 0 0 2 8 (150384081155177) false).map Grid.toRows)
private def box21998_1_gram10_left : Option (Grid 12) := box21998_1_gram10_leftRows.map Grid.ofRows
private theorem box21998_1_gram10_left_eq : splitChild? row21998Orientation.signs box21998_1_gram10_run0 0 0 2 8 (150384081155177) false = box21998_1_gram10_left := by decide +kernel

private def box21998_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram10_run0 0 0 2 8 (150384081155177) true).map Grid.toRows)
private def box21998_1_gram10_right : Option (Grid 12) := box21998_1_gram10_rightRows.map Grid.ofRows
private theorem box21998_1_gram10_right_eq : splitChild? row21998Orientation.signs box21998_1_gram10_run0 0 0 2 8 (150384081155177) true = box21998_1_gram10_right := by decide +kernel

private def box21998_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram10_left.bind (run row21998Orientation.signs 5 0x74ba7153b73297837382))).map Grid.toRows)
private def box21998_1_gram11_run0 : Option (Grid 12) := box21998_1_gram11_run0Rows.map Grid.ofRows
private theorem box21998_1_gram11_run0_eq : (box21998_1_gram10_left.bind (run row21998Orientation.signs 5 0x74ba7153b73297837382)) = box21998_1_gram11_run0 := by decide +kernel

private theorem box21998_1_gram11_run : box21998_1_gram10_left.bind (run row21998Orientation.signs 5 0x74ba7153b73297837382) = box21998_1_gram11_run0 :=
  box21998_1_gram11_run0_eq

private def box21998_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram11_run0 0 0 0 8 (176706843159915) false).map Grid.toRows)
private def box21998_1_gram11_left : Option (Grid 12) := box21998_1_gram11_leftRows.map Grid.ofRows
private theorem box21998_1_gram11_left_eq : splitChild? row21998Orientation.signs box21998_1_gram11_run0 0 0 0 8 (176706843159915) false = box21998_1_gram11_left := by decide +kernel

private def box21998_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_1_gram11_run0 0 0 0 8 (176706843159915) true).map Grid.toRows)
private def box21998_1_gram11_right : Option (Grid 12) := box21998_1_gram11_rightRows.map Grid.ofRows
private theorem box21998_1_gram11_right_eq : splitChild? row21998Orientation.signs box21998_1_gram11_run0 0 0 0 8 (176706843159915) true = box21998_1_gram11_right := by decide +kernel

private def box21998_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram11_left.bind (run row21998Orientation.signs 16 0x218771949781749021909460913091b595839083718270829281853121808130))).map Grid.toRows)
private def box21998_1_gram12_run0 : Option (Grid 12) := box21998_1_gram12_run0Rows.map Grid.ofRows
private theorem box21998_1_gram12_run0_eq : (box21998_1_gram11_left.bind (run row21998Orientation.signs 16 0x218771949781749021909460913091b595839083718270829281853121808130)) = box21998_1_gram12_run0 := by decide +kernel

private theorem box21998_1_gram12_run : box21998_1_gram11_left.bind (run row21998Orientation.signs 16 0x218771949781749021909460913091b595839083718270829281853121808130) = box21998_1_gram12_run0 :=
  box21998_1_gram12_run0_eq

def box21998_1_gram12 : Tree 12 := .close 16 0x218771949781749021909460913091b595839083718270829281853121808130
private theorem box21998_1_gram12_checked : box21998_1_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box21998_1_gram12_run (by decide +kernel)

private def box21998_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram11_right.bind (run row21998Orientation.signs 15 0x9074978174ba719440919781b49074907190946040919781913090837082))).map Grid.toRows)
private def box21998_1_gram13_run0 : Option (Grid 12) := box21998_1_gram13_run0Rows.map Grid.ofRows
private theorem box21998_1_gram13_run0_eq : (box21998_1_gram11_right.bind (run row21998Orientation.signs 15 0x9074978174ba719440919781b49074907190946040919781913090837082)) = box21998_1_gram13_run0 := by decide +kernel

private theorem box21998_1_gram13_run : box21998_1_gram11_right.bind (run row21998Orientation.signs 15 0x9074978174ba719440919781b49074907190946040919781913090837082) = box21998_1_gram13_run0 :=
  box21998_1_gram13_run0_eq

def box21998_1_gram13 : Tree 12 := .close 15 0x9074978174ba719440919781b49074907190946040919781913090837082
private theorem box21998_1_gram13_checked : box21998_1_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box21998_1_gram13_run (by decide +kernel)

def box21998_1_gram11 : Tree 12 := .split 5 0x74ba7153b73297837382 0 8 (176706843159915) box21998_1_gram12 box21998_1_gram13
private theorem box21998_1_gram11_checked : box21998_1_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box21998_1_gram11_run box21998_1_gram11_left_eq box21998_1_gram11_right_eq box21998_1_gram12_checked box21998_1_gram13_checked

private def box21998_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_1_gram10_right.bind (run row21998Orientation.signs 21 0x74ba7485b753b453b3925462853275328491429192813251219091209210738521856582853291329281))).map Grid.toRows)
private def box21998_1_gram14_run0 : Option (Grid 12) := box21998_1_gram14_run0Rows.map Grid.ofRows
private theorem box21998_1_gram14_run0_eq : (box21998_1_gram10_right.bind (run row21998Orientation.signs 21 0x74ba7485b753b453b3925462853275328491429192813251219091209210738521856582853291329281)) = box21998_1_gram14_run0 := by decide +kernel

private theorem box21998_1_gram14_run : box21998_1_gram10_right.bind (run row21998Orientation.signs 21 0x74ba7485b753b453b3925462853275328491429192813251219091209210738521856582853291329281) = box21998_1_gram14_run0 :=
  box21998_1_gram14_run0_eq

def box21998_1_gram14 : Tree 12 := .close 21 0x74ba7485b753b453b3925462853275328491429192813251219091209210738521856582853291329281
private theorem box21998_1_gram14_checked : box21998_1_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box21998_1_gram14_run (by decide +kernel)

def box21998_1_gram10 : Tree 12 := .split 2 0xb4909083 2 8 (150384081155177) box21998_1_gram11 box21998_1_gram14
private theorem box21998_1_gram10_checked : box21998_1_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box21998_1_gram10_run box21998_1_gram10_left_eq box21998_1_gram10_right_eq box21998_1_gram11_checked box21998_1_gram14_checked

def box21998_1_gram8 : Tree 12 := .split 22 0xb051712091b595838532b132803270325021213032102153b253825321303210215321303210215321303210 0 8 (148886931367452) box21998_1_gram9 box21998_1_gram10
private theorem box21998_1_gram8_checked : box21998_1_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_1_gram8_run box21998_1_gram8_left_eq box21998_1_gram8_right_eq box21998_1_gram9_checked box21998_1_gram10_checked

def box21998_1_gram0 : Tree 12 := .split 12 0x213032102153213032108496b09321538531946021303210 2 8 (105149771529920) box21998_1_gram1 box21998_1_gram8
private theorem box21998_1_gram0_checked : box21998_1_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_1_start = true :=
  Tree.checkToFrom_split_eq box21998_1_gram0_run box21998_1_gram0_left_eq box21998_1_gram0_right_eq box21998_1_gram1_checked box21998_1_gram8_checked

def box21998_1 : CoherenceTree 12 := .box box21998_1_gram0

theorem box21998_1_checked : box21998_1.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box21998_1_gram0)
    box21998_1_start_eq box21998_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
