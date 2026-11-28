module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box18679_4_start : Option (Grid 12) := box18679_4_startRows.map Grid.ofRows
private theorem box18679_4_start_eq : (some (angleStart row18679Pattern row18679Cuts (205265626766245, 205635062673177))) = box18679_4_start := by decide +kernel

private def box18679_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_start.bind (run row18679Orientation.signs 27 0x928482408231823021303210215321303210215321303210215321303210215321303210819491742153743021303210215363514380))).map Grid.toRows)
private def box18679_4_gram0_run0 : Option (Grid 12) := box18679_4_gram0_run0Rows.map Grid.ofRows
private theorem box18679_4_gram0_run0_eq : (box18679_4_start.bind (run row18679Orientation.signs 27 0x928482408231823021303210215321303210215321303210215321303210215321303210819491742153743021303210215363514380)) = box18679_4_gram0_run0 := by decide +kernel

private theorem box18679_4_gram0_run : box18679_4_start.bind (run row18679Orientation.signs 27 0x928482408231823021303210215321303210215321303210215321303210215321303210819491742153743021303210215363514380) = box18679_4_gram0_run0 :=
  box18679_4_gram0_run0_eq

private def box18679_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram0_run0 0 0 3 9 (-111770001300544) false).map Grid.toRows)
private def box18679_4_gram0_left : Option (Grid 12) := box18679_4_gram0_leftRows.map Grid.ofRows
private theorem box18679_4_gram0_left_eq : splitChild? row18679Orientation.signs box18679_4_gram0_run0 0 0 3 9 (-111770001300544) false = box18679_4_gram0_left := by decide +kernel

private def box18679_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram0_run0 0 0 3 9 (-111770001300544) true).map Grid.toRows)
private def box18679_4_gram0_right : Option (Grid 12) := box18679_4_gram0_rightRows.map Grid.ofRows
private theorem box18679_4_gram0_right_eq : splitChild? row18679Orientation.signs box18679_4_gram0_run0 0 0 3 9 (-111770001300544) true = box18679_4_gram0_right := by decide +kernel

private def box18679_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram0_left.bind (run row18679Orientation.signs 5 0x43214398639790839531))).map Grid.toRows)
private def box18679_4_gram1_run0 : Option (Grid 12) := box18679_4_gram1_run0Rows.map Grid.ofRows
private theorem box18679_4_gram1_run0_eq : (box18679_4_gram0_left.bind (run row18679Orientation.signs 5 0x43214398639790839531)) = box18679_4_gram1_run0 := by decide +kernel

private theorem box18679_4_gram1_run : box18679_4_gram0_left.bind (run row18679Orientation.signs 5 0x43214398639790839531) = box18679_4_gram1_run0 :=
  box18679_4_gram1_run0_eq

private def box18679_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram1_run0 0 0 3 9 (-158702531986861) false).map Grid.toRows)
private def box18679_4_gram1_left : Option (Grid 12) := box18679_4_gram1_leftRows.map Grid.ofRows
private theorem box18679_4_gram1_left_eq : splitChild? row18679Orientation.signs box18679_4_gram1_run0 0 0 3 9 (-158702531986861) false = box18679_4_gram1_left := by decide +kernel

private def box18679_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram1_run0 0 0 3 9 (-158702531986861) true).map Grid.toRows)
private def box18679_4_gram1_right : Option (Grid 12) := box18679_4_gram1_rightRows.map Grid.ofRows
private theorem box18679_4_gram1_right_eq : splitChild? row18679Orientation.signs box18679_4_gram1_run0 0 0 3 9 (-158702531986861) true = box18679_4_gram1_right := by decide +kernel

private def box18679_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram1_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_4_gram2_run0 : Option (Grid 12) := box18679_4_gram2_run0Rows.map Grid.ofRows
private theorem box18679_4_gram2_run0_eq : (box18679_4_gram1_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_4_gram2_run0 := by decide +kernel

private theorem box18679_4_gram2_run : box18679_4_gram1_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_4_gram2_run0 :=
  box18679_4_gram2_run0_eq

def box18679_4_gram2 : Tree 12 := .close 1 0x9043
private theorem box18679_4_gram2_checked : box18679_4_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_4_gram2_run (by decide +kernel)

private theorem box18679_4_gram3_run : box18679_4_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_4_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_4_gram1_right

private def box18679_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram1_right 0 0 3 4 (88705660530529) false).map Grid.toRows)
private def box18679_4_gram3_left : Option (Grid 12) := box18679_4_gram3_leftRows.map Grid.ofRows
private theorem box18679_4_gram3_left_eq : splitChild? row18679Orientation.signs box18679_4_gram1_right 0 0 3 4 (88705660530529) false = box18679_4_gram3_left := by decide +kernel

private def box18679_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram1_right 0 0 3 4 (88705660530529) true).map Grid.toRows)
private def box18679_4_gram3_right : Option (Grid 12) := box18679_4_gram3_rightRows.map Grid.ofRows
private theorem box18679_4_gram3_right_eq : splitChild? row18679Orientation.signs box18679_4_gram1_right 0 0 3 4 (88705660530529) true = box18679_4_gram3_right := by decide +kernel

private def box18679_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram3_left.bind (run row18679Orientation.signs 16 0x2130928460846052864265328541403150214380824032409084814354324031))).map Grid.toRows)
private def box18679_4_gram4_run0 : Option (Grid 12) := box18679_4_gram4_run0Rows.map Grid.ofRows
private theorem box18679_4_gram4_run0_eq : (box18679_4_gram3_left.bind (run row18679Orientation.signs 16 0x2130928460846052864265328541403150214380824032409084814354324031)) = box18679_4_gram4_run0 := by decide +kernel

private theorem box18679_4_gram4_run : box18679_4_gram3_left.bind (run row18679Orientation.signs 16 0x2130928460846052864265328541403150214380824032409084814354324031) = box18679_4_gram4_run0 :=
  box18679_4_gram4_run0_eq

private def box18679_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram4_run0 0 0 3 9 (-135236266643703) false).map Grid.toRows)
private def box18679_4_gram4_left : Option (Grid 12) := box18679_4_gram4_leftRows.map Grid.ofRows
private theorem box18679_4_gram4_left_eq : splitChild? row18679Orientation.signs box18679_4_gram4_run0 0 0 3 9 (-135236266643703) false = box18679_4_gram4_left := by decide +kernel

private def box18679_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram4_run0 0 0 3 9 (-135236266643703) true).map Grid.toRows)
private def box18679_4_gram4_right : Option (Grid 12) := box18679_4_gram4_rightRows.map Grid.ofRows
private theorem box18679_4_gram4_right_eq : splitChild? row18679Orientation.signs box18679_4_gram4_run0 0 0 3 9 (-135236266643703) true = box18679_4_gram4_right := by decide +kernel

private def box18679_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram4_left.bind (run row18679Orientation.signs 20 0x9261913092b890b8b29882b692767293b0627691b291b06172309130b19876937093908391326391))).map Grid.toRows)
private def box18679_4_gram5_run0 : Option (Grid 12) := box18679_4_gram5_run0Rows.map Grid.ofRows
private theorem box18679_4_gram5_run0_eq : (box18679_4_gram4_left.bind (run row18679Orientation.signs 20 0x9261913092b890b8b29882b692767293b0627691b291b06172309130b19876937093908391326391)) = box18679_4_gram5_run0 := by decide +kernel

private theorem box18679_4_gram5_run : box18679_4_gram4_left.bind (run row18679Orientation.signs 20 0x9261913092b890b8b29882b692767293b0627691b291b06172309130b19876937093908391326391) = box18679_4_gram5_run0 :=
  box18679_4_gram5_run0_eq

def box18679_4_gram5 : Tree 12 := .close 20 0x9261913092b890b8b29882b692767293b0627691b291b06172309130b19876937093908391326391
private theorem box18679_4_gram5_checked : box18679_4_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_4_gram5_run (by decide +kernel)

private def box18679_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram4_right.bind (run row18679Orientation.signs 10 0x864282b6864282b6864282b6b265b59870939532))).map Grid.toRows)
private def box18679_4_gram6_run0 : Option (Grid 12) := box18679_4_gram6_run0Rows.map Grid.ofRows
private theorem box18679_4_gram6_run0_eq : (box18679_4_gram4_right.bind (run row18679Orientation.signs 10 0x864282b6864282b6864282b6b265b59870939532)) = box18679_4_gram6_run0 := by decide +kernel

private theorem box18679_4_gram6_run : box18679_4_gram4_right.bind (run row18679Orientation.signs 10 0x864282b6864282b6864282b6b265b59870939532) = box18679_4_gram6_run0 :=
  box18679_4_gram6_run0_eq

private def box18679_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram6_run0 0 0 3 4 (67237792777895) false).map Grid.toRows)
private def box18679_4_gram6_left : Option (Grid 12) := box18679_4_gram6_leftRows.map Grid.ofRows
private theorem box18679_4_gram6_left_eq : splitChild? row18679Orientation.signs box18679_4_gram6_run0 0 0 3 4 (67237792777895) false = box18679_4_gram6_left := by decide +kernel

private def box18679_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram6_run0 0 0 3 4 (67237792777895) true).map Grid.toRows)
private def box18679_4_gram6_right : Option (Grid 12) := box18679_4_gram6_rightRows.map Grid.ofRows
private theorem box18679_4_gram6_right_eq : splitChild? row18679Orientation.signs box18679_4_gram6_run0 0 0 3 4 (67237792777895) true = box18679_4_gram6_right := by decide +kernel

private def box18679_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram6_left.bind (run row18679Orientation.signs 17 0x906292612140213092b8b298b2659084608440839263824380436532913263413240))).map Grid.toRows)
private def box18679_4_gram7_run0 : Option (Grid 12) := box18679_4_gram7_run0Rows.map Grid.ofRows
private theorem box18679_4_gram7_run0_eq : (box18679_4_gram6_left.bind (run row18679Orientation.signs 17 0x906292612140213092b8b298b2659084608440839263824380436532913263413240)) = box18679_4_gram7_run0 := by decide +kernel

private theorem box18679_4_gram7_run : box18679_4_gram6_left.bind (run row18679Orientation.signs 17 0x906292612140213092b8b298b2659084608440839263824380436532913263413240) = box18679_4_gram7_run0 :=
  box18679_4_gram7_run0_eq

def box18679_4_gram7 : Tree 12 := .close 17 0x906292612140213092b8b298b2659084608440839263824380436532913263413240
private theorem box18679_4_gram7_checked : box18679_4_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_4_gram7_run (by decide +kernel)

private def box18679_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram6_right.bind (run row18679Orientation.signs 27 0x98429261428082b992b8b29882b69276b2657293926386426342653291326321824072403240743072302130b5987693953240313240))).map Grid.toRows)
private def box18679_4_gram8_run0 : Option (Grid 12) := box18679_4_gram8_run0Rows.map Grid.ofRows
private theorem box18679_4_gram8_run0_eq : (box18679_4_gram6_right.bind (run row18679Orientation.signs 27 0x98429261428082b992b8b29882b69276b2657293926386426342653291326321824072403240743072302130b5987693953240313240)) = box18679_4_gram8_run0 := by decide +kernel

private theorem box18679_4_gram8_run : box18679_4_gram6_right.bind (run row18679Orientation.signs 27 0x98429261428082b992b8b29882b69276b2657293926386426342653291326321824072403240743072302130b5987693953240313240) = box18679_4_gram8_run0 :=
  box18679_4_gram8_run0_eq

def box18679_4_gram8 : Tree 12 := .close 27 0x98429261428082b992b8b29882b69276b2657293926386426342653291326321824072403240743072302130b5987693953240313240
private theorem box18679_4_gram8_checked : box18679_4_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_4_gram8_run (by decide +kernel)

def box18679_4_gram6 : Tree 12 := .split 10 0x864282b6864282b6864282b6b265b59870939532 3 4 (67237792777895) box18679_4_gram7 box18679_4_gram8
private theorem box18679_4_gram6_checked : box18679_4_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_4_gram6_run box18679_4_gram6_left_eq box18679_4_gram6_right_eq box18679_4_gram7_checked box18679_4_gram8_checked

def box18679_4_gram4 : Tree 12 := .split 16 0x2130928460846052864265328541403150214380824032409084814354324031 3 9 (-135236266643703) box18679_4_gram5 box18679_4_gram6
private theorem box18679_4_gram4_checked : box18679_4_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_4_gram4_run box18679_4_gram4_left_eq box18679_4_gram4_right_eq box18679_4_gram5_checked box18679_4_gram6_checked

private def box18679_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram3_right.bind (run row18679Orientation.signs 23 0x90626052604242314031432150214280213082b992b8b29882b6b265928460848642653282403240639442314031))).map Grid.toRows)
private def box18679_4_gram9_run0 : Option (Grid 12) := box18679_4_gram9_run0Rows.map Grid.ofRows
private theorem box18679_4_gram9_run0_eq : (box18679_4_gram3_right.bind (run row18679Orientation.signs 23 0x90626052604242314031432150214280213082b992b8b29882b6b265928460848642653282403240639442314031)) = box18679_4_gram9_run0 := by decide +kernel

private theorem box18679_4_gram9_run : box18679_4_gram3_right.bind (run row18679Orientation.signs 23 0x90626052604242314031432150214280213082b992b8b29882b6b265928460848642653282403240639442314031) = box18679_4_gram9_run0 :=
  box18679_4_gram9_run0_eq

def box18679_4_gram9 : Tree 12 := .close 23 0x90626052604242314031432150214280213082b992b8b29882b6b265928460848642653282403240639442314031
private theorem box18679_4_gram9_checked : box18679_4_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_4_gram9_run (by decide +kernel)

def box18679_4_gram3 : Tree 12 := .split 0 0x0 3 4 (88705660530529) box18679_4_gram4 box18679_4_gram9
private theorem box18679_4_gram3_checked : box18679_4_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_4_gram3_run box18679_4_gram3_left_eq box18679_4_gram3_right_eq box18679_4_gram4_checked box18679_4_gram9_checked

def box18679_4_gram1 : Tree 12 := .split 5 0x43214398639790839531 3 9 (-158702531986861) box18679_4_gram2 box18679_4_gram3
private theorem box18679_4_gram1_checked : box18679_4_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_4_gram1_run box18679_4_gram1_left_eq box18679_4_gram1_right_eq box18679_4_gram2_checked box18679_4_gram3_checked

private def box18679_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram0_right.bind (run row18679Orientation.signs 1 0x8642))).map Grid.toRows)
private def box18679_4_gram10_run0 : Option (Grid 12) := box18679_4_gram10_run0Rows.map Grid.ofRows
private theorem box18679_4_gram10_run0_eq : (box18679_4_gram0_right.bind (run row18679Orientation.signs 1 0x8642)) = box18679_4_gram10_run0 := by decide +kernel

private theorem box18679_4_gram10_run : box18679_4_gram0_right.bind (run row18679Orientation.signs 1 0x8642) = box18679_4_gram10_run0 :=
  box18679_4_gram10_run0_eq

private def box18679_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram10_run0 0 0 3 4 (124692501956672) false).map Grid.toRows)
private def box18679_4_gram10_left : Option (Grid 12) := box18679_4_gram10_leftRows.map Grid.ofRows
private theorem box18679_4_gram10_left_eq : splitChild? row18679Orientation.signs box18679_4_gram10_run0 0 0 3 4 (124692501956672) false = box18679_4_gram10_left := by decide +kernel

private def box18679_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram10_run0 0 0 3 4 (124692501956672) true).map Grid.toRows)
private def box18679_4_gram10_right : Option (Grid 12) := box18679_4_gram10_rightRows.map Grid.ofRows
private theorem box18679_4_gram10_right_eq : splitChild? row18679Orientation.signs box18679_4_gram10_run0 0 0 3 4 (124692501956672) true = box18679_4_gram10_right := by decide +kernel

private def box18679_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram10_left.bind (run row18679Orientation.signs 1 0x6384))).map Grid.toRows)
private def box18679_4_gram11_run0 : Option (Grid 12) := box18679_4_gram11_run0Rows.map Grid.ofRows
private theorem box18679_4_gram11_run0_eq : (box18679_4_gram10_left.bind (run row18679Orientation.signs 1 0x6384)) = box18679_4_gram11_run0 := by decide +kernel

private theorem box18679_4_gram11_run : box18679_4_gram10_left.bind (run row18679Orientation.signs 1 0x6384) = box18679_4_gram11_run0 :=
  box18679_4_gram11_run0_eq

private def box18679_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram11_run0 0 0 3 9 (-64837470614227) false).map Grid.toRows)
private def box18679_4_gram11_left : Option (Grid 12) := box18679_4_gram11_leftRows.map Grid.ofRows
private theorem box18679_4_gram11_left_eq : splitChild? row18679Orientation.signs box18679_4_gram11_run0 0 0 3 9 (-64837470614227) false = box18679_4_gram11_left := by decide +kernel

private def box18679_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram11_run0 0 0 3 9 (-64837470614227) true).map Grid.toRows)
private def box18679_4_gram11_right : Option (Grid 12) := box18679_4_gram11_rightRows.map Grid.ofRows
private theorem box18679_4_gram11_right_eq : splitChild? row18679Orientation.signs box18679_4_gram11_run0 0 0 3 9 (-64837470614227) true = box18679_4_gram11_right := by decide +kernel

private theorem box18679_4_gram12_run : box18679_4_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_4_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_4_gram11_left

private def box18679_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram11_left 0 0 3 4 (84221221598420) false).map Grid.toRows)
private def box18679_4_gram12_left : Option (Grid 12) := box18679_4_gram12_leftRows.map Grid.ofRows
private theorem box18679_4_gram12_left_eq : splitChild? row18679Orientation.signs box18679_4_gram11_left 0 0 3 4 (84221221598420) false = box18679_4_gram12_left := by decide +kernel

private def box18679_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_4_gram11_left 0 0 3 4 (84221221598420) true).map Grid.toRows)
private def box18679_4_gram12_right : Option (Grid 12) := box18679_4_gram12_rightRows.map Grid.ofRows
private theorem box18679_4_gram12_right_eq : splitChild? row18679Orientation.signs box18679_4_gram11_left 0 0 3 4 (84221221598420) true = box18679_4_gram12_right := by decide +kernel

private def box18679_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram12_left.bind (run row18679Orientation.signs 18 0x91629142428082b992b8b29882b6b2969263632182403240213021534380324063414031))).map Grid.toRows)
private def box18679_4_gram13_run0 : Option (Grid 12) := box18679_4_gram13_run0Rows.map Grid.ofRows
private theorem box18679_4_gram13_run0_eq : (box18679_4_gram12_left.bind (run row18679Orientation.signs 18 0x91629142428082b992b8b29882b6b2969263632182403240213021534380324063414031)) = box18679_4_gram13_run0 := by decide +kernel

private theorem box18679_4_gram13_run : box18679_4_gram12_left.bind (run row18679Orientation.signs 18 0x91629142428082b992b8b29882b6b2969263632182403240213021534380324063414031) = box18679_4_gram13_run0 :=
  box18679_4_gram13_run0_eq

def box18679_4_gram13 : Tree 12 := .close 18 0x91629142428082b992b8b29882b6b2969263632182403240213021534380324063414031
private theorem box18679_4_gram13_checked : box18679_4_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box18679_4_gram13_run (by decide +kernel)

private def box18679_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram12_right.bind (run row18679Orientation.signs 20 0xb29882b6b2969264926386426342423163212130632082b6b2969284608421438642824032404031))).map Grid.toRows)
private def box18679_4_gram14_run0 : Option (Grid 12) := box18679_4_gram14_run0Rows.map Grid.ofRows
private theorem box18679_4_gram14_run0_eq : (box18679_4_gram12_right.bind (run row18679Orientation.signs 20 0xb29882b6b2969264926386426342423163212130632082b6b2969284608421438642824032404031)) = box18679_4_gram14_run0 := by decide +kernel

private theorem box18679_4_gram14_run : box18679_4_gram12_right.bind (run row18679Orientation.signs 20 0xb29882b6b2969264926386426342423163212130632082b6b2969284608421438642824032404031) = box18679_4_gram14_run0 :=
  box18679_4_gram14_run0_eq

def box18679_4_gram14 : Tree 12 := .close 20 0xb29882b6b2969264926386426342423163212130632082b6b2969284608421438642824032404031
private theorem box18679_4_gram14_checked : box18679_4_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box18679_4_gram14_run (by decide +kernel)

def box18679_4_gram12 : Tree 12 := .split 0 0x0 3 4 (84221221598420) box18679_4_gram13 box18679_4_gram14
private theorem box18679_4_gram12_checked : box18679_4_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_4_gram12_run box18679_4_gram12_left_eq box18679_4_gram12_right_eq box18679_4_gram13_checked box18679_4_gram14_checked

private def box18679_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram11_right.bind (run row18679Orientation.signs 13 0x52b3b593b293926393b2b9329532954192b8b398b29882b6b293))).map Grid.toRows)
private def box18679_4_gram15_run0 : Option (Grid 12) := box18679_4_gram15_run0Rows.map Grid.ofRows
private theorem box18679_4_gram15_run0_eq : (box18679_4_gram11_right.bind (run row18679Orientation.signs 13 0x52b3b593b293926393b2b9329532954192b8b398b29882b6b293)) = box18679_4_gram15_run0 := by decide +kernel

private theorem box18679_4_gram15_run : box18679_4_gram11_right.bind (run row18679Orientation.signs 13 0x52b3b593b293926393b2b9329532954192b8b398b29882b6b293) = box18679_4_gram15_run0 :=
  box18679_4_gram15_run0_eq

def box18679_4_gram15 : Tree 12 := .close 13 0x52b3b593b293926393b2b9329532954192b8b398b29882b6b293
private theorem box18679_4_gram15_checked : box18679_4_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_4_gram15_run (by decide +kernel)

def box18679_4_gram11 : Tree 12 := .split 1 0x6384 3 9 (-64837470614227) box18679_4_gram12 box18679_4_gram15
private theorem box18679_4_gram11_checked : box18679_4_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_4_gram11_run box18679_4_gram11_left_eq box18679_4_gram11_right_eq box18679_4_gram12_checked box18679_4_gram15_checked

private def box18679_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_4_gram10_right.bind (run row18679Orientation.signs 8 0x926492b882b6b2969284864282404231))).map Grid.toRows)
private def box18679_4_gram16_run0 : Option (Grid 12) := box18679_4_gram16_run0Rows.map Grid.ofRows
private theorem box18679_4_gram16_run0_eq : (box18679_4_gram10_right.bind (run row18679Orientation.signs 8 0x926492b882b6b2969284864282404231)) = box18679_4_gram16_run0 := by decide +kernel

private theorem box18679_4_gram16_run : box18679_4_gram10_right.bind (run row18679Orientation.signs 8 0x926492b882b6b2969284864282404231) = box18679_4_gram16_run0 :=
  box18679_4_gram16_run0_eq

def box18679_4_gram16 : Tree 12 := .close 8 0x926492b882b6b2969284864282404231
private theorem box18679_4_gram16_checked : box18679_4_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box18679_4_gram16_run (by decide +kernel)

def box18679_4_gram10 : Tree 12 := .split 1 0x8642 3 4 (124692501956672) box18679_4_gram11 box18679_4_gram16
private theorem box18679_4_gram10_checked : box18679_4_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_4_gram10_run box18679_4_gram10_left_eq box18679_4_gram10_right_eq box18679_4_gram11_checked box18679_4_gram16_checked

def box18679_4_gram0 : Tree 12 := .split 27 0x928482408231823021303210215321303210215321303210215321303210215321303210819491742153743021303210215363514380 3 9 (-111770001300544) box18679_4_gram1 box18679_4_gram10
private theorem box18679_4_gram0_checked : box18679_4_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_4_start = true :=
  Tree.checkToFrom_split_eq box18679_4_gram0_run box18679_4_gram0_left_eq box18679_4_gram0_right_eq box18679_4_gram1_checked box18679_4_gram10_checked

def box18679_4 : CoherenceTree 12 := .box box18679_4_gram0

theorem box18679_4_checked : box18679_4.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box18679_4_gram0)
    box18679_4_start_eq box18679_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
