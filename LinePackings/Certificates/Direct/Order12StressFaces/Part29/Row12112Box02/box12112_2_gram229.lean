module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram175_right.bind (run row12112Orientation.signs 10 0x3210213042103210213032102130321072302130))).map Grid.toRows)
private def box12112_2_gram229_run0 : Option (Grid 12) := box12112_2_gram229_run0Rows.map Grid.ofRows
private theorem box12112_2_gram229_run0_eq : (box12112_2_gram175_right.bind (run row12112Orientation.signs 10 0x3210213042103210213032102130321072302130)) = box12112_2_gram229_run0 := by decide +kernel

private theorem box12112_2_gram229_run : box12112_2_gram175_right.bind (run row12112Orientation.signs 10 0x3210213042103210213032102130321072302130) = box12112_2_gram229_run0 :=
  box12112_2_gram229_run0_eq

private def box12112_2_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram229_run0 0 0 3 6 (-38214195395586) false).map Grid.toRows)
private def box12112_2_gram229_left : Option (Grid 12) := box12112_2_gram229_leftRows.map Grid.ofRows
private theorem box12112_2_gram229_left_eq : splitChild? row12112Orientation.signs box12112_2_gram229_run0 0 0 3 6 (-38214195395586) false = box12112_2_gram229_left := by decide +kernel

private def box12112_2_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram229_run0 0 0 3 6 (-38214195395586) true).map Grid.toRows)
private def box12112_2_gram229_right : Option (Grid 12) := box12112_2_gram229_rightRows.map Grid.ofRows
private theorem box12112_2_gram229_right_eq : splitChild? row12112Orientation.signs box12112_2_gram229_run0 0 0 3 6 (-38214195395586) true = box12112_2_gram229_right := by decide +kernel

private def box12112_2_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram229_left.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_2_gram230_run0 : Option (Grid 12) := box12112_2_gram230_run0Rows.map Grid.ofRows
private theorem box12112_2_gram230_run0_eq : (box12112_2_gram229_left.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_2_gram230_run0 := by decide +kernel

private theorem box12112_2_gram230_run : box12112_2_gram229_left.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_2_gram230_run0 :=
  box12112_2_gram230_run0_eq

private def box12112_2_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram230_run0 0 0 2 8 (-62096059921958) false).map Grid.toRows)
private def box12112_2_gram230_left : Option (Grid 12) := box12112_2_gram230_leftRows.map Grid.ofRows
private theorem box12112_2_gram230_left_eq : splitChild? row12112Orientation.signs box12112_2_gram230_run0 0 0 2 8 (-62096059921958) false = box12112_2_gram230_left := by decide +kernel

private def box12112_2_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram230_run0 0 0 2 8 (-62096059921958) true).map Grid.toRows)
private def box12112_2_gram230_right : Option (Grid 12) := box12112_2_gram230_rightRows.map Grid.ofRows
private theorem box12112_2_gram230_right_eq : splitChild? row12112Orientation.signs box12112_2_gram230_run0 0 0 2 8 (-62096059921958) true = box12112_2_gram230_right := by decide +kernel

private def box12112_2_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram230_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_2_gram231_run0 : Option (Grid 12) := box12112_2_gram231_run0Rows.map Grid.ofRows
private theorem box12112_2_gram231_run0_eq : (box12112_2_gram230_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_2_gram231_run0 := by decide +kernel

private theorem box12112_2_gram231_run : box12112_2_gram230_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_2_gram231_run0 :=
  box12112_2_gram231_run0_eq

private def box12112_2_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram231_run0 0 0 3 6 (-62450335489664) false).map Grid.toRows)
private def box12112_2_gram231_left : Option (Grid 12) := box12112_2_gram231_leftRows.map Grid.ofRows
private theorem box12112_2_gram231_left_eq : splitChild? row12112Orientation.signs box12112_2_gram231_run0 0 0 3 6 (-62450335489664) false = box12112_2_gram231_left := by decide +kernel

private def box12112_2_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram231_run0 0 0 3 6 (-62450335489664) true).map Grid.toRows)
private def box12112_2_gram231_right : Option (Grid 12) := box12112_2_gram231_rightRows.map Grid.ofRows
private theorem box12112_2_gram231_right_eq : splitChild? row12112Orientation.signs box12112_2_gram231_run0 0 0 3 6 (-62450335489664) true = box12112_2_gram231_right := by decide +kernel

private def box12112_2_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram231_left.bind (run row12112Orientation.signs 12 0x986595826582956286526598829692858673956286326532))).map Grid.toRows)
private def box12112_2_gram232_run0 : Option (Grid 12) := box12112_2_gram232_run0Rows.map Grid.ofRows
private theorem box12112_2_gram232_run0_eq : (box12112_2_gram231_left.bind (run row12112Orientation.signs 12 0x986595826582956286526598829692858673956286326532)) = box12112_2_gram232_run0 := by decide +kernel

private theorem box12112_2_gram232_run : box12112_2_gram231_left.bind (run row12112Orientation.signs 12 0x986595826582956286526598829692858673956286326532) = box12112_2_gram232_run0 :=
  box12112_2_gram232_run0_eq

def box12112_2_gram232 : Tree 12 := .close 12 0x986595826582956286526598829692858673956286326532
private theorem box12112_2_gram232_checked : box12112_2_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram232_run (by decide +kernel)

private def box12112_2_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram231_right.bind (run row12112Orientation.signs 7 0x9562703272639062613260326130))).map Grid.toRows)
private def box12112_2_gram233_run0 : Option (Grid 12) := box12112_2_gram233_run0Rows.map Grid.ofRows
private theorem box12112_2_gram233_run0_eq : (box12112_2_gram231_right.bind (run row12112Orientation.signs 7 0x9562703272639062613260326130)) = box12112_2_gram233_run0 := by decide +kernel

private theorem box12112_2_gram233_run : box12112_2_gram231_right.bind (run row12112Orientation.signs 7 0x9562703272639062613260326130) = box12112_2_gram233_run0 :=
  box12112_2_gram233_run0_eq

private def box12112_2_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram233_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram233_left : Option (Grid 12) := box12112_2_gram233_leftRows.map Grid.ofRows
private theorem box12112_2_gram233_left_eq : splitChild? row12112Orientation.signs box12112_2_gram233_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram233_left := by decide +kernel

private def box12112_2_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram233_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram233_right : Option (Grid 12) := box12112_2_gram233_rightRows.map Grid.ofRows
private theorem box12112_2_gram233_right_eq : splitChild? row12112Orientation.signs box12112_2_gram233_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram233_right := by decide +kernel

private def box12112_2_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram233_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_2_gram234_run0 : Option (Grid 12) := box12112_2_gram234_run0Rows.map Grid.ofRows
private theorem box12112_2_gram234_run0_eq : (box12112_2_gram233_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_2_gram234_run0 := by decide +kernel

private theorem box12112_2_gram234_run : box12112_2_gram233_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_2_gram234_run0 :=
  box12112_2_gram234_run0_eq

def box12112_2_gram234 : Tree 12 := .close 3 0x829692858632
private theorem box12112_2_gram234_checked : box12112_2_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram233_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram234_run (by decide +kernel)

private def box12112_2_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram233_right.bind (run row12112Orientation.signs 29 0x81646483849184618690648061989182908290628690928690629271869092869071869086526532703290719021728371835382918281328032))).map Grid.toRows)
private def box12112_2_gram235_run0 : Option (Grid 12) := box12112_2_gram235_run0Rows.map Grid.ofRows
private theorem box12112_2_gram235_run0_eq : (box12112_2_gram233_right.bind (run row12112Orientation.signs 29 0x81646483849184618690648061989182908290628690928690629271869092869071869086526532703290719021728371835382918281328032)) = box12112_2_gram235_run0 := by decide +kernel

private theorem box12112_2_gram235_run : box12112_2_gram233_right.bind (run row12112Orientation.signs 29 0x81646483849184618690648061989182908290628690928690629271869092869071869086526532703290719021728371835382918281328032) = box12112_2_gram235_run0 :=
  box12112_2_gram235_run0_eq

def box12112_2_gram235 : Tree 12 := .close 29 0x81646483849184618690648061989182908290628690928690629271869092869071869086526532703290719021728371835382918281328032
private theorem box12112_2_gram235_checked : box12112_2_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram233_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram235_run (by decide +kernel)

def box12112_2_gram233 : Tree 12 := .split 7 0x9562703272639062613260326130 2 8 (-85803722768117) box12112_2_gram234 box12112_2_gram235
private theorem box12112_2_gram233_checked : box12112_2_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram231_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram233_run box12112_2_gram233_left_eq box12112_2_gram233_right_eq box12112_2_gram234_checked box12112_2_gram235_checked

def box12112_2_gram231 : Tree 12 := .split 3 0x927172838632 3 6 (-62450335489664) box12112_2_gram232 box12112_2_gram233
private theorem box12112_2_gram231_checked : box12112_2_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram230_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram231_run box12112_2_gram231_left_eq box12112_2_gram231_right_eq box12112_2_gram232_checked box12112_2_gram233_checked

private def box12112_2_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram230_right.bind (run row12112Orientation.signs 10 0x4320439842859375957175218421428572838132))).map Grid.toRows)
private def box12112_2_gram236_run0 : Option (Grid 12) := box12112_2_gram236_run0Rows.map Grid.ofRows
private theorem box12112_2_gram236_run0_eq : (box12112_2_gram230_right.bind (run row12112Orientation.signs 10 0x4320439842859375957175218421428572838132)) = box12112_2_gram236_run0 := by decide +kernel

private theorem box12112_2_gram236_run : box12112_2_gram230_right.bind (run row12112Orientation.signs 10 0x4320439842859375957175218421428572838132) = box12112_2_gram236_run0 :=
  box12112_2_gram236_run0_eq

def box12112_2_gram236 : Tree 12 := .close 10 0x4320439842859375957175218421428572838132
private theorem box12112_2_gram236_checked : box12112_2_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram236_run (by decide +kernel)

def box12112_2_gram230 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-62096059921958) box12112_2_gram231 box12112_2_gram236
private theorem box12112_2_gram230_checked : box12112_2_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram229_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram230_run box12112_2_gram230_left_eq box12112_2_gram230_right_eq box12112_2_gram231_checked box12112_2_gram236_checked

private def box12112_2_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram229_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_2_gram237_run0 : Option (Grid 12) := box12112_2_gram237_run0Rows.map Grid.ofRows
private theorem box12112_2_gram237_run0_eq : (box12112_2_gram229_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_2_gram237_run0 := by decide +kernel

private theorem box12112_2_gram237_run : box12112_2_gram229_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_2_gram237_run0 :=
  box12112_2_gram237_run0_eq

private def box12112_2_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram237_run0 0 0 2 8 (-62096059921958) false).map Grid.toRows)
private def box12112_2_gram237_left : Option (Grid 12) := box12112_2_gram237_leftRows.map Grid.ofRows
private theorem box12112_2_gram237_left_eq : splitChild? row12112Orientation.signs box12112_2_gram237_run0 0 0 2 8 (-62096059921958) false = box12112_2_gram237_left := by decide +kernel

private def box12112_2_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram237_run0 0 0 2 8 (-62096059921958) true).map Grid.toRows)
private def box12112_2_gram237_right : Option (Grid 12) := box12112_2_gram237_rightRows.map Grid.ofRows
private theorem box12112_2_gram237_right_eq : splitChild? row12112Orientation.signs box12112_2_gram237_run0 0 0 2 8 (-62096059921958) true = box12112_2_gram237_right := by decide +kernel

private def box12112_2_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram237_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_2_gram238_run0 : Option (Grid 12) := box12112_2_gram238_run0Rows.map Grid.ofRows
private theorem box12112_2_gram238_run0_eq : (box12112_2_gram237_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_2_gram238_run0 := by decide +kernel

private theorem box12112_2_gram238_run : box12112_2_gram237_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_2_gram238_run0 :=
  box12112_2_gram238_run0_eq

private def box12112_2_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram238_run0 0 0 3 6 (-13978055301508) false).map Grid.toRows)
private def box12112_2_gram238_left : Option (Grid 12) := box12112_2_gram238_leftRows.map Grid.ofRows
private theorem box12112_2_gram238_left_eq : splitChild? row12112Orientation.signs box12112_2_gram238_run0 0 0 3 6 (-13978055301508) false = box12112_2_gram238_left := by decide +kernel

private def box12112_2_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram238_run0 0 0 3 6 (-13978055301508) true).map Grid.toRows)
private def box12112_2_gram238_right : Option (Grid 12) := box12112_2_gram238_rightRows.map Grid.ofRows
private theorem box12112_2_gram238_right_eq : splitChild? row12112Orientation.signs box12112_2_gram238_run0 0 0 3 6 (-13978055301508) true = box12112_2_gram238_right := by decide +kernel

private def box12112_2_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram238_left.bind (run row12112Orientation.signs 3 0x936260326130))).map Grid.toRows)
private def box12112_2_gram239_run0 : Option (Grid 12) := box12112_2_gram239_run0Rows.map Grid.ofRows
private theorem box12112_2_gram239_run0_eq : (box12112_2_gram238_left.bind (run row12112Orientation.signs 3 0x936260326130)) = box12112_2_gram239_run0 := by decide +kernel

private theorem box12112_2_gram239_run : box12112_2_gram238_left.bind (run row12112Orientation.signs 3 0x936260326130) = box12112_2_gram239_run0 :=
  box12112_2_gram239_run0_eq

private def box12112_2_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram239_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram239_left : Option (Grid 12) := box12112_2_gram239_leftRows.map Grid.ofRows
private theorem box12112_2_gram239_left_eq : splitChild? row12112Orientation.signs box12112_2_gram239_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram239_left := by decide +kernel

private def box12112_2_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram239_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram239_right : Option (Grid 12) := box12112_2_gram239_rightRows.map Grid.ofRows
private theorem box12112_2_gram239_right_eq : splitChild? row12112Orientation.signs box12112_2_gram239_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram239_right := by decide +kernel

private def box12112_2_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram239_left.bind (run row12112Orientation.signs 10 0x9071902186927032927176837283918386328132))).map Grid.toRows)
private def box12112_2_gram240_run0 : Option (Grid 12) := box12112_2_gram240_run0Rows.map Grid.ofRows
private theorem box12112_2_gram240_run0_eq : (box12112_2_gram239_left.bind (run row12112Orientation.signs 10 0x9071902186927032927176837283918386328132)) = box12112_2_gram240_run0 := by decide +kernel

private theorem box12112_2_gram240_run : box12112_2_gram239_left.bind (run row12112Orientation.signs 10 0x9071902186927032927176837283918386328132) = box12112_2_gram240_run0 :=
  box12112_2_gram240_run0_eq

private def box12112_2_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram240_run0 0 0 3 6 (-26096125348547) false).map Grid.toRows)
private def box12112_2_gram240_left : Option (Grid 12) := box12112_2_gram240_leftRows.map Grid.ofRows
private theorem box12112_2_gram240_left_eq : splitChild? row12112Orientation.signs box12112_2_gram240_run0 0 0 3 6 (-26096125348547) false = box12112_2_gram240_left := by decide +kernel

private def box12112_2_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram240_run0 0 0 3 6 (-26096125348547) true).map Grid.toRows)
private def box12112_2_gram240_right : Option (Grid 12) := box12112_2_gram240_rightRows.map Grid.ofRows
private theorem box12112_2_gram240_right_eq : splitChild? row12112Orientation.signs box12112_2_gram240_run0 0 0 3 6 (-26096125348547) true = box12112_2_gram240_right := by decide +kernel

private def box12112_2_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram240_left.bind (run row12112Orientation.signs 7 0x9862863286908296906286326032))).map Grid.toRows)
private def box12112_2_gram241_run0 : Option (Grid 12) := box12112_2_gram241_run0Rows.map Grid.ofRows
private theorem box12112_2_gram241_run0_eq : (box12112_2_gram240_left.bind (run row12112Orientation.signs 7 0x9862863286908296906286326032)) = box12112_2_gram241_run0 := by decide +kernel

private theorem box12112_2_gram241_run : box12112_2_gram240_left.bind (run row12112Orientation.signs 7 0x9862863286908296906286326032) = box12112_2_gram241_run0 :=
  box12112_2_gram241_run0_eq

def box12112_2_gram241 : Tree 12 := .close 7 0x9862863286908296906286326032
private theorem box12112_2_gram241_checked : box12112_2_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram241_run (by decide +kernel)

private def box12112_2_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram240_right.bind (run row12112Orientation.signs 22 0x6098809690829052863250329071869082969286806370639582927190718690768391839063706393626032))).map Grid.toRows)
private def box12112_2_gram242_run0 : Option (Grid 12) := box12112_2_gram242_run0Rows.map Grid.ofRows
private theorem box12112_2_gram242_run0_eq : (box12112_2_gram240_right.bind (run row12112Orientation.signs 22 0x6098809690829052863250329071869082969286806370639582927190718690768391839063706393626032)) = box12112_2_gram242_run0 := by decide +kernel

private theorem box12112_2_gram242_run : box12112_2_gram240_right.bind (run row12112Orientation.signs 22 0x6098809690829052863250329071869082969286806370639582927190718690768391839063706393626032) = box12112_2_gram242_run0 :=
  box12112_2_gram242_run0_eq

def box12112_2_gram242 : Tree 12 := .close 22 0x6098809690829052863250329071869082969286806370639582927190718690768391839063706393626032
private theorem box12112_2_gram242_checked : box12112_2_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram240_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram242_run (by decide +kernel)

def box12112_2_gram240 : Tree 12 := .split 10 0x9071902186927032927176837283918386328132 3 6 (-26096125348547) box12112_2_gram241 box12112_2_gram242
private theorem box12112_2_gram240_checked : box12112_2_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram239_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram240_run box12112_2_gram240_left_eq box12112_2_gram240_right_eq box12112_2_gram241_checked box12112_2_gram242_checked

private def box12112_2_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram239_right.bind (run row12112Orientation.signs 10 0x6321619464808063863286526532538291828132))).map Grid.toRows)
private def box12112_2_gram243_run0 : Option (Grid 12) := box12112_2_gram243_run0Rows.map Grid.ofRows
private theorem box12112_2_gram243_run0_eq : (box12112_2_gram239_right.bind (run row12112Orientation.signs 10 0x6321619464808063863286526532538291828132)) = box12112_2_gram243_run0 := by decide +kernel

private theorem box12112_2_gram243_run : box12112_2_gram239_right.bind (run row12112Orientation.signs 10 0x6321619464808063863286526532538291828132) = box12112_2_gram243_run0 :=
  box12112_2_gram243_run0_eq

def box12112_2_gram243 : Tree 12 := .close 10 0x6321619464808063863286526532538291828132
private theorem box12112_2_gram243_checked : box12112_2_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram239_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram243_run (by decide +kernel)

def box12112_2_gram239 : Tree 12 := .split 3 0x936260326130 2 8 (-85803722768117) box12112_2_gram240 box12112_2_gram243
private theorem box12112_2_gram239_checked : box12112_2_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram238_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram239_run box12112_2_gram239_left_eq box12112_2_gram239_right_eq box12112_2_gram240_checked box12112_2_gram243_checked

private def box12112_2_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram238_right.bind (run row12112Orientation.signs 5 0x93628652653260326130))).map Grid.toRows)
private def box12112_2_gram244_run0 : Option (Grid 12) := box12112_2_gram244_run0Rows.map Grid.ofRows
private theorem box12112_2_gram244_run0_eq : (box12112_2_gram238_right.bind (run row12112Orientation.signs 5 0x93628652653260326130)) = box12112_2_gram244_run0 := by decide +kernel

private theorem box12112_2_gram244_run : box12112_2_gram238_right.bind (run row12112Orientation.signs 5 0x93628652653260326130) = box12112_2_gram244_run0 :=
  box12112_2_gram244_run0_eq

private def box12112_2_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram244_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram244_left : Option (Grid 12) := box12112_2_gram244_leftRows.map Grid.ofRows
private theorem box12112_2_gram244_left_eq : splitChild? row12112Orientation.signs box12112_2_gram244_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram244_left := by decide +kernel

private def box12112_2_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram244_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram244_right : Option (Grid 12) := box12112_2_gram244_rightRows.map Grid.ofRows
private theorem box12112_2_gram244_right_eq : splitChild? row12112Orientation.signs box12112_2_gram244_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram244_right := by decide +kernel

private def box12112_2_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram244_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132))).map Grid.toRows)
private def box12112_2_gram245_run0 : Option (Grid 12) := box12112_2_gram245_run0Rows.map Grid.ofRows
private theorem box12112_2_gram245_run0_eq : (box12112_2_gram244_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132)) = box12112_2_gram245_run0 := by decide +kernel

private theorem box12112_2_gram245_run : box12112_2_gram244_left.bind (run row12112Orientation.signs 10 0x9071703272857521902176837283918386328132) = box12112_2_gram245_run0 :=
  box12112_2_gram245_run0_eq

private def box12112_2_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram245_run0 0 0 3 6 (-1859985254469) false).map Grid.toRows)
private def box12112_2_gram245_left : Option (Grid 12) := box12112_2_gram245_leftRows.map Grid.ofRows
private theorem box12112_2_gram245_left_eq : splitChild? row12112Orientation.signs box12112_2_gram245_run0 0 0 3 6 (-1859985254469) false = box12112_2_gram245_left := by decide +kernel

private def box12112_2_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram245_run0 0 0 3 6 (-1859985254469) true).map Grid.toRows)
private def box12112_2_gram245_right : Option (Grid 12) := box12112_2_gram245_rightRows.map Grid.ofRows
private theorem box12112_2_gram245_right_eq : splitChild? row12112Orientation.signs box12112_2_gram245_run0 0 0 3 6 (-1859985254469) true = box12112_2_gram245_right := by decide +kernel

private def box12112_2_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram245_left.bind (run row12112Orientation.signs 10 0x6321619464808063869080638690906393626032))).map Grid.toRows)
private def box12112_2_gram246_run0 : Option (Grid 12) := box12112_2_gram246_run0Rows.map Grid.ofRows
private theorem box12112_2_gram246_run0_eq : (box12112_2_gram245_left.bind (run row12112Orientation.signs 10 0x6321619464808063869080638690906393626032)) = box12112_2_gram246_run0 := by decide +kernel

private theorem box12112_2_gram246_run : box12112_2_gram245_left.bind (run row12112Orientation.signs 10 0x6321619464808063869080638690906393626032) = box12112_2_gram246_run0 :=
  box12112_2_gram246_run0_eq

def box12112_2_gram246 : Tree 12 := .close 10 0x6321619464808063869080638690906393626032
private theorem box12112_2_gram246_checked : box12112_2_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram245_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram246_run (by decide +kernel)

private def box12112_2_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram245_right.bind (run row12112Orientation.signs 32 0x71b6b1a5a19476b376837183b56381635163b372b17291626532613232616321869053866194b26372638063658286906480b376768380639071869080637063b16290718690768391839063706393626032))).map Grid.toRows)
private def box12112_2_gram247_run0 : Option (Grid 12) := box12112_2_gram247_run0Rows.map Grid.ofRows
private theorem box12112_2_gram247_run0_eq : (box12112_2_gram245_right.bind (run row12112Orientation.signs 32 0x71b6b1a5a19476b376837183b56381635163b372b17291626532613232616321869053866194b26372638063658286906480b376768380639071869080637063b16290718690768391839063706393626032)) = box12112_2_gram247_run0 := by decide +kernel

private def box12112_2_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram247_run0.bind (run row12112Orientation.signs 9 0x71b6b1a5a19476b376837183b56381635163))).map Grid.toRows)
private def box12112_2_gram247_run32 : Option (Grid 12) := box12112_2_gram247_run32Rows.map Grid.ofRows
private theorem box12112_2_gram247_run32_eq : (box12112_2_gram247_run0.bind (run row12112Orientation.signs 9 0x71b6b1a5a19476b376837183b56381635163)) = box12112_2_gram247_run32 := by decide +kernel

private theorem box12112_2_gram247_run : box12112_2_gram245_right.bind (run row12112Orientation.signs 41 0x71b6b1a5a19476b376837183b56381635163b372b17291626532613232616321869053866194b26372638063658286906480b376768380639071869080637063b16290718690768391839063706393626032) = box12112_2_gram247_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x71b6b1a5a19476b376837183b56381635163b372b17291626532613232616321869053866194b26372638063658286906480b376768380639071869080637063b16290718690768391839063706393626032 box12112_2_gram247_run0_eq (box12112_2_gram247_run32_eq)

def box12112_2_gram247 : Tree 12 := .close 41 0x71b6b1a5a19476b376837183b56381635163b372b17291626532613232616321869053866194b26372638063658286906480b376768380639071869080637063b16290718690768391839063706393626032
private theorem box12112_2_gram247_checked : box12112_2_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram245_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram247_run (by decide +kernel)

def box12112_2_gram245 : Tree 12 := .split 10 0x9071703272857521902176837283918386328132 3 6 (-1859985254469) box12112_2_gram246 box12112_2_gram247
private theorem box12112_2_gram245_checked : box12112_2_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram245_run box12112_2_gram245_left_eq box12112_2_gram245_right_eq box12112_2_gram246_checked box12112_2_gram247_checked

private def box12112_2_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram244_right.bind (run row12112Orientation.signs 8 0x32616194648080638632918286528132))).map Grid.toRows)
private def box12112_2_gram248_run0 : Option (Grid 12) := box12112_2_gram248_run0Rows.map Grid.ofRows
private theorem box12112_2_gram248_run0_eq : (box12112_2_gram244_right.bind (run row12112Orientation.signs 8 0x32616194648080638632918286528132)) = box12112_2_gram248_run0 := by decide +kernel

private theorem box12112_2_gram248_run : box12112_2_gram244_right.bind (run row12112Orientation.signs 8 0x32616194648080638632918286528132) = box12112_2_gram248_run0 :=
  box12112_2_gram248_run0_eq

def box12112_2_gram248 : Tree 12 := .close 8 0x32616194648080638632918286528132
private theorem box12112_2_gram248_checked : box12112_2_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram244_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram248_run (by decide +kernel)

def box12112_2_gram244 : Tree 12 := .split 5 0x93628652653260326130 2 8 (-85803722768117) box12112_2_gram245 box12112_2_gram248
private theorem box12112_2_gram244_checked : box12112_2_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram238_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram244_run box12112_2_gram244_left_eq box12112_2_gram244_right_eq box12112_2_gram245_checked box12112_2_gram248_checked

def box12112_2_gram238 : Tree 12 := .split 2 0x92717283 3 6 (-13978055301508) box12112_2_gram239 box12112_2_gram244
private theorem box12112_2_gram238_checked : box12112_2_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram237_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram238_run box12112_2_gram238_left_eq box12112_2_gram238_right_eq box12112_2_gram239_checked box12112_2_gram244_checked

private def box12112_2_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram237_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132))).map Grid.toRows)
private def box12112_2_gram249_run0 : Option (Grid 12) := box12112_2_gram249_run0Rows.map Grid.ofRows
private theorem box12112_2_gram249_run0_eq : (box12112_2_gram237_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132)) = box12112_2_gram249_run0 := by decide +kernel

private theorem box12112_2_gram249_run : box12112_2_gram237_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132) = box12112_2_gram249_run0 :=
  box12112_2_gram249_run0_eq

def box12112_2_gram249 : Tree 12 := .close 11 0x43204398428593629271842192864285728386528132
private theorem box12112_2_gram249_checked : box12112_2_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram237_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram249_run (by decide +kernel)

def box12112_2_gram237 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-62096059921958) box12112_2_gram238 box12112_2_gram249
private theorem box12112_2_gram237_checked : box12112_2_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram229_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram237_run box12112_2_gram237_left_eq box12112_2_gram237_right_eq box12112_2_gram238_checked box12112_2_gram249_checked

def box12112_2_gram229 : Tree 12 := .split 10 0x3210213042103210213032102130321072302130 3 6 (-38214195395586) box12112_2_gram230 box12112_2_gram237
theorem box12112_2_gram229_checked : box12112_2_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram229_run box12112_2_gram229_left_eq box12112_2_gram229_right_eq box12112_2_gram230_checked box12112_2_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
