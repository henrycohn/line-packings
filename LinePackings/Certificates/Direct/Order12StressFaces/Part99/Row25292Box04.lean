module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box25292_4_start : Option (Grid 12) := box25292_4_startRows.map Grid.ofRows
private theorem box25292_4_start_eq : (some (angleStart row25292Pattern row25292Cuts (205265626766245, 205635062673177))) = box25292_4_start := by decide +kernel

private def box25292_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_start.bind (run row25292Orientation.signs 12 0x927442808261213032105493807398539043327187612160))).map Grid.toRows)
private def box25292_4_gram0_run0 : Option (Grid 12) := box25292_4_gram0_run0Rows.map Grid.ofRows
private theorem box25292_4_gram0_run0_eq : (box25292_4_start.bind (run row25292Orientation.signs 12 0x927442808261213032105493807398539043327187612160)) = box25292_4_gram0_run0 := by decide +kernel

private theorem box25292_4_gram0_run : box25292_4_start.bind (run row25292Orientation.signs 12 0x927442808261213032105493807398539043327187612160) = box25292_4_gram0_run0 :=
  box25292_4_gram0_run0_eq

private def box25292_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram0_run0 0 0 0 9 (-59574899602768) false).map Grid.toRows)
private def box25292_4_gram0_left : Option (Grid 12) := box25292_4_gram0_leftRows.map Grid.ofRows
private theorem box25292_4_gram0_left_eq : splitChild? row25292Orientation.signs box25292_4_gram0_run0 0 0 0 9 (-59574899602768) false = box25292_4_gram0_left := by decide +kernel

private def box25292_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram0_run0 0 0 0 9 (-59574899602768) true).map Grid.toRows)
private def box25292_4_gram0_right : Option (Grid 12) := box25292_4_gram0_rightRows.map Grid.ofRows
private theorem box25292_4_gram0_right_eq : splitChild? row25292Orientation.signs box25292_4_gram0_run0 0 0 0 9 (-59574899602768) true = box25292_4_gram0_right := by decide +kernel

private def box25292_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram0_left.bind (run row25292Orientation.signs 19 0x9640607498646082762121809640826121808261218082612180826192312180924091403210))).map Grid.toRows)
private def box25292_4_gram1_run0 : Option (Grid 12) := box25292_4_gram1_run0Rows.map Grid.ofRows
private theorem box25292_4_gram1_run0_eq : (box25292_4_gram0_left.bind (run row25292Orientation.signs 19 0x9640607498646082762121809640826121808261218082612180826192312180924091403210)) = box25292_4_gram1_run0 := by decide +kernel

private theorem box25292_4_gram1_run : box25292_4_gram0_left.bind (run row25292Orientation.signs 19 0x9640607498646082762121809640826121808261218082612180826192312180924091403210) = box25292_4_gram1_run0 :=
  box25292_4_gram1_run0_eq

private def box25292_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram1_run0 0 0 0 9 (-102489451123614) false).map Grid.toRows)
private def box25292_4_gram1_left : Option (Grid 12) := box25292_4_gram1_leftRows.map Grid.ofRows
private theorem box25292_4_gram1_left_eq : splitChild? row25292Orientation.signs box25292_4_gram1_run0 0 0 0 9 (-102489451123614) false = box25292_4_gram1_left := by decide +kernel

private def box25292_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram1_run0 0 0 0 9 (-102489451123614) true).map Grid.toRows)
private def box25292_4_gram1_right : Option (Grid 12) := box25292_4_gram1_rightRows.map Grid.ofRows
private theorem box25292_4_gram1_right_eq : splitChild? row25292Orientation.signs box25292_4_gram1_run0 0 0 0 9 (-102489451123614) true = box25292_4_gram1_right := by decide +kernel

private def box25292_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram1_left.bind (run row25292Orientation.signs 2 0x90629640))).map Grid.toRows)
private def box25292_4_gram2_run0 : Option (Grid 12) := box25292_4_gram2_run0Rows.map Grid.ofRows
private theorem box25292_4_gram2_run0_eq : (box25292_4_gram1_left.bind (run row25292Orientation.signs 2 0x90629640)) = box25292_4_gram2_run0 := by decide +kernel

private theorem box25292_4_gram2_run : box25292_4_gram1_left.bind (run row25292Orientation.signs 2 0x90629640) = box25292_4_gram2_run0 :=
  box25292_4_gram2_run0_eq

def box25292_4_gram2 : Tree 12 := .close 2 0x90629640
private theorem box25292_4_gram2_checked : box25292_4_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box25292_4_gram2_run (by decide +kernel)

private def box25292_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram1_right.bind (run row25292Orientation.signs 32 0x4276607474838721762121806174809374838073704332718261872176212180982061747483807382618721762121806174748380738261872176219280218061747483807382618721762121806174748380738261872176212180617474838073876182617621218061948073876182612180964061946074826176212180964060747483807387618261762161949140918098409340))).map Grid.toRows)
private def box25292_4_gram3_run0 : Option (Grid 12) := box25292_4_gram3_run0Rows.map Grid.ofRows
private theorem box25292_4_gram3_run0_eq : (box25292_4_gram1_right.bind (run row25292Orientation.signs 32 0x4276607474838721762121806174809374838073704332718261872176212180982061747483807382618721762121806174748380738261872176219280218061747483807382618721762121806174748380738261872176212180617474838073876182617621218061948073876182612180964061946074826176212180964060747483807387618261762161949140918098409340)) = box25292_4_gram3_run0 := by decide +kernel

private def box25292_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram3_run0.bind (run row25292Orientation.signs 32 0x42766074748387217621218061748093748380737043327182618721762121809820617474838073826187217621218061747483807382618721762192802180617474838073826187217621218061747483807382618721))).map Grid.toRows)
private def box25292_4_gram3_run32 : Option (Grid 12) := box25292_4_gram3_run32Rows.map Grid.ofRows
private theorem box25292_4_gram3_run32_eq : (box25292_4_gram3_run0.bind (run row25292Orientation.signs 32 0x42766074748387217621218061748093748380737043327182618721762121809820617474838073826187217621218061747483807382618721762192802180617474838073826187217621218061747483807382618721)) = box25292_4_gram3_run32 := by decide +kernel

private def box25292_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram3_run32.bind (run row25292Orientation.signs 12 0x427660747483872176212180617480937483807370433271))).map Grid.toRows)
private def box25292_4_gram3_run64 : Option (Grid 12) := box25292_4_gram3_run64Rows.map Grid.ofRows
private theorem box25292_4_gram3_run64_eq : (box25292_4_gram3_run32.bind (run row25292Orientation.signs 12 0x427660747483872176212180617480937483807370433271)) = box25292_4_gram3_run64 := by decide +kernel

private theorem box25292_4_gram3_run : box25292_4_gram1_right.bind (run row25292Orientation.signs 76 0x4276607474838721762121806174809374838073704332718261872176212180982061747483807382618721762121806174748380738261872176219280218061747483807382618721762121806174748380738261872176212180617474838073876182617621218061948073876182612180964061946074826176212180964060747483807387618261762161949140918098409340) = box25292_4_gram3_run64 :=
  run_from_eq row25292Orientation.signs 32 44 0x4276607474838721762121806174809374838073704332718261872176212180982061747483807382618721762121806174748380738261872176219280218061747483807382618721762121806174748380738261872176212180617474838073876182617621218061948073876182612180964061946074826176212180964060747483807387618261762161949140918098409340 box25292_4_gram3_run0_eq (run_from_eq row25292Orientation.signs 32 12 0x42766074748387217621218061748093748380737043327182618721762121809820617474838073826187217621218061747483807382618721762192802180617474838073826187217621218061747483807382618721 box25292_4_gram3_run32_eq (box25292_4_gram3_run64_eq))

private def box25292_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram3_run64 0 0 2 4 (-97406591954138) false).map Grid.toRows)
private def box25292_4_gram3_left : Option (Grid 12) := box25292_4_gram3_leftRows.map Grid.ofRows
private theorem box25292_4_gram3_left_eq : splitChild? row25292Orientation.signs box25292_4_gram3_run64 0 0 2 4 (-97406591954138) false = box25292_4_gram3_left := by decide +kernel

private def box25292_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram3_run64 0 0 2 4 (-97406591954138) true).map Grid.toRows)
private def box25292_4_gram3_right : Option (Grid 12) := box25292_4_gram3_rightRows.map Grid.ofRows
private theorem box25292_4_gram3_right_eq : splitChild? row25292Orientation.signs box25292_4_gram3_run64 0 0 2 4 (-97406591954138) true = box25292_4_gram3_right := by decide +kernel

private def box25292_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram3_left.bind (run row25292Orientation.signs 15 0x329093403240923093203210427690629642604276219280964032402140))).map Grid.toRows)
private def box25292_4_gram4_run0 : Option (Grid 12) := box25292_4_gram4_run0Rows.map Grid.ofRows
private theorem box25292_4_gram4_run0_eq : (box25292_4_gram3_left.bind (run row25292Orientation.signs 15 0x329093403240923093203210427690629642604276219280964032402140)) = box25292_4_gram4_run0 := by decide +kernel

private theorem box25292_4_gram4_run : box25292_4_gram3_left.bind (run row25292Orientation.signs 15 0x329093403240923093203210427690629642604276219280964032402140) = box25292_4_gram4_run0 :=
  box25292_4_gram4_run0_eq

def box25292_4_gram4 : Tree 12 := .close 15 0x329093403240923093203210427690629642604276219280964032402140
private theorem box25292_4_gram4_checked : box25292_4_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box25292_4_gram4_run (by decide +kernel)

private def box25292_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram3_right.bind (run row25292Orientation.signs 1 0x8240))).map Grid.toRows)
private def box25292_4_gram5_run0 : Option (Grid 12) := box25292_4_gram5_run0Rows.map Grid.ofRows
private theorem box25292_4_gram5_run0_eq : (box25292_4_gram3_right.bind (run row25292Orientation.signs 1 0x8240)) = box25292_4_gram5_run0 := by decide +kernel

private theorem box25292_4_gram5_run : box25292_4_gram3_right.bind (run row25292Orientation.signs 1 0x8240) = box25292_4_gram5_run0 :=
  box25292_4_gram5_run0_eq

def box25292_4_gram5 : Tree 12 := .close 1 0x8240
private theorem box25292_4_gram5_checked : box25292_4_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box25292_4_gram5_run (by decide +kernel)

def box25292_4_gram3 : Tree 12 := .split 76 0x4276607474838721762121806174809374838073704332718261872176212180982061747483807382618721762121806174748380738261872176219280218061747483807382618721762121806174748380738261872176212180617474838073876182617621218061948073876182612180964061946074826176212180964060747483807387618261762161949140918098409340 2 4 (-97406591954138) box25292_4_gram4 box25292_4_gram5
private theorem box25292_4_gram3_checked : box25292_4_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box25292_4_gram3_run box25292_4_gram3_left_eq box25292_4_gram3_right_eq box25292_4_gram4_checked box25292_4_gram5_checked

def box25292_4_gram1 : Tree 12 := .split 19 0x9640607498646082762121809640826121808261218082612180826192312180924091403210 0 9 (-102489451123614) box25292_4_gram2 box25292_4_gram3
private theorem box25292_4_gram1_checked : box25292_4_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_4_gram1_run box25292_4_gram1_left_eq box25292_4_gram1_right_eq box25292_4_gram2_checked box25292_4_gram3_checked

private def box25292_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram0_right.bind (run row25292Orientation.signs 6 0x762121808261904121809130))).map Grid.toRows)
private def box25292_4_gram6_run0 : Option (Grid 12) := box25292_4_gram6_run0Rows.map Grid.ofRows
private theorem box25292_4_gram6_run0_eq : (box25292_4_gram0_right.bind (run row25292Orientation.signs 6 0x762121808261904121809130)) = box25292_4_gram6_run0 := by decide +kernel

private theorem box25292_4_gram6_run : box25292_4_gram0_right.bind (run row25292Orientation.signs 6 0x762121808261904121809130) = box25292_4_gram6_run0 :=
  box25292_4_gram6_run0_eq

private def box25292_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram6_run0 0 0 0 9 (-17070411758929) false).map Grid.toRows)
private def box25292_4_gram6_left : Option (Grid 12) := box25292_4_gram6_leftRows.map Grid.ofRows
private theorem box25292_4_gram6_left_eq : splitChild? row25292Orientation.signs box25292_4_gram6_run0 0 0 0 9 (-17070411758929) false = box25292_4_gram6_left := by decide +kernel

private def box25292_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram6_run0 0 0 0 9 (-17070411758929) true).map Grid.toRows)
private def box25292_4_gram6_right : Option (Grid 12) := box25292_4_gram6_rightRows.map Grid.ofRows
private theorem box25292_4_gram6_right_eq : splitChild? row25292Orientation.signs box25292_4_gram6_run0 0 0 0 9 (-17070411758929) true = box25292_4_gram6_right := by decide +kernel

private def box25292_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram6_left.bind (run row25292Orientation.signs 32 0x42768261218061949640607474838073608232718761826176212180619482612180964060746082826176212180521074838261a05150415493549193409140))).map Grid.toRows)
private def box25292_4_gram7_run0 : Option (Grid 12) := box25292_4_gram7_run0Rows.map Grid.ofRows
private theorem box25292_4_gram7_run0_eq : (box25292_4_gram6_left.bind (run row25292Orientation.signs 32 0x42768261218061949640607474838073608232718761826176212180619482612180964060746082826176212180521074838261a05150415493549193409140)) = box25292_4_gram7_run0 := by decide +kernel

private theorem box25292_4_gram7_run : box25292_4_gram6_left.bind (run row25292Orientation.signs 32 0x42768261218061949640607474838073608232718761826176212180619482612180964060746082826176212180521074838261a05150415493549193409140) = box25292_4_gram7_run0 :=
  box25292_4_gram7_run0_eq

private def box25292_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram7_run0 0 0 2 4 (-98531785902673) false).map Grid.toRows)
private def box25292_4_gram7_left : Option (Grid 12) := box25292_4_gram7_leftRows.map Grid.ofRows
private theorem box25292_4_gram7_left_eq : splitChild? row25292Orientation.signs box25292_4_gram7_run0 0 0 2 4 (-98531785902673) false = box25292_4_gram7_left := by decide +kernel

private def box25292_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_4_gram7_run0 0 0 2 4 (-98531785902673) true).map Grid.toRows)
private def box25292_4_gram7_right : Option (Grid 12) := box25292_4_gram7_rightRows.map Grid.ofRows
private theorem box25292_4_gram7_right_eq : splitChild? row25292Orientation.signs box25292_4_gram7_run0 0 0 2 4 (-98531785902673) true = box25292_4_gram7_right := by decide +kernel

private def box25292_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram7_left.bind (run row25292Orientation.signs 32 0x8062604282a1a271a761a26121303210a195a9809840324042768073a681a081872176218421213032104276a1856194826176218521964032405230213032104276617452938073608260428261872176213240923021303210427661747621324021303210427661747483872176219280984032402140))).map Grid.toRows)
private def box25292_4_gram8_run0 : Option (Grid 12) := box25292_4_gram8_run0Rows.map Grid.ofRows
private theorem box25292_4_gram8_run0_eq : (box25292_4_gram7_left.bind (run row25292Orientation.signs 32 0x8062604282a1a271a761a26121303210a195a9809840324042768073a681a081872176218421213032104276a1856194826176218521964032405230213032104276617452938073608260428261872176213240923021303210427661747621324021303210427661747483872176219280984032402140)) = box25292_4_gram8_run0 := by decide +kernel

private def box25292_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram8_run0.bind (run row25292Orientation.signs 28 0x8062604282a1a271a761a26121303210a195a9809840324042768073a681a081872176218421213032104276a18561948261762185219640))).map Grid.toRows)
private def box25292_4_gram8_run32 : Option (Grid 12) := box25292_4_gram8_run32Rows.map Grid.ofRows
private theorem box25292_4_gram8_run32_eq : (box25292_4_gram8_run0.bind (run row25292Orientation.signs 28 0x8062604282a1a271a761a26121303210a195a9809840324042768073a681a081872176218421213032104276a18561948261762185219640)) = box25292_4_gram8_run32 := by decide +kernel

private theorem box25292_4_gram8_run : box25292_4_gram7_left.bind (run row25292Orientation.signs 60 0x8062604282a1a271a761a26121303210a195a9809840324042768073a681a081872176218421213032104276a1856194826176218521964032405230213032104276617452938073608260428261872176213240923021303210427661747621324021303210427661747483872176219280984032402140) = box25292_4_gram8_run32 :=
  run_from_eq row25292Orientation.signs 32 28 0x8062604282a1a271a761a26121303210a195a9809840324042768073a681a081872176218421213032104276a1856194826176218521964032405230213032104276617452938073608260428261872176213240923021303210427661747621324021303210427661747483872176219280984032402140 box25292_4_gram8_run0_eq (box25292_4_gram8_run32_eq)

def box25292_4_gram8 : Tree 12 := .close 60 0x8062604282a1a271a761a26121303210a195a9809840324042768073a681a081872176218421213032104276a1856194826176218521964032405230213032104276617452938073608260428261872176213240923021303210427661747621324021303210427661747483872176219280984032402140
private theorem box25292_4_gram8_checked : box25292_4_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box25292_4_gram8_run (by decide +kernel)

private def box25292_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram7_right.bind (run row25292Orientation.signs 1 0x8240))).map Grid.toRows)
private def box25292_4_gram9_run0 : Option (Grid 12) := box25292_4_gram9_run0Rows.map Grid.ofRows
private theorem box25292_4_gram9_run0_eq : (box25292_4_gram7_right.bind (run row25292Orientation.signs 1 0x8240)) = box25292_4_gram9_run0 := by decide +kernel

private theorem box25292_4_gram9_run : box25292_4_gram7_right.bind (run row25292Orientation.signs 1 0x8240) = box25292_4_gram9_run0 :=
  box25292_4_gram9_run0_eq

def box25292_4_gram9 : Tree 12 := .close 1 0x8240
private theorem box25292_4_gram9_checked : box25292_4_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box25292_4_gram9_run (by decide +kernel)

def box25292_4_gram7 : Tree 12 := .split 32 0x42768261218061949640607474838073608232718761826176212180619482612180964060746082826176212180521074838261a05150415493549193409140 2 4 (-98531785902673) box25292_4_gram8 box25292_4_gram9
private theorem box25292_4_gram7_checked : box25292_4_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box25292_4_gram7_run box25292_4_gram7_left_eq box25292_4_gram7_right_eq box25292_4_gram8_checked box25292_4_gram9_checked

private def box25292_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_4_gram6_right.bind (run row25292Orientation.signs 25 0x97baa7b9a9b7a781a761a980a195a681a081a980a195a081a980a185a081a0518510a1855093854354919741984093409140))).map Grid.toRows)
private def box25292_4_gram10_run0 : Option (Grid 12) := box25292_4_gram10_run0Rows.map Grid.ofRows
private theorem box25292_4_gram10_run0_eq : (box25292_4_gram6_right.bind (run row25292Orientation.signs 25 0x97baa7b9a9b7a781a761a980a195a681a081a980a195a081a980a185a081a0518510a1855093854354919741984093409140)) = box25292_4_gram10_run0 := by decide +kernel

private theorem box25292_4_gram10_run : box25292_4_gram6_right.bind (run row25292Orientation.signs 25 0x97baa7b9a9b7a781a761a980a195a681a081a980a195a081a980a185a081a0518510a1855093854354919741984093409140) = box25292_4_gram10_run0 :=
  box25292_4_gram10_run0_eq

def box25292_4_gram10 : Tree 12 := .close 25 0x97baa7b9a9b7a781a761a980a195a681a081a980a195a081a980a185a081a0518510a1855093854354919741984093409140
private theorem box25292_4_gram10_checked : box25292_4_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box25292_4_gram10_run (by decide +kernel)

def box25292_4_gram6 : Tree 12 := .split 6 0x762121808261904121809130 0 9 (-17070411758929) box25292_4_gram7 box25292_4_gram10
private theorem box25292_4_gram6_checked : box25292_4_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_4_gram6_run box25292_4_gram6_left_eq box25292_4_gram6_right_eq box25292_4_gram7_checked box25292_4_gram10_checked

def box25292_4_gram0 : Tree 12 := .split 12 0x927442808261213032105493807398539043327187612160 0 9 (-59574899602768) box25292_4_gram1 box25292_4_gram6
private theorem box25292_4_gram0_checked : box25292_4_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_4_start = true :=
  Tree.checkToFrom_split_eq box25292_4_gram0_run box25292_4_gram0_left_eq box25292_4_gram0_right_eq box25292_4_gram1_checked box25292_4_gram6_checked

def box25292_4 : CoherenceTree 12 := .box box25292_4_gram0

theorem box25292_4_checked : box25292_4.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box25292_4_gram0)
    box25292_4_start_eq box25292_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
