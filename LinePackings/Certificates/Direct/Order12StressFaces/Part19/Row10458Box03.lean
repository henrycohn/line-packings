module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10458_3_start : Option (Grid 12) := box10458_3_startRows.map Grid.ofRows
private theorem box10458_3_start_eq : (some (angleStart row10458Pattern row10458Cuts (205635062673177, 206004498580110))) = box10458_3_start := by decide +kernel

private def box10458_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_start.bind (run row10458Orientation.signs 8 0x82964271213086ba4297429692763270))).map Grid.toRows)
private def box10458_3_gram0_run0 : Option (Grid 12) := box10458_3_gram0_run0Rows.map Grid.ofRows
private theorem box10458_3_gram0_run0_eq : (box10458_3_start.bind (run row10458Orientation.signs 8 0x82964271213086ba4297429692763270)) = box10458_3_gram0_run0 := by decide +kernel

private theorem box10458_3_gram0_run : box10458_3_start.bind (run row10458Orientation.signs 8 0x82964271213086ba4297429692763270) = box10458_3_gram0_run0 :=
  box10458_3_gram0_run0_eq

private def box10458_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_3_gram0_run0 0 0 3 9 (-116345879972849) false).map Grid.toRows)
private def box10458_3_gram0_left : Option (Grid 12) := box10458_3_gram0_leftRows.map Grid.ofRows
private theorem box10458_3_gram0_left_eq : splitChild? row10458Orientation.signs box10458_3_gram0_run0 0 0 3 9 (-116345879972849) false = box10458_3_gram0_left := by decide +kernel

private def box10458_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_3_gram0_run0 0 0 3 9 (-116345879972849) true).map Grid.toRows)
private def box10458_3_gram0_right : Option (Grid 12) := box10458_3_gram0_rightRows.map Grid.ofRows
private theorem box10458_3_gram0_right_eq : splitChild? row10458Orientation.signs box10458_3_gram0_run0 0 0 3 9 (-116345879972849) true = box10458_3_gram0_right := by decide +kernel

private def box10458_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram0_left.bind (run row10458Orientation.signs 7 0x4380403143804031438090834391))).map Grid.toRows)
private def box10458_3_gram1_run0 : Option (Grid 12) := box10458_3_gram1_run0Rows.map Grid.ofRows
private theorem box10458_3_gram1_run0_eq : (box10458_3_gram0_left.bind (run row10458Orientation.signs 7 0x4380403143804031438090834391)) = box10458_3_gram1_run0 := by decide +kernel

private theorem box10458_3_gram1_run : box10458_3_gram0_left.bind (run row10458Orientation.signs 7 0x4380403143804031438090834391) = box10458_3_gram1_run0 :=
  box10458_3_gram1_run0_eq

private def box10458_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_3_gram1_run0 0 0 3 4 (88269850761115) false).map Grid.toRows)
private def box10458_3_gram1_left : Option (Grid 12) := box10458_3_gram1_leftRows.map Grid.ofRows
private theorem box10458_3_gram1_left_eq : splitChild? row10458Orientation.signs box10458_3_gram1_run0 0 0 3 4 (88269850761115) false = box10458_3_gram1_left := by decide +kernel

private def box10458_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_3_gram1_run0 0 0 3 4 (88269850761115) true).map Grid.toRows)
private def box10458_3_gram1_right : Option (Grid 12) := box10458_3_gram1_rightRows.map Grid.ofRows
private theorem box10458_3_gram1_right_eq : splitChild? row10458Orientation.signs box10458_3_gram1_run0 0 0 3 4 (88269850761115) true = box10458_3_gram1_right := by decide +kernel

private def box10458_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram1_left.bind (run row10458Orientation.signs 24 0x704370824082806287328231321060a82198829642969286a09498738143a04292718241427021708740804370434031))).map Grid.toRows)
private def box10458_3_gram2_run0 : Option (Grid 12) := box10458_3_gram2_run0Rows.map Grid.ofRows
private theorem box10458_3_gram2_run0_eq : (box10458_3_gram1_left.bind (run row10458Orientation.signs 24 0x704370824082806287328231321060a82198829642969286a09498738143a04292718241427021708740804370434031)) = box10458_3_gram2_run0 := by decide +kernel

private theorem box10458_3_gram2_run : box10458_3_gram1_left.bind (run row10458Orientation.signs 24 0x704370824082806287328231321060a82198829642969286a09498738143a04292718241427021708740804370434031) = box10458_3_gram2_run0 :=
  box10458_3_gram2_run0_eq

def box10458_3_gram2 : Tree 12 := .close 24 0x704370824082806287328231321060a82198829642969286a09498738143a04292718241427021708740804370434031
private theorem box10458_3_gram2_checked : box10458_3_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_3_gram2_run (by decide +kernel)

private def box10458_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram1_right.bind (run row10458Orientation.signs 32 0x31202198829692868291927186a02170a09471839873827387438143a043904380437043a0414031874032404310a198a3949843814370434031431093414031))).map Grid.toRows)
private def box10458_3_gram3_run0 : Option (Grid 12) := box10458_3_gram3_run0Rows.map Grid.ofRows
private theorem box10458_3_gram3_run0_eq : (box10458_3_gram1_right.bind (run row10458Orientation.signs 32 0x31202198829692868291927186a02170a09471839873827387438143a043904380437043a0414031874032404310a198a3949843814370434031431093414031)) = box10458_3_gram3_run0 := by decide +kernel

private theorem box10458_3_gram3_run : box10458_3_gram1_right.bind (run row10458Orientation.signs 32 0x31202198829692868291927186a02170a09471839873827387438143a043904380437043a0414031874032404310a198a3949843814370434031431093414031) = box10458_3_gram3_run0 :=
  box10458_3_gram3_run0_eq

def box10458_3_gram3 : Tree 12 := .close 32 0x31202198829692868291927186a02170a09471839873827387438143a043904380437043a0414031874032404310a198a3949843814370434031431093414031
private theorem box10458_3_gram3_checked : box10458_3_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box10458_3_gram3_run (by decide +kernel)

def box10458_3_gram1 : Tree 12 := .split 7 0x4380403143804031438090834391 3 4 (88269850761115) box10458_3_gram2 box10458_3_gram3
private theorem box10458_3_gram1_checked : box10458_3_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_3_gram1_run box10458_3_gram1_left_eq box10458_3_gram1_right_eq box10458_3_gram2_checked box10458_3_gram3_checked

private def box10458_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram0_right.bind (run row10458Orientation.signs 12 0x431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10458_3_gram4_run0 : Option (Grid 12) := box10458_3_gram4_run0Rows.map Grid.ofRows
private theorem box10458_3_gram4_run0_eq : (box10458_3_gram0_right.bind (run row10458Orientation.signs 12 0x431040314380431040314380431040314380431040314380)) = box10458_3_gram4_run0 := by decide +kernel

private theorem box10458_3_gram4_run : box10458_3_gram0_right.bind (run row10458Orientation.signs 12 0x431040314380431040314380431040314380431040314380) = box10458_3_gram4_run0 :=
  box10458_3_gram4_run0_eq

private def box10458_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_3_gram4_run0 0 0 3 4 (91899337755125) false).map Grid.toRows)
private def box10458_3_gram4_left : Option (Grid 12) := box10458_3_gram4_leftRows.map Grid.ofRows
private theorem box10458_3_gram4_left_eq : splitChild? row10458Orientation.signs box10458_3_gram4_run0 0 0 3 4 (91899337755125) false = box10458_3_gram4_left := by decide +kernel

private def box10458_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_3_gram4_run0 0 0 3 4 (91899337755125) true).map Grid.toRows)
private def box10458_3_gram4_right : Option (Grid 12) := box10458_3_gram4_rightRows.map Grid.ofRows
private theorem box10458_3_gram4_right_eq : splitChild? row10458Orientation.signs box10458_3_gram4_run0 0 0 3 4 (91899337755125) true = box10458_3_gram4_right := by decide +kernel

private def box10458_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram4_left.bind (run row10458Orientation.signs 32 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296927182312170324064204296a2869286823164206320829642963240642042969286987490737043823140314380427087403240642060a8829642969286a09492718231903180314031438042702170324082964296927698748143704376929372a04292714031438087403210824140314380427021707043a34190414031))).map Grid.toRows)
private def box10458_3_gram5_run0 : Option (Grid 12) := box10458_3_gram5_run0Rows.map Grid.ofRows
private theorem box10458_3_gram5_run0_eq : (box10458_3_gram4_left.bind (run row10458Orientation.signs 32 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296927182312170324064204296a2869286823164206320829642963240642042969286987490737043823140314380427087403240642060a8829642969286a09492718231903180314031438042702170324082964296927698748143704376929372a04292714031438087403210824140314380427021707043a34190414031)) = box10458_3_gram5_run0 := by decide +kernel

private def box10458_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram5_run0.bind (run row10458Orientation.signs 32 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296927182312170324064204296a2869286823164206320829642963240642042969286987490737043823140314380427087403240642060a8829642969286a094))).map Grid.toRows)
private def box10458_3_gram5_run32 : Option (Grid 12) := box10458_3_gram5_run32Rows.map Grid.ofRows
private theorem box10458_3_gram5_run32_eq : (box10458_3_gram5_run0.bind (run row10458Orientation.signs 32 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296927182312170324064204296a2869286823164206320829642963240642042969286987490737043823140314380427087403240642060a8829642969286a094)) = box10458_3_gram5_run32 := by decide +kernel

private def box10458_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram5_run32.bind (run row10458Orientation.signs 23 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296))).map Grid.toRows)
private def box10458_3_gram5_run64 : Option (Grid 12) := box10458_3_gram5_run64Rows.map Grid.ofRows
private theorem box10458_3_gram5_run64_eq : (box10458_3_gram5_run32.bind (run row10458Orientation.signs 23 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296)) = box10458_3_gram5_run64 := by decide +kernel

private theorem box10458_3_gram5_run : box10458_3_gram4_left.bind (run row10458Orientation.signs 87 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296927182312170324064204296a2869286823164206320829642963240642042969286987490737043823140314380427087403240642060a8829642969286a09492718231903180314031438042702170324082964296927698748143704376929372a04292714031438087403210824140314380427021707043a34190414031) = box10458_3_gram5_run64 :=
  run_from_eq row10458Orientation.signs 32 55 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296927182312170324064204296a2869286823164206320829642963240642042969286987490737043823140314380427087403240642060a8829642969286a09492718231903180314031438042702170324082964296927698748143704376929372a04292714031438087403210824140314380427021707043a34190414031 box10458_3_gram5_run0_eq (run_from_eq row10458Orientation.signs 32 23 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296927182312170324064204296a2869286823164206320829642963240642042969286987490737043823140314380427087403240642060a8829642969286a094 box10458_3_gram5_run32_eq (box10458_3_gram5_run64_eq))

private def box10458_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_3_gram5_run64 0 0 3 9 (-76950732306096) false).map Grid.toRows)
private def box10458_3_gram5_left : Option (Grid 12) := box10458_3_gram5_leftRows.map Grid.ofRows
private theorem box10458_3_gram5_left_eq : splitChild? row10458Orientation.signs box10458_3_gram5_run64 0 0 3 9 (-76950732306096) false = box10458_3_gram5_left := by decide +kernel

private def box10458_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_3_gram5_run64 0 0 3 9 (-76950732306096) true).map Grid.toRows)
private def box10458_3_gram5_right : Option (Grid 12) := box10458_3_gram5_rightRows.map Grid.ofRows
private theorem box10458_3_gram5_right_eq : splitChild? row10458Orientation.signs box10458_3_gram5_run64 0 0 3 9 (-76950732306096) true = box10458_3_gram5_right := by decide +kernel

private def box10458_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram5_left.bind (run row10458Orientation.signs 32 0x742142808270217087208296429692862184718370437082806298428732927140314380427021708240324087208296429692869873704340314380872064208296429692867043806298429271427021708740824064208296429692867093987390314031438087406420))).map Grid.toRows)
private def box10458_3_gram6_run0 : Option (Grid 12) := box10458_3_gram6_run0Rows.map Grid.ofRows
private theorem box10458_3_gram6_run0_eq : (box10458_3_gram5_left.bind (run row10458Orientation.signs 32 0x742142808270217087208296429692862184718370437082806298428732927140314380427021708240324087208296429692869873704340314380872064208296429692867043806298429271427021708740824064208296429692867093987390314031438087406420)) = box10458_3_gram6_run0 := by decide +kernel

private def box10458_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram6_run0.bind (run row10458Orientation.signs 22 0x7421428082702170872082964296928621847183704370828062984287329271403143804270217082403240))).map Grid.toRows)
private def box10458_3_gram6_run32 : Option (Grid 12) := box10458_3_gram6_run32Rows.map Grid.ofRows
private theorem box10458_3_gram6_run32_eq : (box10458_3_gram6_run0.bind (run row10458Orientation.signs 22 0x7421428082702170872082964296928621847183704370828062984287329271403143804270217082403240)) = box10458_3_gram6_run32 := by decide +kernel

private theorem box10458_3_gram6_run : box10458_3_gram5_left.bind (run row10458Orientation.signs 54 0x742142808270217087208296429692862184718370437082806298428732927140314380427021708240324087208296429692869873704340314380872064208296429692867043806298429271427021708740824064208296429692867093987390314031438087406420) = box10458_3_gram6_run32 :=
  run_from_eq row10458Orientation.signs 32 22 0x742142808270217087208296429692862184718370437082806298428732927140314380427021708240324087208296429692869873704340314380872064208296429692867043806298429271427021708740824064208296429692867093987390314031438087406420 box10458_3_gram6_run0_eq (box10458_3_gram6_run32_eq)

def box10458_3_gram6 : Tree 12 := .close 54 0x742142808270217087208296429692862184718370437082806298428732927140314380427021708240324087208296429692869873704340314380872064208296429692867043806298429271427021708740824064208296429692867093987390314031438087406420
private theorem box10458_3_gram6_checked : box10458_3_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box10458_3_gram6_run (by decide +kernel)

private def box10458_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram5_right.bind (run row10458Orientation.signs 7 0x9063639260929372906232919231))).map Grid.toRows)
private def box10458_3_gram7_run0 : Option (Grid 12) := box10458_3_gram7_run0Rows.map Grid.ofRows
private theorem box10458_3_gram7_run0_eq : (box10458_3_gram5_right.bind (run row10458Orientation.signs 7 0x9063639260929372906232919231)) = box10458_3_gram7_run0 := by decide +kernel

private theorem box10458_3_gram7_run : box10458_3_gram5_right.bind (run row10458Orientation.signs 7 0x9063639260929372906232919231) = box10458_3_gram7_run0 :=
  box10458_3_gram7_run0_eq

def box10458_3_gram7 : Tree 12 := .close 7 0x9063639260929372906232919231
private theorem box10458_3_gram7_checked : box10458_3_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box10458_3_gram7_run (by decide +kernel)

def box10458_3_gram5 : Tree 12 := .split 87 0x63a8a3978296429692869842932182964296928698429286a7929842824032406420829642968270427064204296927182312170324064204296a2869286823164206320829642963240642042969286987490737043823140314380427087403240642060a8829642969286a09492718231903180314031438042702170324082964296927698748143704376929372a04292714031438087403210824140314380427021707043a34190414031 3 9 (-76950732306096) box10458_3_gram6 box10458_3_gram7
private theorem box10458_3_gram5_checked : box10458_3_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box10458_3_gram5_run box10458_3_gram5_left_eq box10458_3_gram5_right_eq box10458_3_gram6_checked box10458_3_gram7_checked

private def box10458_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_3_gram4_right.bind (run row10458Orientation.signs 23 0x82102198829681438043987192718271217043107183827387438143704340318740324043107043403143104031))).map Grid.toRows)
private def box10458_3_gram8_run0 : Option (Grid 12) := box10458_3_gram8_run0Rows.map Grid.ofRows
private theorem box10458_3_gram8_run0_eq : (box10458_3_gram4_right.bind (run row10458Orientation.signs 23 0x82102198829681438043987192718271217043107183827387438143704340318740324043107043403143104031)) = box10458_3_gram8_run0 := by decide +kernel

private theorem box10458_3_gram8_run : box10458_3_gram4_right.bind (run row10458Orientation.signs 23 0x82102198829681438043987192718271217043107183827387438143704340318740324043107043403143104031) = box10458_3_gram8_run0 :=
  box10458_3_gram8_run0_eq

def box10458_3_gram8 : Tree 12 := .close 23 0x82102198829681438043987192718271217043107183827387438143704340318740324043107043403143104031
private theorem box10458_3_gram8_checked : box10458_3_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box10458_3_gram8_run (by decide +kernel)

def box10458_3_gram4 : Tree 12 := .split 12 0x431040314380431040314380431040314380431040314380 3 4 (91899337755125) box10458_3_gram5 box10458_3_gram8
private theorem box10458_3_gram4_checked : box10458_3_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_3_gram4_run box10458_3_gram4_left_eq box10458_3_gram4_right_eq box10458_3_gram5_checked box10458_3_gram8_checked

def box10458_3_gram0 : Tree 12 := .split 8 0x82964271213086ba4297429692763270 3 9 (-116345879972849) box10458_3_gram1 box10458_3_gram4
private theorem box10458_3_gram0_checked : box10458_3_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_3_start = true :=
  Tree.checkToFrom_split_eq box10458_3_gram0_run box10458_3_gram0_left_eq box10458_3_gram0_right_eq box10458_3_gram1_checked box10458_3_gram4_checked

def box10458_3 : CoherenceTree 12 := .box box10458_3_gram0

theorem box10458_3_checked : box10458_3.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10458_3_gram0)
    box10458_3_start_eq box10458_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
