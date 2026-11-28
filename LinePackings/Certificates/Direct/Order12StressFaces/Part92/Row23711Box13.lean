module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box23711_13_start : Option (Grid 12) := box23711_13_startRows.map Grid.ofRows
private theorem box23711_13_start_eq : (some (angleStart row23711Pattern row23711Cuts (208959985835573, 209329421742506))) = box23711_13_start := by decide +kernel

private def box23711_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_start.bind (run row23711Orientation.signs 18 0x324042537032405143215021213032404253432121303210213032107385847521402130))).map Grid.toRows)
private def box23711_13_gram0_run0 : Option (Grid 12) := box23711_13_gram0_run0Rows.map Grid.ofRows
private theorem box23711_13_gram0_run0_eq : (box23711_13_start.bind (run row23711Orientation.signs 18 0x324042537032405143215021213032404253432121303210213032107385847521402130)) = box23711_13_gram0_run0 := by decide +kernel

private theorem box23711_13_gram0_run : box23711_13_start.bind (run row23711Orientation.signs 18 0x324042537032405143215021213032404253432121303210213032107385847521402130) = box23711_13_gram0_run0 :=
  box23711_13_gram0_run0_eq

private def box23711_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_13_gram0_run0 0 0 0 7 (165235044490305) false).map Grid.toRows)
private def box23711_13_gram0_left : Option (Grid 12) := box23711_13_gram0_leftRows.map Grid.ofRows
private theorem box23711_13_gram0_left_eq : splitChild? row23711Orientation.signs box23711_13_gram0_run0 0 0 0 7 (165235044490305) false = box23711_13_gram0_left := by decide +kernel

private def box23711_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_13_gram0_run0 0 0 0 7 (165235044490305) true).map Grid.toRows)
private def box23711_13_gram0_right : Option (Grid 12) := box23711_13_gram0_rightRows.map Grid.ofRows
private theorem box23711_13_gram0_right_eq : splitChild? row23711Orientation.signs box23711_13_gram0_run0 0 0 0 7 (165235044490305) true = box23711_13_gram0_right := by decide +kernel

private def box23711_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320))).map Grid.toRows)
private def box23711_13_gram1_run0 : Option (Grid 12) := box23711_13_gram1_run0Rows.map Grid.ofRows
private theorem box23711_13_gram1_run0_eq : (box23711_13_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320)) = box23711_13_gram1_run0 := by decide +kernel

private theorem box23711_13_gram1_run : box23711_13_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320) = box23711_13_gram1_run0 :=
  box23711_13_gram1_run0_eq

def box23711_13_gram1 : Tree 12 := .close 3 0x75a474307320
private theorem box23711_13_gram1_checked : box23711_13_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_13_gram1_run (by decide +kernel)

private def box23711_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_gram0_right.bind (run row23711Orientation.signs 3 0x405150212130))).map Grid.toRows)
private def box23711_13_gram2_run0 : Option (Grid 12) := box23711_13_gram2_run0Rows.map Grid.ofRows
private theorem box23711_13_gram2_run0_eq : (box23711_13_gram0_right.bind (run row23711Orientation.signs 3 0x405150212130)) = box23711_13_gram2_run0 := by decide +kernel

private theorem box23711_13_gram2_run : box23711_13_gram0_right.bind (run row23711Orientation.signs 3 0x405150212130) = box23711_13_gram2_run0 :=
  box23711_13_gram2_run0_eq

private def box23711_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_13_gram2_run0 0 0 1 2 (83797566766100) false).map Grid.toRows)
private def box23711_13_gram2_left : Option (Grid 12) := box23711_13_gram2_leftRows.map Grid.ofRows
private theorem box23711_13_gram2_left_eq : splitChild? row23711Orientation.signs box23711_13_gram2_run0 0 0 1 2 (83797566766100) false = box23711_13_gram2_left := by decide +kernel

private def box23711_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_13_gram2_run0 0 0 1 2 (83797566766100) true).map Grid.toRows)
private def box23711_13_gram2_right : Option (Grid 12) := box23711_13_gram2_rightRows.map Grid.ofRows
private theorem box23711_13_gram2_right_eq : splitChild? row23711Orientation.signs box23711_13_gram2_run0 0 0 1 2 (83797566766100) true = box23711_13_gram2_right := by decide +kernel

private def box23711_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_gram2_left.bind (run row23711Orientation.signs 32 0x31a4a374a174a15474a37453a543a372a17273527152a341a2413240a18774a57385a875a27575a4a584a874a854a15442538532753284327432405153214321502132402140742071207385a5748253425321537152743240515321432150213240214074204210))).map Grid.toRows)
private def box23711_13_gram3_run0 : Option (Grid 12) := box23711_13_gram3_run0Rows.map Grid.ofRows
private theorem box23711_13_gram3_run0_eq : (box23711_13_gram2_left.bind (run row23711Orientation.signs 32 0x31a4a374a174a15474a37453a543a372a17273527152a341a2413240a18774a57385a875a27575a4a584a874a854a15442538532753284327432405153214321502132402140742071207385a5748253425321537152743240515321432150213240214074204210)) = box23711_13_gram3_run0 := by decide +kernel

private def box23711_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_gram3_run0.bind (run row23711Orientation.signs 20 0x31a4a374a174a15474a37453a543a372a17273527152a341a2413240a18774a57385a875a27575a4))).map Grid.toRows)
private def box23711_13_gram3_run32 : Option (Grid 12) := box23711_13_gram3_run32Rows.map Grid.ofRows
private theorem box23711_13_gram3_run32_eq : (box23711_13_gram3_run0.bind (run row23711Orientation.signs 20 0x31a4a374a174a15474a37453a543a372a17273527152a341a2413240a18774a57385a875a27575a4)) = box23711_13_gram3_run32 := by decide +kernel

private theorem box23711_13_gram3_run : box23711_13_gram2_left.bind (run row23711Orientation.signs 52 0x31a4a374a174a15474a37453a543a372a17273527152a341a2413240a18774a57385a875a27575a4a584a874a854a15442538532753284327432405153214321502132402140742071207385a5748253425321537152743240515321432150213240214074204210) = box23711_13_gram3_run32 :=
  run_from_eq row23711Orientation.signs 32 20 0x31a4a374a174a15474a37453a543a372a17273527152a341a2413240a18774a57385a875a27575a4a584a874a854a15442538532753284327432405153214321502132402140742071207385a5748253425321537152743240515321432150213240214074204210 box23711_13_gram3_run0_eq (box23711_13_gram3_run32_eq)

def box23711_13_gram3 : Tree 12 := .close 52 0x31a4a374a174a15474a37453a543a372a17273527152a341a2413240a18774a57385a875a27575a4a584a874a854a15442538532753284327432405153214321502132402140742071207385a5748253425321537152743240515321432150213240214074204210
private theorem box23711_13_gram3_checked : box23711_13_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_13_gram3_run (by decide +kernel)

private def box23711_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_gram2_right.bind (run row23711Orientation.signs 18 0x425374323240405153214321502121303240425340514321502132402130432132404253))).map Grid.toRows)
private def box23711_13_gram4_run0 : Option (Grid 12) := box23711_13_gram4_run0Rows.map Grid.ofRows
private theorem box23711_13_gram4_run0_eq : (box23711_13_gram2_right.bind (run row23711Orientation.signs 18 0x425374323240405153214321502121303240425340514321502132402130432132404253)) = box23711_13_gram4_run0 := by decide +kernel

private theorem box23711_13_gram4_run : box23711_13_gram2_right.bind (run row23711Orientation.signs 18 0x425374323240405153214321502121303240425340514321502132402130432132404253) = box23711_13_gram4_run0 :=
  box23711_13_gram4_run0_eq

private def box23711_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_13_gram4_run0 0 0 0 7 (187282233116405) false).map Grid.toRows)
private def box23711_13_gram4_left : Option (Grid 12) := box23711_13_gram4_leftRows.map Grid.ofRows
private theorem box23711_13_gram4_left_eq : splitChild? row23711Orientation.signs box23711_13_gram4_run0 0 0 0 7 (187282233116405) false = box23711_13_gram4_left := by decide +kernel

private def box23711_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_13_gram4_run0 0 0 0 7 (187282233116405) true).map Grid.toRows)
private def box23711_13_gram4_right : Option (Grid 12) := box23711_13_gram4_rightRows.map Grid.ofRows
private theorem box23711_13_gram4_right_eq : splitChild? row23711Orientation.signs box23711_13_gram4_run0 0 0 0 7 (187282233116405) true = box23711_13_gram4_right := by decide +kernel

private def box23711_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_gram4_left.bind (run row23711Orientation.signs 29 0x71a5a175a154a543a143a341a37575a4a574a154732174207120a38774a57385a87575a4a5744253857153714051732143215021213074207120))).map Grid.toRows)
private def box23711_13_gram5_run0 : Option (Grid 12) := box23711_13_gram5_run0Rows.map Grid.ofRows
private theorem box23711_13_gram5_run0_eq : (box23711_13_gram4_left.bind (run row23711Orientation.signs 29 0x71a5a175a154a543a143a341a37575a4a574a154732174207120a38774a57385a87575a4a5744253857153714051732143215021213074207120)) = box23711_13_gram5_run0 := by decide +kernel

private theorem box23711_13_gram5_run : box23711_13_gram4_left.bind (run row23711Orientation.signs 29 0x71a5a175a154a543a143a341a37575a4a574a154732174207120a38774a57385a87575a4a5744253857153714051732143215021213074207120) = box23711_13_gram5_run0 :=
  box23711_13_gram5_run0_eq

def box23711_13_gram5 : Tree 12 := .close 29 0x71a5a175a154a543a143a341a37575a4a574a154732174207120a38774a57385a87575a4a5744253857153714051732143215021213074207120
private theorem box23711_13_gram5_checked : box23711_13_gram5.checkToFrom row23711Orientation.signs (fun _ => false) box23711_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box23711_13_gram5_run (by decide +kernel)

private def box23711_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_gram4_right.bind (run row23711Orientation.signs 3 0xa154a5747420))).map Grid.toRows)
private def box23711_13_gram6_run0 : Option (Grid 12) := box23711_13_gram6_run0Rows.map Grid.ofRows
private theorem box23711_13_gram6_run0_eq : (box23711_13_gram4_right.bind (run row23711Orientation.signs 3 0xa154a5747420)) = box23711_13_gram6_run0 := by decide +kernel

private theorem box23711_13_gram6_run : box23711_13_gram4_right.bind (run row23711Orientation.signs 3 0xa154a5747420) = box23711_13_gram6_run0 :=
  box23711_13_gram6_run0_eq

private def box23711_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_13_gram6_run0 0 0 1 2 (95787418659238) false).map Grid.toRows)
private def box23711_13_gram6_left : Option (Grid 12) := box23711_13_gram6_leftRows.map Grid.ofRows
private theorem box23711_13_gram6_left_eq : splitChild? row23711Orientation.signs box23711_13_gram6_run0 0 0 1 2 (95787418659238) false = box23711_13_gram6_left := by decide +kernel

private def box23711_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_13_gram6_run0 0 0 1 2 (95787418659238) true).map Grid.toRows)
private def box23711_13_gram6_right : Option (Grid 12) := box23711_13_gram6_rightRows.map Grid.ofRows
private theorem box23711_13_gram6_right_eq : splitChild? row23711Orientation.signs box23711_13_gram6_run0 0 0 1 2 (95787418659238) true = box23711_13_gram6_right := by decide +kernel

private def box23711_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_gram6_left.bind (run row23711Orientation.signs 21 0xa18771a5a87575a4a154a543a372a341a2417420a187a854853284328271425173215321432171203210))).map Grid.toRows)
private def box23711_13_gram7_run0 : Option (Grid 12) := box23711_13_gram7_run0Rows.map Grid.ofRows
private theorem box23711_13_gram7_run0_eq : (box23711_13_gram6_left.bind (run row23711Orientation.signs 21 0xa18771a5a87575a4a154a543a372a341a2417420a187a854853284328271425173215321432171203210)) = box23711_13_gram7_run0 := by decide +kernel

private theorem box23711_13_gram7_run : box23711_13_gram6_left.bind (run row23711Orientation.signs 21 0xa18771a5a87575a4a154a543a372a341a2417420a187a854853284328271425173215321432171203210) = box23711_13_gram7_run0 :=
  box23711_13_gram7_run0_eq

def box23711_13_gram7 : Tree 12 := .close 21 0xa18771a5a87575a4a154a543a372a341a2417420a187a854853284328271425173215321432171203210
private theorem box23711_13_gram7_checked : box23711_13_gram7.checkToFrom row23711Orientation.signs (fun _ => false) box23711_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box23711_13_gram7_run (by decide +kernel)

private def box23711_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_13_gram6_right.bind (run row23711Orientation.signs 28 0x53a4a372a271a24173215321213071203210a187a27575a4a874a574a8548532753284327432827142517321532143212130732071203210))).map Grid.toRows)
private def box23711_13_gram8_run0 : Option (Grid 12) := box23711_13_gram8_run0Rows.map Grid.ofRows
private theorem box23711_13_gram8_run0_eq : (box23711_13_gram6_right.bind (run row23711Orientation.signs 28 0x53a4a372a271a24173215321213071203210a187a27575a4a874a574a8548532753284327432827142517321532143212130732071203210)) = box23711_13_gram8_run0 := by decide +kernel

private theorem box23711_13_gram8_run : box23711_13_gram6_right.bind (run row23711Orientation.signs 28 0x53a4a372a271a24173215321213071203210a187a27575a4a874a574a8548532753284327432827142517321532143212130732071203210) = box23711_13_gram8_run0 :=
  box23711_13_gram8_run0_eq

def box23711_13_gram8 : Tree 12 := .close 28 0x53a4a372a271a24173215321213071203210a187a27575a4a874a574a8548532753284327432827142517321532143212130732071203210
private theorem box23711_13_gram8_checked : box23711_13_gram8.checkToFrom row23711Orientation.signs (fun _ => false) box23711_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box23711_13_gram8_run (by decide +kernel)

def box23711_13_gram6 : Tree 12 := .split 3 0xa154a5747420 1 2 (95787418659238) box23711_13_gram7 box23711_13_gram8
private theorem box23711_13_gram6_checked : box23711_13_gram6.checkToFrom row23711Orientation.signs (fun _ => false) box23711_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box23711_13_gram6_run box23711_13_gram6_left_eq box23711_13_gram6_right_eq box23711_13_gram7_checked box23711_13_gram8_checked

def box23711_13_gram4 : Tree 12 := .split 18 0x425374323240405153214321502121303240425340514321502132402130432132404253 0 7 (187282233116405) box23711_13_gram5 box23711_13_gram6
private theorem box23711_13_gram4_checked : box23711_13_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box23711_13_gram4_run box23711_13_gram4_left_eq box23711_13_gram4_right_eq box23711_13_gram5_checked box23711_13_gram6_checked

def box23711_13_gram2 : Tree 12 := .split 3 0x405150212130 1 2 (83797566766100) box23711_13_gram3 box23711_13_gram4
private theorem box23711_13_gram2_checked : box23711_13_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_13_gram2_run box23711_13_gram2_left_eq box23711_13_gram2_right_eq box23711_13_gram3_checked box23711_13_gram4_checked

def box23711_13_gram0 : Tree 12 := .split 18 0x324042537032405143215021213032404253432121303210213032107385847521402130 0 7 (165235044490305) box23711_13_gram1 box23711_13_gram2
private theorem box23711_13_gram0_checked : box23711_13_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_13_start = true :=
  Tree.checkToFrom_split_eq box23711_13_gram0_run box23711_13_gram0_left_eq box23711_13_gram0_right_eq box23711_13_gram1_checked box23711_13_gram2_checked

def box23711_13 : CoherenceTree 12 := .box box23711_13_gram0

theorem box23711_13_checked : box23711_13.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23711_13_gram0)
    box23711_13_start_eq box23711_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
