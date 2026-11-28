module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12906_11_start : Option (Grid 12) := box12906_11_startRows.map Grid.ofRows
private theorem box12906_11_start_eq : (some (angleStart row12906Pattern row12906Cuts (207851678114774, 208221114021707))) = box12906_11_start := by decide +kernel

private def box12906_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_start.bind (run row12906Orientation.signs 10 0x65922130321021303210429561a4a56440312130))).map Grid.toRows)
private def box12906_11_gram0_run0 : Option (Grid 12) := box12906_11_gram0_run0Rows.map Grid.ofRows
private theorem box12906_11_gram0_run0_eq : (box12906_11_start.bind (run row12906Orientation.signs 10 0x65922130321021303210429561a4a56440312130)) = box12906_11_gram0_run0 := by decide +kernel

private theorem box12906_11_gram0_run : box12906_11_start.bind (run row12906Orientation.signs 10 0x65922130321021303210429561a4a56440312130) = box12906_11_gram0_run0 :=
  box12906_11_gram0_run0_eq

private def box12906_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram0_run0 0 0 0 6 (116858542213402) false).map Grid.toRows)
private def box12906_11_gram0_left : Option (Grid 12) := box12906_11_gram0_leftRows.map Grid.ofRows
private theorem box12906_11_gram0_left_eq : splitChild? row12906Orientation.signs box12906_11_gram0_run0 0 0 0 6 (116858542213402) false = box12906_11_gram0_left := by decide +kernel

private def box12906_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram0_run0 0 0 0 6 (116858542213402) true).map Grid.toRows)
private def box12906_11_gram0_right : Option (Grid 12) := box12906_11_gram0_rightRows.map Grid.ofRows
private theorem box12906_11_gram0_right_eq : splitChild? row12906Orientation.signs box12906_11_gram0_run0 0 0 0 6 (116858542213402) true = box12906_11_gram0_right := by decide +kernel

private def box12906_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram0_left.bind (run row12906Orientation.signs 1 0x6120))).map Grid.toRows)
private def box12906_11_gram1_run0 : Option (Grid 12) := box12906_11_gram1_run0Rows.map Grid.ofRows
private theorem box12906_11_gram1_run0_eq : (box12906_11_gram0_left.bind (run row12906Orientation.signs 1 0x6120)) = box12906_11_gram1_run0 := by decide +kernel

private theorem box12906_11_gram1_run : box12906_11_gram0_left.bind (run row12906Orientation.signs 1 0x6120) = box12906_11_gram1_run0 :=
  box12906_11_gram1_run0_eq

private def box12906_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram1_run0 0 0 0 4 (100128810175252) false).map Grid.toRows)
private def box12906_11_gram1_left : Option (Grid 12) := box12906_11_gram1_leftRows.map Grid.ofRows
private theorem box12906_11_gram1_left_eq : splitChild? row12906Orientation.signs box12906_11_gram1_run0 0 0 0 4 (100128810175252) false = box12906_11_gram1_left := by decide +kernel

private def box12906_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram1_run0 0 0 0 4 (100128810175252) true).map Grid.toRows)
private def box12906_11_gram1_right : Option (Grid 12) := box12906_11_gram1_rightRows.map Grid.ofRows
private theorem box12906_11_gram1_right_eq : splitChild? row12906Orientation.signs box12906_11_gram1_run0 0 0 0 4 (100128810175252) true = box12906_11_gram1_right := by decide +kernel

private def box12906_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram1_left.bind (run row12906Orientation.signs 32 0x10949164906440834361406184606130631091a690a66384a0846084a06480644061846086406130432063106084406184606130631084966084638086408496864084a6864084a6864084a6864084a68640))).map Grid.toRows)
private def box12906_11_gram2_run0 : Option (Grid 12) := box12906_11_gram2_run0Rows.map Grid.ofRows
private theorem box12906_11_gram2_run0_eq : (box12906_11_gram1_left.bind (run row12906Orientation.signs 32 0x10949164906440834361406184606130631091a690a66384a0846084a06480644061846086406130432063106084406184606130631084966084638086408496864084a6864084a6864084a6864084a68640)) = box12906_11_gram2_run0 := by decide +kernel

private def box12906_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram2_run0.bind (run row12906Orientation.signs 9 0x109491649064408343614061846061306310))).map Grid.toRows)
private def box12906_11_gram2_run32 : Option (Grid 12) := box12906_11_gram2_run32Rows.map Grid.ofRows
private theorem box12906_11_gram2_run32_eq : (box12906_11_gram2_run0.bind (run row12906Orientation.signs 9 0x109491649064408343614061846061306310)) = box12906_11_gram2_run32 := by decide +kernel

private theorem box12906_11_gram2_run : box12906_11_gram1_left.bind (run row12906Orientation.signs 41 0x10949164906440834361406184606130631091a690a66384a0846084a06480644061846086406130432063106084406184606130631084966084638086408496864084a6864084a6864084a6864084a68640) = box12906_11_gram2_run32 :=
  run_from_eq row12906Orientation.signs 32 9 0x10949164906440834361406184606130631091a690a66384a0846084a06480644061846086406130432063106084406184606130631084966084638086408496864084a6864084a6864084a6864084a68640 box12906_11_gram2_run0_eq (box12906_11_gram2_run32_eq)

def box12906_11_gram2 : Tree 12 := .close 41 0x10949164906440834361406184606130631091a690a66384a0846084a06480644061846086406130432063106084406184606130631084966084638086408496864084a6864084a6864084a6864084a68640
private theorem box12906_11_gram2_checked : box12906_11_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12906_11_gram2_run (by decide +kernel)

private def box12906_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram1_right.bind (run row12906Orientation.signs 5 0x61404061604140314310))).map Grid.toRows)
private def box12906_11_gram3_run0 : Option (Grid 12) := box12906_11_gram3_run0Rows.map Grid.ofRows
private theorem box12906_11_gram3_run0_eq : (box12906_11_gram1_right.bind (run row12906Orientation.signs 5 0x61404061604140314310)) = box12906_11_gram3_run0 := by decide +kernel

private theorem box12906_11_gram3_run : box12906_11_gram1_right.bind (run row12906Orientation.signs 5 0x61404061604140314310) = box12906_11_gram3_run0 :=
  box12906_11_gram3_run0_eq

def box12906_11_gram3 : Tree 12 := .close 5 0x61404061604140314310
private theorem box12906_11_gram3_checked : box12906_11_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_11_gram3_run (by decide +kernel)

def box12906_11_gram1 : Tree 12 := .split 1 0x6120 0 4 (100128810175252) box12906_11_gram2 box12906_11_gram3
private theorem box12906_11_gram1_checked : box12906_11_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_11_gram1_run box12906_11_gram1_left_eq box12906_11_gram1_right_eq box12906_11_gram2_checked box12906_11_gram3_checked

private def box12906_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_11_gram4_run0 : Option (Grid 12) := box12906_11_gram4_run0Rows.map Grid.ofRows
private theorem box12906_11_gram4_run0_eq : (box12906_11_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_11_gram4_run0 := by decide +kernel

private theorem box12906_11_gram4_run : box12906_11_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_11_gram4_run0 :=
  box12906_11_gram4_run0_eq

private def box12906_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram4_run0 0 0 0 4 (100128810175252) false).map Grid.toRows)
private def box12906_11_gram4_left : Option (Grid 12) := box12906_11_gram4_leftRows.map Grid.ofRows
private theorem box12906_11_gram4_left_eq : splitChild? row12906Orientation.signs box12906_11_gram4_run0 0 0 0 4 (100128810175252) false = box12906_11_gram4_left := by decide +kernel

private def box12906_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram4_run0 0 0 0 4 (100128810175252) true).map Grid.toRows)
private def box12906_11_gram4_right : Option (Grid 12) := box12906_11_gram4_rightRows.map Grid.ofRows
private theorem box12906_11_gram4_right_eq : splitChild? row12906Orientation.signs box12906_11_gram4_run0 0 0 0 4 (100128810175252) true = box12906_11_gram4_right := by decide +kernel

private theorem box12906_11_gram5_run : box12906_11_gram4_left.bind (run row12906Orientation.signs 0 0x0) = box12906_11_gram4_left :=
  run_from_zero row12906Orientation.signs 0 box12906_11_gram4_left

private def box12906_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram4_left 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box12906_11_gram5_left : Option (Grid 12) := box12906_11_gram5_leftRows.map Grid.ofRows
private theorem box12906_11_gram5_left_eq : splitChild? row12906Orientation.signs box12906_11_gram4_left 0 0 0 6 (162539828117554) false = box12906_11_gram5_left := by decide +kernel

private def box12906_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram4_left 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box12906_11_gram5_right : Option (Grid 12) := box12906_11_gram5_rightRows.map Grid.ofRows
private theorem box12906_11_gram5_right_eq : splitChild? row12906Orientation.signs box12906_11_gram4_left 0 0 0 6 (162539828117554) true = box12906_11_gram5_right := by decide +kernel

private def box12906_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram5_left.bind (run row12906Orientation.signs 2 0x63808640))).map Grid.toRows)
private def box12906_11_gram6_run0 : Option (Grid 12) := box12906_11_gram6_run0Rows.map Grid.ofRows
private theorem box12906_11_gram6_run0_eq : (box12906_11_gram5_left.bind (run row12906Orientation.signs 2 0x63808640)) = box12906_11_gram6_run0 := by decide +kernel

private theorem box12906_11_gram6_run : box12906_11_gram5_left.bind (run row12906Orientation.signs 2 0x63808640) = box12906_11_gram6_run0 :=
  box12906_11_gram6_run0_eq

private def box12906_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram6_run0 0 0 0 4 (62812390290175) false).map Grid.toRows)
private def box12906_11_gram6_left : Option (Grid 12) := box12906_11_gram6_leftRows.map Grid.ofRows
private theorem box12906_11_gram6_left_eq : splitChild? row12906Orientation.signs box12906_11_gram6_run0 0 0 0 4 (62812390290175) false = box12906_11_gram6_left := by decide +kernel

private def box12906_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram6_run0 0 0 0 4 (62812390290175) true).map Grid.toRows)
private def box12906_11_gram6_right : Option (Grid 12) := box12906_11_gram6_rightRows.map Grid.ofRows
private theorem box12906_11_gram6_right_eq : splitChild? row12906Orientation.signs box12906_11_gram6_run0 0 0 0 4 (62812390290175) true = box12906_11_gram6_right := by decide +kernel

private def box12906_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210))).map Grid.toRows)
private def box12906_11_gram7_run0 : Option (Grid 12) := box12906_11_gram7_run0Rows.map Grid.ofRows
private theorem box12906_11_gram7_run0_eq : (box12906_11_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210)) = box12906_11_gram7_run0 := by decide +kernel

private theorem box12906_11_gram7_run : box12906_11_gram6_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210) = box12906_11_gram7_run0 :=
  box12906_11_gram7_run0_eq

def box12906_11_gram7 : Tree 12 := .close 8 0x43203210426363403240214043204210
private theorem box12906_11_gram7_checked : box12906_11_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12906_11_gram7_run (by decide +kernel)

private def box12906_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram6_right.bind (run row12906Orientation.signs 32 0x71637152514276a172a1a2616321213061203210a164516472634263716321636043613276a14361326163212130612032106194916421633261324061402140213061204263914332402140213093644263634032404310))).map Grid.toRows)
private def box12906_11_gram8_run0 : Option (Grid 12) := box12906_11_gram8_run0Rows.map Grid.ofRows
private theorem box12906_11_gram8_run0_eq : (box12906_11_gram6_right.bind (run row12906Orientation.signs 32 0x71637152514276a172a1a2616321213061203210a164516472634263716321636043613276a14361326163212130612032106194916421633261324061402140213061204263914332402140213093644263634032404310)) = box12906_11_gram8_run0 := by decide +kernel

private def box12906_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram8_run0.bind (run row12906Orientation.signs 12 0x71637152514276a172a1a2616321213061203210a1645164))).map Grid.toRows)
private def box12906_11_gram8_run32 : Option (Grid 12) := box12906_11_gram8_run32Rows.map Grid.ofRows
private theorem box12906_11_gram8_run32_eq : (box12906_11_gram8_run0.bind (run row12906Orientation.signs 12 0x71637152514276a172a1a2616321213061203210a1645164)) = box12906_11_gram8_run32 := by decide +kernel

private theorem box12906_11_gram8_run : box12906_11_gram6_right.bind (run row12906Orientation.signs 44 0x71637152514276a172a1a2616321213061203210a164516472634263716321636043613276a14361326163212130612032106194916421633261324061402140213061204263914332402140213093644263634032404310) = box12906_11_gram8_run32 :=
  run_from_eq row12906Orientation.signs 32 12 0x71637152514276a172a1a2616321213061203210a164516472634263716321636043613276a14361326163212130612032106194916421633261324061402140213061204263914332402140213093644263634032404310 box12906_11_gram8_run0_eq (box12906_11_gram8_run32_eq)

def box12906_11_gram8 : Tree 12 := .close 44 0x71637152514276a172a1a2616321213061203210a164516472634263716321636043613276a14361326163212130612032106194916421633261324061402140213061204263914332402140213093644263634032404310
private theorem box12906_11_gram8_checked : box12906_11_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box12906_11_gram8_run (by decide +kernel)

def box12906_11_gram6 : Tree 12 := .split 2 0x63808640 0 4 (62812390290175) box12906_11_gram7 box12906_11_gram8
private theorem box12906_11_gram6_checked : box12906_11_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box12906_11_gram6_run box12906_11_gram6_left_eq box12906_11_gram6_right_eq box12906_11_gram7_checked box12906_11_gram8_checked

private def box12906_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram5_right.bind (run row12906Orientation.signs 2 0x50626320))).map Grid.toRows)
private def box12906_11_gram9_run0 : Option (Grid 12) := box12906_11_gram9_run0Rows.map Grid.ofRows
private theorem box12906_11_gram9_run0_eq : (box12906_11_gram5_right.bind (run row12906Orientation.signs 2 0x50626320)) = box12906_11_gram9_run0 := by decide +kernel

private theorem box12906_11_gram9_run : box12906_11_gram5_right.bind (run row12906Orientation.signs 2 0x50626320) = box12906_11_gram9_run0 :=
  box12906_11_gram9_run0_eq

private def box12906_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram9_run0 0 0 0 4 (62812390290175) false).map Grid.toRows)
private def box12906_11_gram9_left : Option (Grid 12) := box12906_11_gram9_leftRows.map Grid.ofRows
private theorem box12906_11_gram9_left_eq : splitChild? row12906Orientation.signs box12906_11_gram9_run0 0 0 0 4 (62812390290175) false = box12906_11_gram9_left := by decide +kernel

private def box12906_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram9_run0 0 0 0 4 (62812390290175) true).map Grid.toRows)
private def box12906_11_gram9_right : Option (Grid 12) := box12906_11_gram9_rightRows.map Grid.ofRows
private theorem box12906_11_gram9_right_eq : splitChild? row12906Orientation.signs box12906_11_gram9_run0 0 0 0 4 (62812390290175) true = box12906_11_gram9_right := by decide +kernel

private def box12906_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320))).map Grid.toRows)
private def box12906_11_gram10_run0 : Option (Grid 12) := box12906_11_gram10_run0Rows.map Grid.ofRows
private theorem box12906_11_gram10_run0_eq : (box12906_11_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320)) = box12906_11_gram10_run0 := by decide +kernel

private theorem box12906_11_gram10_run : box12906_11_gram9_left.bind (run row12906Orientation.signs 8 0x42104263634021303210639421404320) = box12906_11_gram10_run0 :=
  box12906_11_gram10_run0_eq

def box12906_11_gram10 : Tree 12 := .close 8 0x42104263634021303210639421404320
private theorem box12906_11_gram10_checked : box12906_11_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box12906_11_gram10_run (by decide +kernel)

private def box12906_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram9_right.bind (run row12906Orientation.signs 9 0x214021305320426332404210634063944310))).map Grid.toRows)
private def box12906_11_gram11_run0 : Option (Grid 12) := box12906_11_gram11_run0Rows.map Grid.ofRows
private theorem box12906_11_gram11_run0_eq : (box12906_11_gram9_right.bind (run row12906Orientation.signs 9 0x214021305320426332404210634063944310)) = box12906_11_gram11_run0 := by decide +kernel

private theorem box12906_11_gram11_run : box12906_11_gram9_right.bind (run row12906Orientation.signs 9 0x214021305320426332404210634063944310) = box12906_11_gram11_run0 :=
  box12906_11_gram11_run0_eq

private def box12906_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram11_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box12906_11_gram11_left : Option (Grid 12) := box12906_11_gram11_leftRows.map Grid.ofRows
private theorem box12906_11_gram11_left_eq : splitChild? row12906Orientation.signs box12906_11_gram11_run0 0 0 0 6 (185380471069630) false = box12906_11_gram11_left := by decide +kernel

private def box12906_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram11_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box12906_11_gram11_right : Option (Grid 12) := box12906_11_gram11_rightRows.map Grid.ofRows
private theorem box12906_11_gram11_right_eq : splitChild? row12906Orientation.signs box12906_11_gram11_run0 0 0 0 6 (185380471069630) true = box12906_11_gram11_right := by decide +kernel

private def box12906_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram11_left.bind (run row12906Orientation.signs 32 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a18790849063404320321053a7709595a475a4a564a3649064746342637163a5435342703276a16521402163402140213043203210a36472634263716351425042613276a140212140213043204210321042632140213043203210516442632140213043206120321061944263214021304320321091a690a6a06442632163a06263403240614061204210))).map Grid.toRows)
private def box12906_11_gram12_run0 : Option (Grid 12) := box12906_11_gram12_run0Rows.map Grid.ofRows
private theorem box12906_11_gram12_run0_eq : (box12906_11_gram11_left.bind (run row12906Orientation.signs 32 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a18790849063404320321053a7709595a475a4a564a3649064746342637163a5435342703276a16521402163402140213043203210a36472634263716351425042613276a140212140213043204210321042632140213043203210516442632140213043206120321061944263214021304320321091a690a6a06442632163a06263403240614061204210)) = box12906_11_gram12_run0 := by decide +kernel

private def box12906_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram12_run0.bind (run row12906Orientation.signs 32 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a18790849063404320321053a7709595a475a4a564a3649064746342637163a5435342703276a16521402163402140213043203210a36472634263716351425042613276a1402121402130))).map Grid.toRows)
private def box12906_11_gram12_run32 : Option (Grid 12) := box12906_11_gram12_run32Rows.map Grid.ofRows
private theorem box12906_11_gram12_run32_eq : (box12906_11_gram12_run0.bind (run row12906Orientation.signs 32 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a18790849063404320321053a7709595a475a4a564a3649064746342637163a5435342703276a16521402163402140213043203210a36472634263716351425042613276a1402121402130)) = box12906_11_gram12_run32 := by decide +kernel

private def box12906_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram12_run32.bind (run row12906Orientation.signs 20 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a187908490634043203210))).map Grid.toRows)
private def box12906_11_gram12_run64 : Option (Grid 12) := box12906_11_gram12_run64Rows.map Grid.ofRows
private theorem box12906_11_gram12_run64_eq : (box12906_11_gram12_run32.bind (run row12906Orientation.signs 20 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a187908490634043203210)) = box12906_11_gram12_run64 := by decide +kernel

private theorem box12906_11_gram12_run : box12906_11_gram11_left.bind (run row12906Orientation.signs 84 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a18790849063404320321053a7709595a475a4a564a3649064746342637163a5435342703276a16521402163402140213043203210a36472634263716351425042613276a140212140213043204210321042632140213043203210516442632140213043206120321061944263214021304320321091a690a6a06442632163a06263403240614061204210) = box12906_11_gram12_run64 :=
  run_from_eq row12906Orientation.signs 32 52 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a18790849063404320321053a7709595a475a4a564a3649064746342637163a5435342703276a16521402163402140213043203210a36472634263716351425042613276a140212140213043204210321042632140213043203210516442632140213043206120321061944263214021304320321091a690a6a06442632163a06263403240614061204210 box12906_11_gram12_run0_eq (run_from_eq row12906Orientation.signs 32 20 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a18790849063404320321053a7709595a475a4a564a3649064746342637163a5435342703276a16521402163402140213043203210a36472634263716351425042613276a1402121402130 box12906_11_gram12_run32_eq (box12906_11_gram12_run64_eq))

def box12906_11_gram12 : Tree 12 := .close 84 0x53b8b39885b7b38787b5b97595a485a475a4a564936453647463653276a18790849063404320321053a7709595a475a4a564a3649064746342637163a5435342703276a16521402163402140213043203210a36472634263716351425042613276a140212140213043204210321042632140213043203210516442632140213043206120321061944263214021304320321091a690a6a06442632163a06263403240614061204210
private theorem box12906_11_gram12_checked : box12906_11_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box12906_11_gram12_run (by decide +kernel)

private def box12906_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram11_right.bind (run row12906Orientation.signs 13 0xa26365923240421092a621303240421021305364324063204210))).map Grid.toRows)
private def box12906_11_gram13_run0 : Option (Grid 12) := box12906_11_gram13_run0Rows.map Grid.ofRows
private theorem box12906_11_gram13_run0_eq : (box12906_11_gram11_right.bind (run row12906Orientation.signs 13 0xa26365923240421092a621303240421021305364324063204210)) = box12906_11_gram13_run0 := by decide +kernel

private theorem box12906_11_gram13_run : box12906_11_gram11_right.bind (run row12906Orientation.signs 13 0xa26365923240421092a621303240421021305364324063204210) = box12906_11_gram13_run0 :=
  box12906_11_gram13_run0_eq

private def box12906_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram13_run0 0 0 0 4 (81470600232713) false).map Grid.toRows)
private def box12906_11_gram13_left : Option (Grid 12) := box12906_11_gram13_leftRows.map Grid.ofRows
private theorem box12906_11_gram13_left_eq : splitChild? row12906Orientation.signs box12906_11_gram13_run0 0 0 0 4 (81470600232713) false = box12906_11_gram13_left := by decide +kernel

private def box12906_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_11_gram13_run0 0 0 0 4 (81470600232713) true).map Grid.toRows)
private def box12906_11_gram13_right : Option (Grid 12) := box12906_11_gram13_rightRows.map Grid.ofRows
private theorem box12906_11_gram13_right_eq : splitChild? row12906Orientation.signs box12906_11_gram13_run0 0 0 0 4 (81470600232713) true = box12906_11_gram13_right := by decide +kernel

private def box12906_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram13_left.bind (run row12906Orientation.signs 11 0x20646032634032404320421042636032634032402130))).map Grid.toRows)
private def box12906_11_gram14_run0 : Option (Grid 12) := box12906_11_gram14_run0Rows.map Grid.ofRows
private theorem box12906_11_gram14_run0_eq : (box12906_11_gram13_left.bind (run row12906Orientation.signs 11 0x20646032634032404320421042636032634032402130)) = box12906_11_gram14_run0 := by decide +kernel

private theorem box12906_11_gram14_run : box12906_11_gram13_left.bind (run row12906Orientation.signs 11 0x20646032634032404320421042636032634032402130) = box12906_11_gram14_run0 :=
  box12906_11_gram14_run0_eq

def box12906_11_gram14 : Tree 12 := .close 11 0x20646032634032404320421042636032634032402130
private theorem box12906_11_gram14_checked : box12906_11_gram14.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box12906_11_gram14_run (by decide +kernel)

private def box12906_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram13_right.bind (run row12906Orientation.signs 32 0x20644253324053a7a564425365323240421053a7a564536465323240213042105397956465327590534032402130421053a79564a543506265327590534032402130421070a350626532534032402130a394a3649364a064906442639043a062634032404310))).map Grid.toRows)
private def box12906_11_gram15_run0 : Option (Grid 12) := box12906_11_gram15_run0Rows.map Grid.ofRows
private theorem box12906_11_gram15_run0_eq : (box12906_11_gram13_right.bind (run row12906Orientation.signs 32 0x20644253324053a7a564425365323240421053a7a564536465323240213042105397956465327590534032402130421053a79564a543506265327590534032402130421070a350626532534032402130a394a3649364a064906442639043a062634032404310)) = box12906_11_gram15_run0 := by decide +kernel

private def box12906_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram15_run0.bind (run row12906Orientation.signs 19 0x20644253324053a7a564425365323240421053a7a56453646532324021304210539795646532))).map Grid.toRows)
private def box12906_11_gram15_run32 : Option (Grid 12) := box12906_11_gram15_run32Rows.map Grid.ofRows
private theorem box12906_11_gram15_run32_eq : (box12906_11_gram15_run0.bind (run row12906Orientation.signs 19 0x20644253324053a7a564425365323240421053a7a56453646532324021304210539795646532)) = box12906_11_gram15_run32 := by decide +kernel

private theorem box12906_11_gram15_run : box12906_11_gram13_right.bind (run row12906Orientation.signs 51 0x20644253324053a7a564425365323240421053a7a564536465323240213042105397956465327590534032402130421053a79564a543506265327590534032402130421070a350626532534032402130a394a3649364a064906442639043a062634032404310) = box12906_11_gram15_run32 :=
  run_from_eq row12906Orientation.signs 32 19 0x20644253324053a7a564425365323240421053a7a564536465323240213042105397956465327590534032402130421053a79564a543506265327590534032402130421070a350626532534032402130a394a3649364a064906442639043a062634032404310 box12906_11_gram15_run0_eq (box12906_11_gram15_run32_eq)

def box12906_11_gram15 : Tree 12 := .close 51 0x20644253324053a7a564425365323240421053a7a564536465323240213042105397956465327590534032402130421053a79564a543506265327590534032402130421070a350626532534032402130a394a3649364a064906442639043a062634032404310
private theorem box12906_11_gram15_checked : box12906_11_gram15.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box12906_11_gram15_run (by decide +kernel)

def box12906_11_gram13 : Tree 12 := .split 13 0xa26365923240421092a621303240421021305364324063204210 0 4 (81470600232713) box12906_11_gram14 box12906_11_gram15
private theorem box12906_11_gram13_checked : box12906_11_gram13.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box12906_11_gram13_run box12906_11_gram13_left_eq box12906_11_gram13_right_eq box12906_11_gram14_checked box12906_11_gram15_checked

def box12906_11_gram11 : Tree 12 := .split 9 0x214021305320426332404210634063944310 0 6 (185380471069630) box12906_11_gram12 box12906_11_gram13
private theorem box12906_11_gram11_checked : box12906_11_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box12906_11_gram11_run box12906_11_gram11_left_eq box12906_11_gram11_right_eq box12906_11_gram12_checked box12906_11_gram13_checked

def box12906_11_gram9 : Tree 12 := .split 2 0x50626320 0 4 (62812390290175) box12906_11_gram10 box12906_11_gram11
private theorem box12906_11_gram9_checked : box12906_11_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box12906_11_gram9_run box12906_11_gram9_left_eq box12906_11_gram9_right_eq box12906_11_gram10_checked box12906_11_gram11_checked

def box12906_11_gram5 : Tree 12 := .split 0 0x0 0 6 (162539828117554) box12906_11_gram6 box12906_11_gram9
private theorem box12906_11_gram5_checked : box12906_11_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box12906_11_gram5_run box12906_11_gram5_left_eq box12906_11_gram5_right_eq box12906_11_gram6_checked box12906_11_gram9_checked

private def box12906_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram4_right.bind (run row12906Orientation.signs 32 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394a0949364a54350429041403175909340534032402130421070a342635042634032402130612043104210a3946394a094936490644263904353629041403193406340324021304310421063944263634190414031934063403240213043104210a064426391439041403163403240213043106394914340313240431040314310))).map Grid.toRows)
private def box12906_11_gram16_run0 : Option (Grid 12) := box12906_11_gram16_run0Rows.map Grid.ofRows
private theorem box12906_11_gram16_run0_eq : (box12906_11_gram4_right.bind (run row12906Orientation.signs 32 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394a0949364a54350429041403175909340534032402130421070a342635042634032402130612043104210a3946394a094936490644263904353629041403193406340324021304310421063944263634190414031934063403240213043104210a064426391439041403163403240213043106394914340313240431040314310)) = box12906_11_gram16_run0 := by decide +kernel

private def box12906_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram16_run0.bind (run row12906Orientation.signs 32 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394a0949364a54350429041403175909340534032402130421070a342635042634032402130612043104210a3946394a09493649064426390435362904140319340))).map Grid.toRows)
private def box12906_11_gram16_run32 : Option (Grid 12) := box12906_11_gram16_run32Rows.map Grid.ofRows
private theorem box12906_11_gram16_run32_eq : (box12906_11_gram16_run0.bind (run row12906Orientation.signs 32 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394a0949364a54350429041403175909340534032402130421070a342635042634032402130612043104210a3946394a09493649064426390435362904140319340)) = box12906_11_gram16_run32 := by decide +kernel

private def box12906_11_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram16_run32.bind (run row12906Orientation.signs 32 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394))).map Grid.toRows)
private def box12906_11_gram16_run64 : Option (Grid 12) := box12906_11_gram16_run64Rows.map Grid.ofRows
private theorem box12906_11_gram16_run64_eq : (box12906_11_gram16_run32.bind (run row12906Orientation.signs 32 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394)) = box12906_11_gram16_run64 := by decide +kernel

private def box12906_11_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_11_gram16_run64.bind (run row12906Orientation.signs 11 0x2064425360436342324053a7a394a564425365324031))).map Grid.toRows)
private def box12906_11_gram16_run96 : Option (Grid 12) := box12906_11_gram16_run96Rows.map Grid.ofRows
private theorem box12906_11_gram16_run96_eq : (box12906_11_gram16_run64.bind (run row12906Orientation.signs 11 0x2064425360436342324053a7a394a564425365324031)) = box12906_11_gram16_run96 := by decide +kernel

private theorem box12906_11_gram16_run : box12906_11_gram4_right.bind (run row12906Orientation.signs 107 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394a0949364a54350429041403175909340534032402130421070a342635042634032402130612043104210a3946394a094936490644263904353629041403193406340324021304310421063944263634190414031934063403240213043104210a064426391439041403163403240213043106394914340313240431040314310) = box12906_11_gram16_run96 :=
  run_from_eq row12906Orientation.signs 32 75 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394a0949364a54350429041403175909340534032402130421070a342635042634032402130612043104210a3946394a094936490644263904353629041403193406340324021304310421063944263634190414031934063403240213043104210a064426391439041403163403240213043106394914340313240431040314310 box12906_11_gram16_run0_eq (run_from_eq row12906Orientation.signs 32 43 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394a0949364a54350429041403175909340534032402130421070a342635042634032402130612043104210a3946394a09493649064426390435362904140319340 box12906_11_gram16_run32_eq (run_from_eq row12906Orientation.signs 32 11 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394 box12906_11_gram16_run64_eq (box12906_11_gram16_run96_eq)))

def box12906_11_gram16 : Tree 12 := .close 107 0x2064425360436342324053a7a394a56442536532403163217590934063403240214021304310421053a795a4a394a564906470a34263a54350426532904140317590934063405340324021304310421053a7a3946394a0949364a54350429041403175909340534032402130421070a342635042634032402130612043104210a3946394a094936490644263904353629041403193406340324021304310421063944263634190414031934063403240213043104210a064426391439041403163403240213043106394914340313240431040314310
private theorem box12906_11_gram16_checked : box12906_11_gram16.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_11_gram16_run (by decide +kernel)

def box12906_11_gram4 : Tree 12 := .split 1 0x6320 0 4 (100128810175252) box12906_11_gram5 box12906_11_gram16
private theorem box12906_11_gram4_checked : box12906_11_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_11_gram4_run box12906_11_gram4_left_eq box12906_11_gram4_right_eq box12906_11_gram5_checked box12906_11_gram16_checked

def box12906_11_gram0 : Tree 12 := .split 10 0x65922130321021303210429561a4a56440312130 0 6 (116858542213402) box12906_11_gram1 box12906_11_gram4
private theorem box12906_11_gram0_checked : box12906_11_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_11_start = true :=
  Tree.checkToFrom_split_eq box12906_11_gram0_run box12906_11_gram0_left_eq box12906_11_gram0_right_eq box12906_11_gram1_checked box12906_11_gram4_checked

def box12906_11 : CoherenceTree 12 := .box box12906_11_gram0

theorem box12906_11_checked : box12906_11.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12906_11_gram0)
    box12906_11_start_eq box12906_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
