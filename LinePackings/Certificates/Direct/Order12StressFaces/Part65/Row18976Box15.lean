module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18976_15_start : Option (Grid 12) := box18976_15_startRows.map Grid.ofRows
private theorem box18976_15_start_eq : (some (angleStart row18976Pattern row18976Cuts (209329421742506, 209698857649439))) = box18976_15_start := by decide +kernel

private def box18976_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_start.bind (run row18976Orientation.signs 3 0x65a254b12130))).map Grid.toRows)
private def box18976_15_gram0_run0 : Option (Grid 12) := box18976_15_gram0_run0Rows.map Grid.ofRows
private theorem box18976_15_gram0_run0_eq : (box18976_15_start.bind (run row18976Orientation.signs 3 0x65a254b12130)) = box18976_15_gram0_run0 := by decide +kernel

private theorem box18976_15_gram0_run : box18976_15_start.bind (run row18976Orientation.signs 3 0x65a254b12130) = box18976_15_gram0_run0 :=
  box18976_15_gram0_run0_eq

private def box18976_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram0_run0 0 0 4 5 (117282897398217) false).map Grid.toRows)
private def box18976_15_gram0_left : Option (Grid 12) := box18976_15_gram0_leftRows.map Grid.ofRows
private theorem box18976_15_gram0_left_eq : splitChild? row18976Orientation.signs box18976_15_gram0_run0 0 0 4 5 (117282897398217) false = box18976_15_gram0_left := by decide +kernel

private def box18976_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram0_run0 0 0 4 5 (117282897398217) true).map Grid.toRows)
private def box18976_15_gram0_right : Option (Grid 12) := box18976_15_gram0_rightRows.map Grid.ofRows
private theorem box18976_15_gram0_right_eq : splitChild? row18976Orientation.signs box18976_15_gram0_run0 0 0 4 5 (117282897398217) true = box18976_15_gram0_right := by decide +kernel

private def box18976_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram0_left.bind (run row18976Orientation.signs 18 0x213032102153213032102153213032102153213032102153213032102153435121303210))).map Grid.toRows)
private def box18976_15_gram1_run0 : Option (Grid 12) := box18976_15_gram1_run0Rows.map Grid.ofRows
private theorem box18976_15_gram1_run0_eq : (box18976_15_gram0_left.bind (run row18976Orientation.signs 18 0x213032102153213032102153213032102153213032102153213032102153435121303210)) = box18976_15_gram1_run0 := by decide +kernel

private theorem box18976_15_gram1_run : box18976_15_gram0_left.bind (run row18976Orientation.signs 18 0x213032102153213032102153213032102153213032102153213032102153435121303210) = box18976_15_gram1_run0 :=
  box18976_15_gram1_run0_eq

private def box18976_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram1_run0 0 0 3 4 (147997480890152) false).map Grid.toRows)
private def box18976_15_gram1_left : Option (Grid 12) := box18976_15_gram1_leftRows.map Grid.ofRows
private theorem box18976_15_gram1_left_eq : splitChild? row18976Orientation.signs box18976_15_gram1_run0 0 0 3 4 (147997480890152) false = box18976_15_gram1_left := by decide +kernel

private def box18976_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram1_run0 0 0 3 4 (147997480890152) true).map Grid.toRows)
private def box18976_15_gram1_right : Option (Grid 12) := box18976_15_gram1_rightRows.map Grid.ofRows
private theorem box18976_15_gram1_right_eq : splitChild? row18976Orientation.signs box18976_15_gram1_run0 0 0 3 4 (147997480890152) true = box18976_15_gram1_right := by decide +kernel

private def box18976_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram1_left.bind (run row18976Orientation.signs 9 0x213032106453215365323210215353415431))).map Grid.toRows)
private def box18976_15_gram2_run0 : Option (Grid 12) := box18976_15_gram2_run0Rows.map Grid.ofRows
private theorem box18976_15_gram2_run0_eq : (box18976_15_gram1_left.bind (run row18976Orientation.signs 9 0x213032106453215365323210215353415431)) = box18976_15_gram2_run0 := by decide +kernel

private theorem box18976_15_gram2_run : box18976_15_gram1_left.bind (run row18976Orientation.signs 9 0x213032106453215365323210215353415431) = box18976_15_gram2_run0 :=
  box18976_15_gram2_run0_eq

private def box18976_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram2_run0 0 0 3 4 (117146792510508) false).map Grid.toRows)
private def box18976_15_gram2_left : Option (Grid 12) := box18976_15_gram2_leftRows.map Grid.ofRows
private theorem box18976_15_gram2_left_eq : splitChild? row18976Orientation.signs box18976_15_gram2_run0 0 0 3 4 (117146792510508) false = box18976_15_gram2_left := by decide +kernel

private def box18976_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram2_run0 0 0 3 4 (117146792510508) true).map Grid.toRows)
private def box18976_15_gram2_right : Option (Grid 12) := box18976_15_gram2_rightRows.map Grid.ofRows
private theorem box18976_15_gram2_right_eq : splitChild? row18976Orientation.signs box18976_15_gram2_run0 0 0 3 4 (117146792510508) true = box18976_15_gram2_right := by decide +kernel

private def box18976_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram2_left.bind (run row18976Orientation.signs 10 0x5062503160846453654350436532534154314031))).map Grid.toRows)
private def box18976_15_gram3_run0 : Option (Grid 12) := box18976_15_gram3_run0Rows.map Grid.ofRows
private theorem box18976_15_gram3_run0_eq : (box18976_15_gram2_left.bind (run row18976Orientation.signs 10 0x5062503160846453654350436532534154314031)) = box18976_15_gram3_run0 := by decide +kernel

private theorem box18976_15_gram3_run : box18976_15_gram2_left.bind (run row18976Orientation.signs 10 0x5062503160846453654350436532534154314031) = box18976_15_gram3_run0 :=
  box18976_15_gram3_run0_eq

def box18976_15_gram3 : Tree 12 := .close 10 0x5062503160846453654350436532534154314031
private theorem box18976_15_gram3_checked : box18976_15_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box18976_15_gram3_run (by decide +kernel)

private def box18976_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram2_right.bind (run row18976Orientation.signs 32 0x6143436263426132326164314231632121303210618442632163613232616431423121303210618463542163653261326431213032106184216361326431213032106184216361326431213032106184216364536532613221303210618421636453653261322130321061842163645365326132213061203210216321306120321061846084216364536532603221306120321021632130612032106184608464532153814365326032403121303210))).map Grid.toRows)
private def box18976_15_gram4_run0 : Option (Grid 12) := box18976_15_gram4_run0Rows.map Grid.ofRows
private theorem box18976_15_gram4_run0_eq : (box18976_15_gram2_right.bind (run row18976Orientation.signs 32 0x6143436263426132326164314231632121303210618442632163613232616431423121303210618463542163653261326431213032106184216361326431213032106184216361326431213032106184216364536532613221303210618421636453653261322130321061842163645365326132213061203210216321306120321061846084216364536532603221306120321021632130612032106184608464532153814365326032403121303210)) = box18976_15_gram4_run0 := by decide +kernel

private def box18976_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram4_run0.bind (run row18976Orientation.signs 32 0x61434362634261323261643142316321213032106184426321636132326164314231213032106184635421636532613264312130321061842163613264312130321061842163613264312130321061842163645365326132213032106184216364536532613221303210618421636453))).map Grid.toRows)
private def box18976_15_gram4_run32 : Option (Grid 12) := box18976_15_gram4_run32Rows.map Grid.ofRows
private theorem box18976_15_gram4_run32_eq : (box18976_15_gram4_run0.bind (run row18976Orientation.signs 32 0x61434362634261323261643142316321213032106184426321636132326164314231213032106184635421636532613264312130321061842163613264312130321061842163613264312130321061842163645365326132213032106184216364536532613221303210618421636453)) = box18976_15_gram4_run32 := by decide +kernel

private def box18976_15_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram4_run32.bind (run row18976Orientation.signs 24 0x614343626342613232616431423163212130321061844263216361323261643142312130321061846354216365326132))).map Grid.toRows)
private def box18976_15_gram4_run64 : Option (Grid 12) := box18976_15_gram4_run64Rows.map Grid.ofRows
private theorem box18976_15_gram4_run64_eq : (box18976_15_gram4_run32.bind (run row18976Orientation.signs 24 0x614343626342613232616431423163212130321061844263216361323261643142312130321061846354216365326132)) = box18976_15_gram4_run64 := by decide +kernel

private theorem box18976_15_gram4_run : box18976_15_gram2_right.bind (run row18976Orientation.signs 88 0x6143436263426132326164314231632121303210618442632163613232616431423121303210618463542163653261326431213032106184216361326431213032106184216361326431213032106184216364536532613221303210618421636453653261322130321061842163645365326132213061203210216321306120321061846084216364536532603221306120321021632130612032106184608464532153814365326032403121303210) = box18976_15_gram4_run64 :=
  run_from_eq row18976Orientation.signs 32 56 0x6143436263426132326164314231632121303210618442632163613232616431423121303210618463542163653261326431213032106184216361326431213032106184216361326431213032106184216364536532613221303210618421636453653261322130321061842163645365326132213061203210216321306120321061846084216364536532603221306120321021632130612032106184608464532153814365326032403121303210 box18976_15_gram4_run0_eq (run_from_eq row18976Orientation.signs 32 24 0x61434362634261323261643142316321213032106184426321636132326164314231213032106184635421636532613264312130321061842163613264312130321061842163613264312130321061842163645365326132213032106184216364536532613221303210618421636453 box18976_15_gram4_run32_eq (box18976_15_gram4_run64_eq))

def box18976_15_gram4 : Tree 12 := .close 88 0x6143436263426132326164314231632121303210618442632163613232616431423121303210618463542163653261326431213032106184216361326431213032106184216361326431213032106184216364536532613221303210618421636453653261322130321061842163645365326132213061203210216321306120321061846084216364536532603221306120321021632130612032106184608464532153814365326032403121303210
private theorem box18976_15_gram4_checked : box18976_15_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box18976_15_gram4_run (by decide +kernel)

def box18976_15_gram2 : Tree 12 := .split 9 0x213032106453215365323210215353415431 3 4 (117146792510508) box18976_15_gram3 box18976_15_gram4
private theorem box18976_15_gram2_checked : box18976_15_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box18976_15_gram2_run box18976_15_gram2_left_eq box18976_15_gram2_right_eq box18976_15_gram3_checked box18976_15_gram4_checked

private theorem box18976_15_gram5_run : box18976_15_gram1_right.bind (run row18976Orientation.signs 0 0x0) = box18976_15_gram1_right :=
  run_from_zero row18976Orientation.signs 0 box18976_15_gram1_right

private def box18976_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram1_right 0 0 4 5 (75518390487554) false).map Grid.toRows)
private def box18976_15_gram5_left : Option (Grid 12) := box18976_15_gram5_leftRows.map Grid.ofRows
private theorem box18976_15_gram5_left_eq : splitChild? row18976Orientation.signs box18976_15_gram1_right 0 0 4 5 (75518390487554) false = box18976_15_gram5_left := by decide +kernel

private def box18976_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram1_right 0 0 4 5 (75518390487554) true).map Grid.toRows)
private def box18976_15_gram5_right : Option (Grid 12) := box18976_15_gram5_rightRows.map Grid.ofRows
private theorem box18976_15_gram5_right_eq : splitChild? row18976Orientation.signs box18976_15_gram1_right 0 0 4 5 (75518390487554) true = box18976_15_gram5_right := by decide +kernel

private theorem box18976_15_gram6_run : box18976_15_gram5_left.bind (run row18976Orientation.signs 0 0x0) = box18976_15_gram5_left :=
  run_from_zero row18976Orientation.signs 0 box18976_15_gram5_left

private def box18976_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram5_left 0 0 3 4 (178848169269795) false).map Grid.toRows)
private def box18976_15_gram6_left : Option (Grid 12) := box18976_15_gram6_leftRows.map Grid.ofRows
private theorem box18976_15_gram6_left_eq : splitChild? row18976Orientation.signs box18976_15_gram5_left 0 0 3 4 (178848169269795) false = box18976_15_gram6_left := by decide +kernel

private def box18976_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram5_left 0 0 3 4 (178848169269795) true).map Grid.toRows)
private def box18976_15_gram6_right : Option (Grid 12) := box18976_15_gram6_rightRows.map Grid.ofRows
private theorem box18976_15_gram6_right_eq : splitChild? row18976Orientation.signs box18976_15_gram5_left 0 0 3 4 (178848169269795) true = box18976_15_gram6_right := by decide +kernel

private def box18976_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram6_left.bind (run row18976Orientation.signs 32 0x3251213032105364216364536532213061203210608463542163645365325341543121306120321061846084635464532153653260325341543181402130321021538143534154314031))).map Grid.toRows)
private def box18976_15_gram7_run0 : Option (Grid 12) := box18976_15_gram7_run0Rows.map Grid.ofRows
private theorem box18976_15_gram7_run0_eq : (box18976_15_gram6_left.bind (run row18976Orientation.signs 32 0x3251213032105364216364536532213061203210608463542163645365325341543121306120321061846084635464532153653260325341543181402130321021538143534154314031)) = box18976_15_gram7_run0 := by decide +kernel

private def box18976_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram7_run0.bind (run row18976Orientation.signs 5 0x32512130321053642163))).map Grid.toRows)
private def box18976_15_gram7_run32 : Option (Grid 12) := box18976_15_gram7_run32Rows.map Grid.ofRows
private theorem box18976_15_gram7_run32_eq : (box18976_15_gram7_run0.bind (run row18976Orientation.signs 5 0x32512130321053642163)) = box18976_15_gram7_run32 := by decide +kernel

private theorem box18976_15_gram7_run : box18976_15_gram6_left.bind (run row18976Orientation.signs 37 0x3251213032105364216364536532213061203210608463542163645365325341543121306120321061846084635464532153653260325341543181402130321021538143534154314031) = box18976_15_gram7_run32 :=
  run_from_eq row18976Orientation.signs 32 5 0x3251213032105364216364536532213061203210608463542163645365325341543121306120321061846084635464532153653260325341543181402130321021538143534154314031 box18976_15_gram7_run0_eq (box18976_15_gram7_run32_eq)

def box18976_15_gram7 : Tree 12 := .close 37 0x3251213032105364216364536532213061203210608463542163645365325341543121306120321061846084635464532153653260325341543181402130321021538143534154314031
private theorem box18976_15_gram7_checked : box18976_15_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box18976_15_gram7_run (by decide +kernel)

private def box18976_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram6_right.bind (run row18976Orientation.signs 3 0x748387b18140))).map Grid.toRows)
private def box18976_15_gram8_run0 : Option (Grid 12) := box18976_15_gram8_run0Rows.map Grid.ofRows
private theorem box18976_15_gram8_run0_eq : (box18976_15_gram6_right.bind (run row18976Orientation.signs 3 0x748387b18140)) = box18976_15_gram8_run0 := by decide +kernel

private theorem box18976_15_gram8_run : box18976_15_gram6_right.bind (run row18976Orientation.signs 3 0x748387b18140) = box18976_15_gram8_run0 :=
  box18976_15_gram8_run0_eq

private def box18976_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram8_run0 0 0 4 5 (54636137032223) false).map Grid.toRows)
private def box18976_15_gram8_left : Option (Grid 12) := box18976_15_gram8_leftRows.map Grid.ofRows
private theorem box18976_15_gram8_left_eq : splitChild? row18976Orientation.signs box18976_15_gram8_run0 0 0 4 5 (54636137032223) false = box18976_15_gram8_left := by decide +kernel

private def box18976_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram8_run0 0 0 4 5 (54636137032223) true).map Grid.toRows)
private def box18976_15_gram8_right : Option (Grid 12) := box18976_15_gram8_rightRows.map Grid.ofRows
private theorem box18976_15_gram8_right_eq : splitChild? row18976Orientation.signs box18976_15_gram8_run0 0 0 4 5 (54636137032223) true = box18976_15_gram8_right := by decide +kernel

private def box18976_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram8_left.bind (run row18976Orientation.signs 18 0xa3b7b3a795a4ba5470a3a453a051a3b7a154a453a4b5ba7575b46594b354645375415041))).map Grid.toRows)
private def box18976_15_gram9_run0 : Option (Grid 12) := box18976_15_gram9_run0Rows.map Grid.ofRows
private theorem box18976_15_gram9_run0_eq : (box18976_15_gram8_left.bind (run row18976Orientation.signs 18 0xa3b7b3a795a4ba5470a3a453a051a3b7a154a453a4b5ba7575b46594b354645375415041)) = box18976_15_gram9_run0 := by decide +kernel

private theorem box18976_15_gram9_run : box18976_15_gram8_left.bind (run row18976Orientation.signs 18 0xa3b7b3a795a4ba5470a3a453a051a3b7a154a453a4b5ba7575b46594b354645375415041) = box18976_15_gram9_run0 :=
  box18976_15_gram9_run0_eq

private def box18976_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram9_run0 0 0 3 4 (194273513459617) false).map Grid.toRows)
private def box18976_15_gram9_left : Option (Grid 12) := box18976_15_gram9_leftRows.map Grid.ofRows
private theorem box18976_15_gram9_left_eq : splitChild? row18976Orientation.signs box18976_15_gram9_run0 0 0 3 4 (194273513459617) false = box18976_15_gram9_left := by decide +kernel

private def box18976_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram9_run0 0 0 3 4 (194273513459617) true).map Grid.toRows)
private def box18976_15_gram9_right : Option (Grid 12) := box18976_15_gram9_rightRows.map Grid.ofRows
private theorem box18976_15_gram9_right_eq : splitChild? row18976Orientation.signs box18976_15_gram9_run0 0 0 3 4 (194273513459617) true = box18976_15_gram9_right := by decide +kernel

private def box18976_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram9_left.bind (run row18976Orientation.signs 10 0x6584856485636453654365326354645365325341))).map Grid.toRows)
private def box18976_15_gram10_run0 : Option (Grid 12) := box18976_15_gram10_run0Rows.map Grid.ofRows
private theorem box18976_15_gram10_run0_eq : (box18976_15_gram9_left.bind (run row18976Orientation.signs 10 0x6584856485636453654365326354645365325341)) = box18976_15_gram10_run0 := by decide +kernel

private theorem box18976_15_gram10_run : box18976_15_gram9_left.bind (run row18976Orientation.signs 10 0x6584856485636453654365326354645365325341) = box18976_15_gram10_run0 :=
  box18976_15_gram10_run0_eq

def box18976_15_gram10 : Tree 12 := .close 10 0x6584856485636453654365326354645365325341
private theorem box18976_15_gram10_checked : box18976_15_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box18976_15_gram10_run (by decide +kernel)

private def box18976_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram9_right.bind (run row18976Orientation.signs 32 0x6084807364537053605240525042653287b170414231874042a953a7429674a5b1a575b4659470a374839263a16364536532a05170418140743087103210b4a574a575b495a4a6946184a3549354a1547483a4536453215381438043653253417041403187407430))).map Grid.toRows)
private def box18976_15_gram11_run0 : Option (Grid 12) := box18976_15_gram11_run0Rows.map Grid.ofRows
private theorem box18976_15_gram11_run0_eq : (box18976_15_gram9_right.bind (run row18976Orientation.signs 32 0x6084807364537053605240525042653287b170414231874042a953a7429674a5b1a575b4659470a374839263a16364536532a05170418140743087103210b4a574a575b495a4a6946184a3549354a1547483a4536453215381438043653253417041403187407430)) = box18976_15_gram11_run0 := by decide +kernel

private def box18976_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram11_run0.bind (run row18976Orientation.signs 20 0x6084807364537053605240525042653287b170414231874042a953a7429674a5b1a575b4659470a3))).map Grid.toRows)
private def box18976_15_gram11_run32 : Option (Grid 12) := box18976_15_gram11_run32Rows.map Grid.ofRows
private theorem box18976_15_gram11_run32_eq : (box18976_15_gram11_run0.bind (run row18976Orientation.signs 20 0x6084807364537053605240525042653287b170414231874042a953a7429674a5b1a575b4659470a3)) = box18976_15_gram11_run32 := by decide +kernel

private theorem box18976_15_gram11_run : box18976_15_gram9_right.bind (run row18976Orientation.signs 52 0x6084807364537053605240525042653287b170414231874042a953a7429674a5b1a575b4659470a374839263a16364536532a05170418140743087103210b4a574a575b495a4a6946184a3549354a1547483a4536453215381438043653253417041403187407430) = box18976_15_gram11_run32 :=
  run_from_eq row18976Orientation.signs 32 20 0x6084807364537053605240525042653287b170414231874042a953a7429674a5b1a575b4659470a374839263a16364536532a05170418140743087103210b4a574a575b495a4a6946184a3549354a1547483a4536453215381438043653253417041403187407430 box18976_15_gram11_run0_eq (box18976_15_gram11_run32_eq)

def box18976_15_gram11 : Tree 12 := .close 52 0x6084807364537053605240525042653287b170414231874042a953a7429674a5b1a575b4659470a374839263a16364536532a05170418140743087103210b4a574a575b495a4a6946184a3549354a1547483a4536453215381438043653253417041403187407430
private theorem box18976_15_gram11_checked : box18976_15_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box18976_15_gram11_run (by decide +kernel)

def box18976_15_gram9 : Tree 12 := .split 18 0xa3b7b3a795a4ba5470a3a453a051a3b7a154a453a4b5ba7575b46594b354645375415041 3 4 (194273513459617) box18976_15_gram10 box18976_15_gram11
private theorem box18976_15_gram9_checked : box18976_15_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box18976_15_gram9_run box18976_15_gram9_left_eq box18976_15_gram9_right_eq box18976_15_gram10_checked box18976_15_gram11_checked

private def box18976_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram8_right.bind (run row18976Orientation.signs 2 0x21535341))).map Grid.toRows)
private def box18976_15_gram12_run0 : Option (Grid 12) := box18976_15_gram12_run0Rows.map Grid.ofRows
private theorem box18976_15_gram12_run0_eq : (box18976_15_gram8_right.bind (run row18976Orientation.signs 2 0x21535341)) = box18976_15_gram12_run0 := by decide +kernel

private theorem box18976_15_gram12_run : box18976_15_gram8_right.bind (run row18976Orientation.signs 2 0x21535341) = box18976_15_gram12_run0 :=
  box18976_15_gram12_run0_eq

private def box18976_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram12_run0 0 0 3 4 (194273513459617) false).map Grid.toRows)
private def box18976_15_gram12_left : Option (Grid 12) := box18976_15_gram12_leftRows.map Grid.ofRows
private theorem box18976_15_gram12_left_eq : splitChild? row18976Orientation.signs box18976_15_gram12_run0 0 0 3 4 (194273513459617) false = box18976_15_gram12_left := by decide +kernel

private def box18976_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram12_run0 0 0 3 4 (194273513459617) true).map Grid.toRows)
private def box18976_15_gram12_right : Option (Grid 12) := box18976_15_gram12_rightRows.map Grid.ofRows
private theorem box18976_15_gram12_right_eq : splitChild? row18976Orientation.signs box18976_15_gram12_run0 0 0 3 4 (194273513459617) true = box18976_15_gram12_right := by decide +kernel

private def box18976_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram12_left.bind (run row18976Orientation.signs 21 0x632121306120321061842163814021306320612032106184608464532153814380436532603253414031))).map Grid.toRows)
private def box18976_15_gram13_run0 : Option (Grid 12) := box18976_15_gram13_run0Rows.map Grid.ofRows
private theorem box18976_15_gram13_run0_eq : (box18976_15_gram12_left.bind (run row18976Orientation.signs 21 0x632121306120321061842163814021306320612032106184608464532153814380436532603253414031)) = box18976_15_gram13_run0 := by decide +kernel

private theorem box18976_15_gram13_run : box18976_15_gram12_left.bind (run row18976Orientation.signs 21 0x632121306120321061842163814021306320612032106184608464532153814380436532603253414031) = box18976_15_gram13_run0 :=
  box18976_15_gram13_run0_eq

def box18976_15_gram13 : Tree 12 := .close 21 0x632121306120321061842163814021306320612032106184608464532153814380436532603253414031
private theorem box18976_15_gram13_checked : box18976_15_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box18976_15_gram13_run (by decide +kernel)

private def box18976_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram12_right.bind (run row18976Orientation.signs 24 0x816363212130321021636132213032106184215381402130612032106084645321538143804365325341403121303210))).map Grid.toRows)
private def box18976_15_gram14_run0 : Option (Grid 12) := box18976_15_gram14_run0Rows.map Grid.ofRows
private theorem box18976_15_gram14_run0_eq : (box18976_15_gram12_right.bind (run row18976Orientation.signs 24 0x816363212130321021636132213032106184215381402130612032106084645321538143804365325341403121303210)) = box18976_15_gram14_run0 := by decide +kernel

private theorem box18976_15_gram14_run : box18976_15_gram12_right.bind (run row18976Orientation.signs 24 0x816363212130321021636132213032106184215381402130612032106084645321538143804365325341403121303210) = box18976_15_gram14_run0 :=
  box18976_15_gram14_run0_eq

def box18976_15_gram14 : Tree 12 := .close 24 0x816363212130321021636132213032106184215381402130612032106084645321538143804365325341403121303210
private theorem box18976_15_gram14_checked : box18976_15_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box18976_15_gram14_run (by decide +kernel)

def box18976_15_gram12 : Tree 12 := .split 2 0x21535341 3 4 (194273513459617) box18976_15_gram13 box18976_15_gram14
private theorem box18976_15_gram12_checked : box18976_15_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box18976_15_gram12_run box18976_15_gram12_left_eq box18976_15_gram12_right_eq box18976_15_gram13_checked box18976_15_gram14_checked

def box18976_15_gram8 : Tree 12 := .split 3 0x748387b18140 4 5 (54636137032223) box18976_15_gram9 box18976_15_gram12
private theorem box18976_15_gram8_checked : box18976_15_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box18976_15_gram8_run box18976_15_gram8_left_eq box18976_15_gram8_right_eq box18976_15_gram9_checked box18976_15_gram12_checked

def box18976_15_gram6 : Tree 12 := .split 0 0x0 3 4 (178848169269795) box18976_15_gram7 box18976_15_gram8
private theorem box18976_15_gram6_checked : box18976_15_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box18976_15_gram6_run box18976_15_gram6_left_eq box18976_15_gram6_right_eq box18976_15_gram7_checked box18976_15_gram8_checked

private theorem box18976_15_gram15_run : box18976_15_gram5_right.bind (run row18976Orientation.signs 0 0x0) = box18976_15_gram5_right :=
  run_from_zero row18976Orientation.signs 0 box18976_15_gram5_right

private def box18976_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram5_right 0 0 3 4 (178848169269795) false).map Grid.toRows)
private def box18976_15_gram15_left : Option (Grid 12) := box18976_15_gram15_leftRows.map Grid.ofRows
private theorem box18976_15_gram15_left_eq : splitChild? row18976Orientation.signs box18976_15_gram5_right 0 0 3 4 (178848169269795) false = box18976_15_gram15_left := by decide +kernel

private def box18976_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram5_right 0 0 3 4 (178848169269795) true).map Grid.toRows)
private def box18976_15_gram15_right : Option (Grid 12) := box18976_15_gram15_rightRows.map Grid.ofRows
private theorem box18976_15_gram15_right_eq : splitChild? row18976Orientation.signs box18976_15_gram5_right 0 0 3 4 (178848169269795) true = box18976_15_gram15_right := by decide +kernel

private def box18976_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram15_left.bind (run row18976Orientation.signs 32 0x81638143436261323261643142316321213032104286216361326431823121303210618421536132814021306120321060846453215381436532603253414031))).map Grid.toRows)
private def box18976_15_gram16_run0 : Option (Grid 12) := box18976_15_gram16_run0Rows.map Grid.ofRows
private theorem box18976_15_gram16_run0_eq : (box18976_15_gram15_left.bind (run row18976Orientation.signs 32 0x81638143436261323261643142316321213032104286216361326431823121303210618421536132814021306120321060846453215381436532603253414031)) = box18976_15_gram16_run0 := by decide +kernel

private theorem box18976_15_gram16_run : box18976_15_gram15_left.bind (run row18976Orientation.signs 32 0x81638143436261323261643142316321213032104286216361326431823121303210618421536132814021306120321060846453215381436532603253414031) = box18976_15_gram16_run0 :=
  box18976_15_gram16_run0_eq

def box18976_15_gram16 : Tree 12 := .close 32 0x81638143436261323261643142316321213032104286216361326431823121303210618421536132814021306120321060846453215381436532603253414031
private theorem box18976_15_gram16_checked : box18976_15_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box18976_15_gram16_run (by decide +kernel)

private def box18976_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram15_right.bind (run row18976Orientation.signs 28 0x8163814361326321213061204310321061846084814340515021645021508140653260324051502121502130321021535341504140315021))).map Grid.toRows)
private def box18976_15_gram17_run0 : Option (Grid 12) := box18976_15_gram17_run0Rows.map Grid.ofRows
private theorem box18976_15_gram17_run0_eq : (box18976_15_gram15_right.bind (run row18976Orientation.signs 28 0x8163814361326321213061204310321061846084814340515021645021508140653260324051502121502130321021535341504140315021)) = box18976_15_gram17_run0 := by decide +kernel

private theorem box18976_15_gram17_run : box18976_15_gram15_right.bind (run row18976Orientation.signs 28 0x8163814361326321213061204310321061846084814340515021645021508140653260324051502121502130321021535341504140315021) = box18976_15_gram17_run0 :=
  box18976_15_gram17_run0_eq

def box18976_15_gram17 : Tree 12 := .close 28 0x8163814361326321213061204310321061846084814340515021645021508140653260324051502121502130321021535341504140315021
private theorem box18976_15_gram17_checked : box18976_15_gram17.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box18976_15_gram17_run (by decide +kernel)

def box18976_15_gram15 : Tree 12 := .split 0 0x0 3 4 (178848169269795) box18976_15_gram16 box18976_15_gram17
private theorem box18976_15_gram15_checked : box18976_15_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box18976_15_gram15_run box18976_15_gram15_left_eq box18976_15_gram15_right_eq box18976_15_gram16_checked box18976_15_gram17_checked

def box18976_15_gram5 : Tree 12 := .split 0 0x0 4 5 (75518390487554) box18976_15_gram6 box18976_15_gram15
private theorem box18976_15_gram5_checked : box18976_15_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_15_gram5_run box18976_15_gram5_left_eq box18976_15_gram5_right_eq box18976_15_gram6_checked box18976_15_gram15_checked

def box18976_15_gram1 : Tree 12 := .split 18 0x213032102153213032102153213032102153213032102153213032102153435121303210 3 4 (147997480890152) box18976_15_gram2 box18976_15_gram5
private theorem box18976_15_gram1_checked : box18976_15_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_15_gram1_run box18976_15_gram1_left_eq box18976_15_gram1_right_eq box18976_15_gram2_checked box18976_15_gram5_checked

private def box18976_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram0_right.bind (run row18976Orientation.signs 32 0x4051548021303210215340515480405150315021548021303210615321534051534154802130321021536152653240515031502121303210215353412130321043852153213042103210))).map Grid.toRows)
private def box18976_15_gram18_run0 : Option (Grid 12) := box18976_15_gram18_run0Rows.map Grid.ofRows
private theorem box18976_15_gram18_run0_eq : (box18976_15_gram0_right.bind (run row18976Orientation.signs 32 0x4051548021303210215340515480405150315021548021303210615321534051534154802130321021536152653240515031502121303210215353412130321043852153213042103210)) = box18976_15_gram18_run0 := by decide +kernel

private def box18976_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram18_run0.bind (run row18976Orientation.signs 5 0x40515480213032102153))).map Grid.toRows)
private def box18976_15_gram18_run32 : Option (Grid 12) := box18976_15_gram18_run32Rows.map Grid.ofRows
private theorem box18976_15_gram18_run32_eq : (box18976_15_gram18_run0.bind (run row18976Orientation.signs 5 0x40515480213032102153)) = box18976_15_gram18_run32 := by decide +kernel

private theorem box18976_15_gram18_run : box18976_15_gram0_right.bind (run row18976Orientation.signs 37 0x4051548021303210215340515480405150315021548021303210615321534051534154802130321021536152653240515031502121303210215353412130321043852153213042103210) = box18976_15_gram18_run32 :=
  run_from_eq row18976Orientation.signs 32 5 0x4051548021303210215340515480405150315021548021303210615321534051534154802130321021536152653240515031502121303210215353412130321043852153213042103210 box18976_15_gram18_run0_eq (box18976_15_gram18_run32_eq)

private def box18976_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram18_run32 0 0 3 4 (141741229816855) false).map Grid.toRows)
private def box18976_15_gram18_left : Option (Grid 12) := box18976_15_gram18_leftRows.map Grid.ofRows
private theorem box18976_15_gram18_left_eq : splitChild? row18976Orientation.signs box18976_15_gram18_run32 0 0 3 4 (141741229816855) false = box18976_15_gram18_left := by decide +kernel

private def box18976_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram18_run32 0 0 3 4 (141741229816855) true).map Grid.toRows)
private def box18976_15_gram18_right : Option (Grid 12) := box18976_15_gram18_rightRows.map Grid.ofRows
private theorem box18976_15_gram18_right_eq : splitChild? row18976Orientation.signs box18976_15_gram18_run32 0 0 3 4 (141741229816855) true = box18976_15_gram18_right := by decide +kernel

private def box18976_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram18_left.bind (run row18976Orientation.signs 21 0x613264314231213032106184215361326431213032106184215364312130321021538143613221303210))).map Grid.toRows)
private def box18976_15_gram19_run0 : Option (Grid 12) := box18976_15_gram19_run0Rows.map Grid.ofRows
private theorem box18976_15_gram19_run0_eq : (box18976_15_gram18_left.bind (run row18976Orientation.signs 21 0x613264314231213032106184215361326431213032106184215364312130321021538143613221303210)) = box18976_15_gram19_run0 := by decide +kernel

private theorem box18976_15_gram19_run : box18976_15_gram18_left.bind (run row18976Orientation.signs 21 0x613264314231213032106184215361326431213032106184215364312130321021538143613221303210) = box18976_15_gram19_run0 :=
  box18976_15_gram19_run0_eq

private def box18976_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram19_run0 0 0 4 5 (143567701915291) false).map Grid.toRows)
private def box18976_15_gram19_left : Option (Grid 12) := box18976_15_gram19_leftRows.map Grid.ofRows
private theorem box18976_15_gram19_left_eq : splitChild? row18976Orientation.signs box18976_15_gram19_run0 0 0 4 5 (143567701915291) false = box18976_15_gram19_left := by decide +kernel

private def box18976_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram19_run0 0 0 4 5 (143567701915291) true).map Grid.toRows)
private def box18976_15_gram19_right : Option (Grid 12) := box18976_15_gram19_rightRows.map Grid.ofRows
private theorem box18976_15_gram19_right_eq : splitChild? row18976Orientation.signs box18976_15_gram19_run0 0 0 4 5 (143567701915291) true = box18976_15_gram19_right := by decide +kernel

private def box18976_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram19_left.bind (run row18976Orientation.signs 32 0x42632163645121303210618421636532613264514231213032106184216365326132645121303210618421636532613264512130321061842163653261326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184215381436132534164312130321043856184815421535341))).map Grid.toRows)
private def box18976_15_gram20_run0 : Option (Grid 12) := box18976_15_gram20_run0Rows.map Grid.ofRows
private theorem box18976_15_gram20_run0_eq : (box18976_15_gram19_left.bind (run row18976Orientation.signs 32 0x42632163645121303210618421636532613264514231213032106184216365326132645121303210618421636532613264512130321061842163653261326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184215381436132534164312130321043856184815421535341)) = box18976_15_gram20_run0 := by decide +kernel

private def box18976_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram20_run0.bind (run row18976Orientation.signs 32 0x426321636451213032106184216365326132645142312130321061842163653261326451213032106184216365326132645121303210618421636532613264312130321061842163613264312130321061842163613264312130))).map Grid.toRows)
private def box18976_15_gram20_run32 : Option (Grid 12) := box18976_15_gram20_run32Rows.map Grid.ofRows
private theorem box18976_15_gram20_run32_eq : (box18976_15_gram20_run0.bind (run row18976Orientation.signs 32 0x426321636451213032106184216365326132645142312130321061842163653261326451213032106184216365326132645121303210618421636532613264312130321061842163613264312130321061842163613264312130)) = box18976_15_gram20_run32 := by decide +kernel

private def box18976_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram20_run32.bind (run row18976Orientation.signs 13 0x4263216364512130321061842163653261326451423121303210))).map Grid.toRows)
private def box18976_15_gram20_run64 : Option (Grid 12) := box18976_15_gram20_run64Rows.map Grid.ofRows
private theorem box18976_15_gram20_run64_eq : (box18976_15_gram20_run32.bind (run row18976Orientation.signs 13 0x4263216364512130321061842163653261326451423121303210)) = box18976_15_gram20_run64 := by decide +kernel

private theorem box18976_15_gram20_run : box18976_15_gram19_left.bind (run row18976Orientation.signs 77 0x42632163645121303210618421636532613264514231213032106184216365326132645121303210618421636532613264512130321061842163653261326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184215381436132534164312130321043856184815421535341) = box18976_15_gram20_run64 :=
  run_from_eq row18976Orientation.signs 32 45 0x42632163645121303210618421636532613264514231213032106184216365326132645121303210618421636532613264512130321061842163653261326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184215381436132534164312130321043856184815421535341 box18976_15_gram20_run0_eq (run_from_eq row18976Orientation.signs 32 13 0x426321636451213032106184216365326132645142312130321061842163653261326451213032106184216365326132645121303210618421636532613264312130321061842163613264312130321061842163613264312130 box18976_15_gram20_run32_eq (box18976_15_gram20_run64_eq))

private def box18976_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram20_run64 0 0 3 4 (122186674452279) false).map Grid.toRows)
private def box18976_15_gram20_left : Option (Grid 12) := box18976_15_gram20_leftRows.map Grid.ofRows
private theorem box18976_15_gram20_left_eq : splitChild? row18976Orientation.signs box18976_15_gram20_run64 0 0 3 4 (122186674452279) false = box18976_15_gram20_left := by decide +kernel

private def box18976_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_15_gram20_run64 0 0 3 4 (122186674452279) true).map Grid.toRows)
private def box18976_15_gram20_right : Option (Grid 12) := box18976_15_gram20_rightRows.map Grid.ofRows
private theorem box18976_15_gram20_right_eq : splitChild? row18976Orientation.signs box18976_15_gram20_run64 0 0 3 4 (122186674452279) true = box18976_15_gram20_right := by decide +kernel

private def box18976_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram20_left.bind (run row18976Orientation.signs 16 0x4362634264323261423163214260438561846084814380436432603253414031))).map Grid.toRows)
private def box18976_15_gram21_run0 : Option (Grid 12) := box18976_15_gram21_run0Rows.map Grid.ofRows
private theorem box18976_15_gram21_run0_eq : (box18976_15_gram20_left.bind (run row18976Orientation.signs 16 0x4362634264323261423163214260438561846084814380436432603253414031)) = box18976_15_gram21_run0 := by decide +kernel

private theorem box18976_15_gram21_run : box18976_15_gram20_left.bind (run row18976Orientation.signs 16 0x4362634264323261423163214260438561846084814380436432603253414031) = box18976_15_gram21_run0 :=
  box18976_15_gram21_run0_eq

def box18976_15_gram21 : Tree 12 := .close 16 0x4362634264323261423163214260438561846084814380436432603253414031
private theorem box18976_15_gram21_checked : box18976_15_gram21.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box18976_15_gram21_run (by decide +kernel)

private def box18976_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram20_right.bind (run row18976Orientation.signs 8 0x43626342325153416431423121303210))).map Grid.toRows)
private def box18976_15_gram22_run0 : Option (Grid 12) := box18976_15_gram22_run0Rows.map Grid.ofRows
private theorem box18976_15_gram22_run0_eq : (box18976_15_gram20_right.bind (run row18976Orientation.signs 8 0x43626342325153416431423121303210)) = box18976_15_gram22_run0 := by decide +kernel

private theorem box18976_15_gram22_run : box18976_15_gram20_right.bind (run row18976Orientation.signs 8 0x43626342325153416431423121303210) = box18976_15_gram22_run0 :=
  box18976_15_gram22_run0_eq

def box18976_15_gram22 : Tree 12 := .close 8 0x43626342325153416431423121303210
private theorem box18976_15_gram22_checked : box18976_15_gram22.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box18976_15_gram22_run (by decide +kernel)

def box18976_15_gram20 : Tree 12 := .split 77 0x42632163645121303210618421636532613264514231213032106184216365326132645121303210618421636532613264512130321061842163653261326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184216361326431213032106184215381436132534164312130321043856184815421535341 3 4 (122186674452279) box18976_15_gram21 box18976_15_gram22
private theorem box18976_15_gram20_checked : box18976_15_gram20.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box18976_15_gram20_run box18976_15_gram20_left_eq box18976_15_gram20_right_eq box18976_15_gram21_checked box18976_15_gram22_checked

private def box18976_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram19_right.bind (run row18976Orientation.signs 1 0xb254))).map Grid.toRows)
private def box18976_15_gram23_run0 : Option (Grid 12) := box18976_15_gram23_run0Rows.map Grid.ofRows
private theorem box18976_15_gram23_run0_eq : (box18976_15_gram19_right.bind (run row18976Orientation.signs 1 0xb254)) = box18976_15_gram23_run0 := by decide +kernel

private theorem box18976_15_gram23_run : box18976_15_gram19_right.bind (run row18976Orientation.signs 1 0xb254) = box18976_15_gram23_run0 :=
  box18976_15_gram23_run0_eq

def box18976_15_gram23 : Tree 12 := .close 1 0xb254
private theorem box18976_15_gram23_checked : box18976_15_gram23.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box18976_15_gram23_run (by decide +kernel)

def box18976_15_gram19 : Tree 12 := .split 21 0x613264314231213032106184215361326431213032106184215364312130321021538143613221303210 4 5 (143567701915291) box18976_15_gram20 box18976_15_gram23
private theorem box18976_15_gram19_checked : box18976_15_gram19.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box18976_15_gram19_run box18976_15_gram19_left_eq box18976_15_gram19_right_eq box18976_15_gram20_checked box18976_15_gram23_checked

private def box18976_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_15_gram18_right.bind (run row18976Orientation.signs 6 0x534253414231213043103210))).map Grid.toRows)
private def box18976_15_gram24_run0 : Option (Grid 12) := box18976_15_gram24_run0Rows.map Grid.ofRows
private theorem box18976_15_gram24_run0_eq : (box18976_15_gram18_right.bind (run row18976Orientation.signs 6 0x534253414231213043103210)) = box18976_15_gram24_run0 := by decide +kernel

private theorem box18976_15_gram24_run : box18976_15_gram18_right.bind (run row18976Orientation.signs 6 0x534253414231213043103210) = box18976_15_gram24_run0 :=
  box18976_15_gram24_run0_eq

def box18976_15_gram24 : Tree 12 := .close 6 0x534253414231213043103210
private theorem box18976_15_gram24_checked : box18976_15_gram24.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box18976_15_gram24_run (by decide +kernel)

def box18976_15_gram18 : Tree 12 := .split 37 0x4051548021303210215340515480405150315021548021303210615321534051534154802130321021536152653240515031502121303210215353412130321043852153213042103210 3 4 (141741229816855) box18976_15_gram19 box18976_15_gram24
private theorem box18976_15_gram18_checked : box18976_15_gram18.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_15_gram18_run box18976_15_gram18_left_eq box18976_15_gram18_right_eq box18976_15_gram19_checked box18976_15_gram24_checked

def box18976_15_gram0 : Tree 12 := .split 3 0x65a254b12130 4 5 (117282897398217) box18976_15_gram1 box18976_15_gram18
private theorem box18976_15_gram0_checked : box18976_15_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_15_start = true :=
  Tree.checkToFrom_split_eq box18976_15_gram0_run box18976_15_gram0_left_eq box18976_15_gram0_right_eq box18976_15_gram1_checked box18976_15_gram18_checked

def box18976_15 : CoherenceTree 12 := .box box18976_15_gram0

theorem box18976_15_checked : box18976_15.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18976_15_gram0)
    box18976_15_start_eq box18976_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
