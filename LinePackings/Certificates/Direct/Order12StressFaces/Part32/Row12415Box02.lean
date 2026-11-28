module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12415_2_start : Option (Grid 12) := box12415_2_startRows.map Grid.ofRows
private theorem box12415_2_start_eq : (some (angleStart row12415Pattern row12415Cuts (204526754952379, 204896190859312))) = box12415_2_start := by decide +kernel

private def box12415_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_start.bind (run row12415Orientation.signs 32 0xb4a9ba94ba64814332704310b4a9408686b4ba94ba64708140314310b4a9408686b4ba94ba6481434310b4a9ba94ba6440314310b4a9408686b4ba94ba64403163204310b4a9408686b4ba946084ba6440314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba644381b4a9ba94ba64b4a961a4ba64))).map Grid.toRows)
private def box12415_2_gram0_run0 : Option (Grid 12) := box12415_2_gram0_run0Rows.map Grid.ofRows
private theorem box12415_2_gram0_run0_eq : (box12415_2_start.bind (run row12415Orientation.signs 32 0xb4a9ba94ba64814332704310b4a9408686b4ba94ba64708140314310b4a9408686b4ba94ba6481434310b4a9ba94ba6440314310b4a9408686b4ba94ba64403163204310b4a9408686b4ba946084ba6440314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba644381b4a9ba94ba64b4a961a4ba64)) = box12415_2_gram0_run0 := by decide +kernel

private def box12415_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram0_run0.bind (run row12415Orientation.signs 29 0xb4a9ba94ba64814332704310b4a9408686b4ba94ba64708140314310b4a9408686b4ba94ba6481434310b4a9ba94ba6440314310b4a9408686b4))).map Grid.toRows)
private def box12415_2_gram0_run32 : Option (Grid 12) := box12415_2_gram0_run32Rows.map Grid.ofRows
private theorem box12415_2_gram0_run32_eq : (box12415_2_gram0_run0.bind (run row12415Orientation.signs 29 0xb4a9ba94ba64814332704310b4a9408686b4ba94ba64708140314310b4a9408686b4ba94ba6481434310b4a9ba94ba6440314310b4a9408686b4)) = box12415_2_gram0_run32 := by decide +kernel

private theorem box12415_2_gram0_run : box12415_2_start.bind (run row12415Orientation.signs 61 0xb4a9ba94ba64814332704310b4a9408686b4ba94ba64708140314310b4a9408686b4ba94ba6481434310b4a9ba94ba6440314310b4a9408686b4ba94ba64403163204310b4a9408686b4ba946084ba6440314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba644381b4a9ba94ba64b4a961a4ba64) = box12415_2_gram0_run32 :=
  run_from_eq row12415Orientation.signs 32 29 0xb4a9ba94ba64814332704310b4a9408686b4ba94ba64708140314310b4a9408686b4ba94ba6481434310b4a9ba94ba6440314310b4a9408686b4ba94ba64403163204310b4a9408686b4ba946084ba6440314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba644381b4a9ba94ba64b4a961a4ba64 box12415_2_gram0_run0_eq (box12415_2_gram0_run32_eq)

private def box12415_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram0_run32 0 0 1 5 (116213013286207) false).map Grid.toRows)
private def box12415_2_gram0_left : Option (Grid 12) := box12415_2_gram0_leftRows.map Grid.ofRows
private theorem box12415_2_gram0_left_eq : splitChild? row12415Orientation.signs box12415_2_gram0_run32 0 0 1 5 (116213013286207) false = box12415_2_gram0_left := by decide +kernel

private def box12415_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram0_run32 0 0 1 5 (116213013286207) true).map Grid.toRows)
private def box12415_2_gram0_right : Option (Grid 12) := box12415_2_gram0_rightRows.map Grid.ofRows
private theorem box12415_2_gram0_right_eq : splitChild? row12415Orientation.signs box12415_2_gram0_run32 0 0 1 5 (116213013286207) true = box12415_2_gram0_right := by decide +kernel

private def box12415_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram0_left.bind (run row12415Orientation.signs 14 0x408686b4814340314310b4a9408698b486b4ba9465844031b4a9ba64))).map Grid.toRows)
private def box12415_2_gram1_run0 : Option (Grid 12) := box12415_2_gram1_run0Rows.map Grid.ofRows
private theorem box12415_2_gram1_run0_eq : (box12415_2_gram0_left.bind (run row12415Orientation.signs 14 0x408686b4814340314310b4a9408698b486b4ba9465844031b4a9ba64)) = box12415_2_gram1_run0 := by decide +kernel

private theorem box12415_2_gram1_run : box12415_2_gram0_left.bind (run row12415Orientation.signs 14 0x408686b4814340314310b4a9408698b486b4ba9465844031b4a9ba64) = box12415_2_gram1_run0 :=
  box12415_2_gram1_run0_eq

private def box12415_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram1_run0 0 0 3 5 (-100587996540088) false).map Grid.toRows)
private def box12415_2_gram1_left : Option (Grid 12) := box12415_2_gram1_leftRows.map Grid.ofRows
private theorem box12415_2_gram1_left_eq : splitChild? row12415Orientation.signs box12415_2_gram1_run0 0 0 3 5 (-100587996540088) false = box12415_2_gram1_left := by decide +kernel

private def box12415_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram1_run0 0 0 3 5 (-100587996540088) true).map Grid.toRows)
private def box12415_2_gram1_right : Option (Grid 12) := box12415_2_gram1_rightRows.map Grid.ofRows
private theorem box12415_2_gram1_right_eq : splitChild? row12415Orientation.signs box12415_2_gram1_run0 0 0 3 5 (-100587996540088) true = box12415_2_gram1_right := by decide +kernel

private def box12415_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram1_left.bind (run row12415Orientation.signs 24 0x324121303241213032412130324121303241213032412130324121303241213032412130638443106084425340314310))).map Grid.toRows)
private def box12415_2_gram2_run0 : Option (Grid 12) := box12415_2_gram2_run0Rows.map Grid.ofRows
private theorem box12415_2_gram2_run0_eq : (box12415_2_gram1_left.bind (run row12415Orientation.signs 24 0x324121303241213032412130324121303241213032412130324121303241213032412130638443106084425340314310)) = box12415_2_gram2_run0 := by decide +kernel

private theorem box12415_2_gram2_run : box12415_2_gram1_left.bind (run row12415Orientation.signs 24 0x324121303241213032412130324121303241213032412130324121303241213032412130638443106084425340314310) = box12415_2_gram2_run0 :=
  box12415_2_gram2_run0_eq

private def box12415_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram2_run0 0 0 1 5 (71871424499655) false).map Grid.toRows)
private def box12415_2_gram2_left : Option (Grid 12) := box12415_2_gram2_leftRows.map Grid.ofRows
private theorem box12415_2_gram2_left_eq : splitChild? row12415Orientation.signs box12415_2_gram2_run0 0 0 1 5 (71871424499655) false = box12415_2_gram2_left := by decide +kernel

private def box12415_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram2_run0 0 0 1 5 (71871424499655) true).map Grid.toRows)
private def box12415_2_gram2_right : Option (Grid 12) := box12415_2_gram2_rightRows.map Grid.ofRows
private theorem box12415_2_gram2_right_eq : splitChild? row12415Orientation.signs box12415_2_gram2_run0 0 0 1 5 (71871424499655) true = box12415_2_gram2_right := by decide +kernel

private def box12415_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram2_left.bind (run row12415Orientation.signs 25 0xa36232a1a3716351a251a54161806150213065a971a5819595a453a491a451a4a354a15491546154a571a541324150412130))).map Grid.toRows)
private def box12415_2_gram3_run0 : Option (Grid 12) := box12415_2_gram3_run0Rows.map Grid.ofRows
private theorem box12415_2_gram3_run0_eq : (box12415_2_gram2_left.bind (run row12415Orientation.signs 25 0xa36232a1a3716351a251a54161806150213065a971a5819595a453a491a451a4a354a15491546154a571a541324150412130)) = box12415_2_gram3_run0 := by decide +kernel

private theorem box12415_2_gram3_run : box12415_2_gram2_left.bind (run row12415Orientation.signs 25 0xa36232a1a3716351a251a54161806150213065a971a5819595a453a491a451a4a354a15491546154a571a541324150412130) = box12415_2_gram3_run0 :=
  box12415_2_gram3_run0_eq

def box12415_2_gram3 : Tree 12 := .close 25 0xa36232a1a3716351a251a54161806150213065a971a5819595a453a491a451a4a354a15491546154a571a541324150412130
private theorem box12415_2_gram3_checked : box12415_2_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box12415_2_gram3_run (by decide +kernel)

private def box12415_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram2_right.bind (run row12415Orientation.signs 10 0x87638753637276a1762153212130612032102153))).map Grid.toRows)
private def box12415_2_gram4_run0 : Option (Grid 12) := box12415_2_gram4_run0Rows.map Grid.ofRows
private theorem box12415_2_gram4_run0_eq : (box12415_2_gram2_right.bind (run row12415Orientation.signs 10 0x87638753637276a1762153212130612032102153)) = box12415_2_gram4_run0 := by decide +kernel

private theorem box12415_2_gram4_run : box12415_2_gram2_right.bind (run row12415Orientation.signs 10 0x87638753637276a1762153212130612032102153) = box12415_2_gram4_run0 :=
  box12415_2_gram4_run0_eq

def box12415_2_gram4 : Tree 12 := .close 10 0x87638753637276a1762153212130612032102153
private theorem box12415_2_gram4_checked : box12415_2_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12415_2_gram4_run (by decide +kernel)

def box12415_2_gram2 : Tree 12 := .split 24 0x324121303241213032412130324121303241213032412130324121303241213032412130638443106084425340314310 1 5 (71871424499655) box12415_2_gram3 box12415_2_gram4
private theorem box12415_2_gram2_checked : box12415_2_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12415_2_gram2_run box12415_2_gram2_left_eq box12415_2_gram2_right_eq box12415_2_gram3_checked box12415_2_gram4_checked

private def box12415_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram1_right.bind (run row12415Orientation.signs 10 0x213040314310a8b99875b3846084875340314310))).map Grid.toRows)
private def box12415_2_gram5_run0 : Option (Grid 12) := box12415_2_gram5_run0Rows.map Grid.ofRows
private theorem box12415_2_gram5_run0_eq : (box12415_2_gram1_right.bind (run row12415Orientation.signs 10 0x213040314310a8b99875b3846084875340314310)) = box12415_2_gram5_run0 := by decide +kernel

private theorem box12415_2_gram5_run : box12415_2_gram1_right.bind (run row12415Orientation.signs 10 0x213040314310a8b99875b3846084875340314310) = box12415_2_gram5_run0 :=
  box12415_2_gram5_run0_eq

private def box12415_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram5_run0 0 0 1 5 (71871424499655) false).map Grid.toRows)
private def box12415_2_gram5_left : Option (Grid 12) := box12415_2_gram5_leftRows.map Grid.ofRows
private theorem box12415_2_gram5_left_eq : splitChild? row12415Orientation.signs box12415_2_gram5_run0 0 0 1 5 (71871424499655) false = box12415_2_gram5_left := by decide +kernel

private def box12415_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram5_run0 0 0 1 5 (71871424499655) true).map Grid.toRows)
private def box12415_2_gram5_right : Option (Grid 12) := box12415_2_gram5_rightRows.map Grid.ofRows
private theorem box12415_2_gram5_right_eq : splitChild? row12415Orientation.signs box12415_2_gram5_run0 0 0 1 5 (71871424499655) true = box12415_2_gram5_right := by decide +kernel

private def box12415_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram5_left.bind (run row12415Orientation.signs 18 0x652121a061806150651061a8a086a895a87595a451a46154a054a571a251a54150415031))).map Grid.toRows)
private def box12415_2_gram6_run0 : Option (Grid 12) := box12415_2_gram6_run0Rows.map Grid.ofRows
private theorem box12415_2_gram6_run0_eq : (box12415_2_gram5_left.bind (run row12415Orientation.signs 18 0x652121a061806150651061a8a086a895a87595a451a46154a054a571a251a54150415031)) = box12415_2_gram6_run0 := by decide +kernel

private theorem box12415_2_gram6_run : box12415_2_gram5_left.bind (run row12415Orientation.signs 18 0x652121a061806150651061a8a086a895a87595a451a46154a054a571a251a54150415031) = box12415_2_gram6_run0 :=
  box12415_2_gram6_run0_eq

def box12415_2_gram6 : Tree 12 := .close 18 0x652121a061806150651061a8a086a895a87595a451a46154a054a571a251a54150415031
private theorem box12415_2_gram6_checked : box12415_2_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12415_2_gram6_run (by decide +kernel)

private def box12415_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram5_right.bind (run row12415Orientation.signs 13 0x6152213032404251213032404251213032404251213032404251))).map Grid.toRows)
private def box12415_2_gram7_run0 : Option (Grid 12) := box12415_2_gram7_run0Rows.map Grid.ofRows
private theorem box12415_2_gram7_run0_eq : (box12415_2_gram5_right.bind (run row12415Orientation.signs 13 0x6152213032404251213032404251213032404251213032404251)) = box12415_2_gram7_run0 := by decide +kernel

private theorem box12415_2_gram7_run : box12415_2_gram5_right.bind (run row12415Orientation.signs 13 0x6152213032404251213032404251213032404251213032404251) = box12415_2_gram7_run0 :=
  box12415_2_gram7_run0_eq

private def box12415_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram7_run0 0 0 3 5 (-58170763231987) false).map Grid.toRows)
private def box12415_2_gram7_left : Option (Grid 12) := box12415_2_gram7_leftRows.map Grid.ofRows
private theorem box12415_2_gram7_left_eq : splitChild? row12415Orientation.signs box12415_2_gram7_run0 0 0 3 5 (-58170763231987) false = box12415_2_gram7_left := by decide +kernel

private def box12415_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram7_run0 0 0 3 5 (-58170763231987) true).map Grid.toRows)
private def box12415_2_gram7_right : Option (Grid 12) := box12415_2_gram7_rightRows.map Grid.ofRows
private theorem box12415_2_gram7_right_eq : splitChild? row12415Orientation.signs box12415_2_gram7_run0 0 0 3 5 (-58170763231987) true = box12415_2_gram7_right := by decide +kernel

private def box12415_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram7_left.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_2_gram8_run0 : Option (Grid 12) := box12415_2_gram8_run0Rows.map Grid.ofRows
private theorem box12415_2_gram8_run0_eq : (box12415_2_gram7_left.bind (run row12415Orientation.signs 1 0x8753)) = box12415_2_gram8_run0 := by decide +kernel

private theorem box12415_2_gram8_run : box12415_2_gram7_left.bind (run row12415Orientation.signs 1 0x8753) = box12415_2_gram8_run0 :=
  box12415_2_gram8_run0_eq

private def box12415_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram8_run0 0 0 1 5 (94042218892931) false).map Grid.toRows)
private def box12415_2_gram8_left : Option (Grid 12) := box12415_2_gram8_leftRows.map Grid.ofRows
private theorem box12415_2_gram8_left_eq : splitChild? row12415Orientation.signs box12415_2_gram8_run0 0 0 1 5 (94042218892931) false = box12415_2_gram8_left := by decide +kernel

private def box12415_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_2_gram8_run0 0 0 1 5 (94042218892931) true).map Grid.toRows)
private def box12415_2_gram8_right : Option (Grid 12) := box12415_2_gram8_rightRows.map Grid.ofRows
private theorem box12415_2_gram8_right_eq : splitChild? row12415Orientation.signs box12415_2_gram8_run0 0 0 1 5 (94042218892931) true = box12415_2_gram8_right := by decide +kernel

private def box12415_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram8_left.bind (run row12415Orientation.signs 32 0xb084b0648043b062605265a150a140316180431084b9b4a961a8b286a0864086a875987586b495a4ba84a0848164a861a541618084b9a8759875817595a4a154a571a541))).map Grid.toRows)
private def box12415_2_gram9_run0 : Option (Grid 12) := box12415_2_gram9_run0Rows.map Grid.ofRows
private theorem box12415_2_gram9_run0_eq : (box12415_2_gram8_left.bind (run row12415Orientation.signs 32 0xb084b0648043b062605265a150a140316180431084b9b4a961a8b286a0864086a875987586b495a4ba84a0848164a861a541618084b9a8759875817595a4a154a571a541)) = box12415_2_gram9_run0 := by decide +kernel

private def box12415_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram9_run0.bind (run row12415Orientation.signs 2 0xb084b064))).map Grid.toRows)
private def box12415_2_gram9_run32 : Option (Grid 12) := box12415_2_gram9_run32Rows.map Grid.ofRows
private theorem box12415_2_gram9_run32_eq : (box12415_2_gram9_run0.bind (run row12415Orientation.signs 2 0xb084b064)) = box12415_2_gram9_run32 := by decide +kernel

private theorem box12415_2_gram9_run : box12415_2_gram8_left.bind (run row12415Orientation.signs 34 0xb084b0648043b062605265a150a140316180431084b9b4a961a8b286a0864086a875987586b495a4ba84a0848164a861a541618084b9a8759875817595a4a154a571a541) = box12415_2_gram9_run32 :=
  run_from_eq row12415Orientation.signs 32 2 0xb084b0648043b062605265a150a140316180431084b9b4a961a8b286a0864086a875987586b495a4ba84a0848164a861a541618084b9a8759875817595a4a154a571a541 box12415_2_gram9_run0_eq (box12415_2_gram9_run32_eq)

def box12415_2_gram9 : Tree 12 := .close 34 0xb084b0648043b062605265a150a140316180431084b9b4a961a8b286a0864086a875987586b495a4ba84a0848164a861a541618084b9a8759875817595a4a154a571a541
private theorem box12415_2_gram9_checked : box12415_2_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box12415_2_gram9_run (by decide +kernel)

private def box12415_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram8_right.bind (run row12415Orientation.signs 16 0x60424251403143212130321042b62154b24342512130321042b62153b2434251))).map Grid.toRows)
private def box12415_2_gram10_run0 : Option (Grid 12) := box12415_2_gram10_run0Rows.map Grid.ofRows
private theorem box12415_2_gram10_run0_eq : (box12415_2_gram8_right.bind (run row12415Orientation.signs 16 0x60424251403143212130321042b62154b24342512130321042b62153b2434251)) = box12415_2_gram10_run0 := by decide +kernel

private theorem box12415_2_gram10_run : box12415_2_gram8_right.bind (run row12415Orientation.signs 16 0x60424251403143212130321042b62154b24342512130321042b62153b2434251) = box12415_2_gram10_run0 :=
  box12415_2_gram10_run0_eq

def box12415_2_gram10 : Tree 12 := .close 16 0x60424251403143212130321042b62154b24342512130321042b62153b2434251
private theorem box12415_2_gram10_checked : box12415_2_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box12415_2_gram10_run (by decide +kernel)

def box12415_2_gram8 : Tree 12 := .split 1 0x8753 1 5 (94042218892931) box12415_2_gram9 box12415_2_gram10
private theorem box12415_2_gram8_checked : box12415_2_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box12415_2_gram8_run box12415_2_gram8_left_eq box12415_2_gram8_right_eq box12415_2_gram9_checked box12415_2_gram10_checked

private def box12415_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram7_right.bind (run row12415Orientation.signs 2 0x53878753))).map Grid.toRows)
private def box12415_2_gram11_run0 : Option (Grid 12) := box12415_2_gram11_run0Rows.map Grid.ofRows
private theorem box12415_2_gram11_run0_eq : (box12415_2_gram7_right.bind (run row12415Orientation.signs 2 0x53878753)) = box12415_2_gram11_run0 := by decide +kernel

private theorem box12415_2_gram11_run : box12415_2_gram7_right.bind (run row12415Orientation.signs 2 0x53878753) = box12415_2_gram11_run0 :=
  box12415_2_gram11_run0_eq

def box12415_2_gram11 : Tree 12 := .close 2 0x53878753
private theorem box12415_2_gram11_checked : box12415_2_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box12415_2_gram11_run (by decide +kernel)

def box12415_2_gram7 : Tree 12 := .split 13 0x6152213032404251213032404251213032404251213032404251 3 5 (-58170763231987) box12415_2_gram8 box12415_2_gram11
private theorem box12415_2_gram7_checked : box12415_2_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box12415_2_gram7_run box12415_2_gram7_left_eq box12415_2_gram7_right_eq box12415_2_gram8_checked box12415_2_gram11_checked

def box12415_2_gram5 : Tree 12 := .split 10 0x213040314310a8b99875b3846084875340314310 1 5 (71871424499655) box12415_2_gram6 box12415_2_gram7
private theorem box12415_2_gram5_checked : box12415_2_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12415_2_gram5_run box12415_2_gram5_left_eq box12415_2_gram5_right_eq box12415_2_gram6_checked box12415_2_gram7_checked

def box12415_2_gram1 : Tree 12 := .split 14 0x408686b4814340314310b4a9408698b486b4ba9465844031b4a9ba64 3 5 (-100587996540088) box12415_2_gram2 box12415_2_gram5
private theorem box12415_2_gram1_checked : box12415_2_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12415_2_gram1_run box12415_2_gram1_left_eq box12415_2_gram1_right_eq box12415_2_gram2_checked box12415_2_gram5_checked

private def box12415_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_2_gram0_right.bind (run row12415Orientation.signs 31 0x3120215442636372517276a12130612043103210408686b46384215451724031213043103210b4a942b6b2864086217586b4ba94ba648271875140312130))).map Grid.toRows)
private def box12415_2_gram12_run0 : Option (Grid 12) := box12415_2_gram12_run0Rows.map Grid.ofRows
private theorem box12415_2_gram12_run0_eq : (box12415_2_gram0_right.bind (run row12415Orientation.signs 31 0x3120215442636372517276a12130612043103210408686b46384215451724031213043103210b4a942b6b2864086217586b4ba94ba648271875140312130)) = box12415_2_gram12_run0 := by decide +kernel

private theorem box12415_2_gram12_run : box12415_2_gram0_right.bind (run row12415Orientation.signs 31 0x3120215442636372517276a12130612043103210408686b46384215451724031213043103210b4a942b6b2864086217586b4ba94ba648271875140312130) = box12415_2_gram12_run0 :=
  box12415_2_gram12_run0_eq

def box12415_2_gram12 : Tree 12 := .close 31 0x3120215442636372517276a12130612043103210408686b46384215451724031213043103210b4a942b6b2864086217586b4ba94ba648271875140312130
private theorem box12415_2_gram12_checked : box12415_2_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12415_2_gram12_run (by decide +kernel)

def box12415_2_gram0 : Tree 12 := .split 61 0xb4a9ba94ba64814332704310b4a9408686b4ba94ba64708140314310b4a9408686b4ba94ba6481434310b4a9ba94ba6440314310b4a9408686b4ba94ba64403163204310b4a9408686b4ba946084ba6440314310b4a9408686b4ba94ba644031b4a9ba94ba64b4a9ba94ba644381b4a9ba94ba64b4a961a4ba64 1 5 (116213013286207) box12415_2_gram1 box12415_2_gram12
private theorem box12415_2_gram0_checked : box12415_2_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_2_start = true :=
  Tree.checkToFrom_split_eq box12415_2_gram0_run box12415_2_gram0_left_eq box12415_2_gram0_right_eq box12415_2_gram1_checked box12415_2_gram12_checked

def box12415_2 : CoherenceTree 12 := .box box12415_2_gram0

theorem box12415_2_checked : box12415_2.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12415_2_gram0)
    box12415_2_start_eq box12415_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
