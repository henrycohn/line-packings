module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.Bounds

/-! # Gram checks for row 21980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21980_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram0_right.bind (run row21980Orientation.signs 14 0x21533210215321303210215321303210215321303210213063103210))).map Grid.toRows)
private def box21980_12_gram60_run0 : Option (Grid 12) := box21980_12_gram60_run0Rows.map Grid.ofRows
private theorem box21980_12_gram60_run0_eq : (box21980_12_gram0_right.bind (run row21980Orientation.signs 14 0x21533210215321303210215321303210215321303210213063103210)) = box21980_12_gram60_run0 := by decide +kernel

private theorem box21980_12_gram60_run : box21980_12_gram0_right.bind (run row21980Orientation.signs 14 0x21533210215321303210215321303210215321303210213063103210) = box21980_12_gram60_run0 :=
  box21980_12_gram60_run0_eq

private def box21980_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram60_run0 0 0 1 2 (88202709894933) false).map Grid.toRows)
private def box21980_12_gram60_left : Option (Grid 12) := box21980_12_gram60_leftRows.map Grid.ofRows
private theorem box21980_12_gram60_left_eq : splitChild? row21980Orientation.signs box21980_12_gram60_run0 0 0 1 2 (88202709894933) false = box21980_12_gram60_left := by decide +kernel

private def box21980_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram60_run0 0 0 1 2 (88202709894933) true).map Grid.toRows)
private def box21980_12_gram60_right : Option (Grid 12) := box21980_12_gram60_rightRows.map Grid.ofRows
private theorem box21980_12_gram60_right_eq : splitChild? row21980Orientation.signs box21980_12_gram60_run0 0 0 1 2 (88202709894933) true = box21980_12_gram60_right := by decide +kernel

private def box21980_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram60_left.bind (run row21980Orientation.signs 32 0x863282613261862163213210218661828632813282618621632132108276867521536532613263418621632153214321865321536132825132516341532143213210))).map Grid.toRows)
private def box21980_12_gram61_run0 : Option (Grid 12) := box21980_12_gram61_run0Rows.map Grid.ofRows
private theorem box21980_12_gram61_run0_eq : (box21980_12_gram60_left.bind (run row21980Orientation.signs 32 0x863282613261862163213210218661828632813282618621632132108276867521536532613263418621632153214321865321536132825132516341532143213210)) = box21980_12_gram61_run0 := by decide +kernel

private def box21980_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram61_run0.bind (run row21980Orientation.signs 1 0x8632))).map Grid.toRows)
private def box21980_12_gram61_run32 : Option (Grid 12) := box21980_12_gram61_run32Rows.map Grid.ofRows
private theorem box21980_12_gram61_run32_eq : (box21980_12_gram61_run0.bind (run row21980Orientation.signs 1 0x8632)) = box21980_12_gram61_run32 := by decide +kernel

private theorem box21980_12_gram61_run : box21980_12_gram60_left.bind (run row21980Orientation.signs 33 0x863282613261862163213210218661828632813282618621632132108276867521536532613263418621632153214321865321536132825132516341532143213210) = box21980_12_gram61_run32 :=
  run_from_eq row21980Orientation.signs 32 1 0x863282613261862163213210218661828632813282618621632132108276867521536532613263418621632153214321865321536132825132516341532143213210 box21980_12_gram61_run0_eq (box21980_12_gram61_run32_eq)

def box21980_12_gram61 : Tree 12 := .close 33 0x863282613261862163213210218661828632813282618621632132108276867521536532613263418621632153214321865321536132825132516341532143213210
private theorem box21980_12_gram61_checked : box21980_12_gram61.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram61_run (by decide +kernel)

private def box21980_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram60_right.bind (run row21980Orientation.signs 14 0x61727132213071203210738554327032432121303210825321303210))).map Grid.toRows)
private def box21980_12_gram62_run0 : Option (Grid 12) := box21980_12_gram62_run0Rows.map Grid.ofRows
private theorem box21980_12_gram62_run0_eq : (box21980_12_gram60_right.bind (run row21980Orientation.signs 14 0x61727132213071203210738554327032432121303210825321303210)) = box21980_12_gram62_run0 := by decide +kernel

private theorem box21980_12_gram62_run : box21980_12_gram60_right.bind (run row21980Orientation.signs 14 0x61727132213071203210738554327032432121303210825321303210) = box21980_12_gram62_run0 :=
  box21980_12_gram62_run0_eq

private def box21980_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram62_run0 0 0 1 6 (-67431858177681) false).map Grid.toRows)
private def box21980_12_gram62_left : Option (Grid 12) := box21980_12_gram62_leftRows.map Grid.ofRows
private theorem box21980_12_gram62_left_eq : splitChild? row21980Orientation.signs box21980_12_gram62_run0 0 0 1 6 (-67431858177681) false = box21980_12_gram62_left := by decide +kernel

private def box21980_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram62_run0 0 0 1 6 (-67431858177681) true).map Grid.toRows)
private def box21980_12_gram62_right : Option (Grid 12) := box21980_12_gram62_rightRows.map Grid.ofRows
private theorem box21980_12_gram62_right_eq : splitChild? row21980Orientation.signs box21980_12_gram62_run0 0 0 1 6 (-67431858177681) true = box21980_12_gram62_right := by decide +kernel

private theorem box21980_12_gram63_run : box21980_12_gram62_left.bind (run row21980Orientation.signs 0 0x0) = box21980_12_gram62_left :=
  run_from_zero row21980Orientation.signs 0 box21980_12_gram62_left

private def box21980_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram62_left 0 0 1 6 (-80791617719561) false).map Grid.toRows)
private def box21980_12_gram63_left : Option (Grid 12) := box21980_12_gram63_leftRows.map Grid.ofRows
private theorem box21980_12_gram63_left_eq : splitChild? row21980Orientation.signs box21980_12_gram62_left 0 0 1 6 (-80791617719561) false = box21980_12_gram63_left := by decide +kernel

private def box21980_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram62_left 0 0 1 6 (-80791617719561) true).map Grid.toRows)
private def box21980_12_gram63_right : Option (Grid 12) := box21980_12_gram63_rightRows.map Grid.ofRows
private theorem box21980_12_gram63_right_eq : splitChild? row21980Orientation.signs box21980_12_gram62_left 0 0 1 6 (-80791617719561) true = box21980_12_gram63_right := by decide +kernel

private def box21980_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram63_left.bind (run row21980Orientation.signs 1 0x6310))).map Grid.toRows)
private def box21980_12_gram64_run0 : Option (Grid 12) := box21980_12_gram64_run0Rows.map Grid.ofRows
private theorem box21980_12_gram64_run0_eq : (box21980_12_gram63_left.bind (run row21980Orientation.signs 1 0x6310)) = box21980_12_gram64_run0 := by decide +kernel

private theorem box21980_12_gram64_run : box21980_12_gram63_left.bind (run row21980Orientation.signs 1 0x6310) = box21980_12_gram64_run0 :=
  box21980_12_gram64_run0_eq

private def box21980_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram64_run0 0 0 1 2 (98152901341856) false).map Grid.toRows)
private def box21980_12_gram64_left : Option (Grid 12) := box21980_12_gram64_leftRows.map Grid.ofRows
private theorem box21980_12_gram64_left_eq : splitChild? row21980Orientation.signs box21980_12_gram64_run0 0 0 1 2 (98152901341856) false = box21980_12_gram64_left := by decide +kernel

private def box21980_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram64_run0 0 0 1 2 (98152901341856) true).map Grid.toRows)
private def box21980_12_gram64_right : Option (Grid 12) := box21980_12_gram64_rightRows.map Grid.ofRows
private theorem box21980_12_gram64_right_eq : splitChild? row21980Orientation.signs box21980_12_gram64_run0 0 0 1 2 (98152901341856) true = box21980_12_gram64_right := by decide +kernel

private def box21980_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram64_left.bind (run row21980Orientation.signs 5 0x31626341632143213210))).map Grid.toRows)
private def box21980_12_gram65_run0 : Option (Grid 12) := box21980_12_gram65_run0Rows.map Grid.ofRows
private theorem box21980_12_gram65_run0_eq : (box21980_12_gram64_left.bind (run row21980Orientation.signs 5 0x31626341632143213210)) = box21980_12_gram65_run0 := by decide +kernel

private theorem box21980_12_gram65_run : box21980_12_gram64_left.bind (run row21980Orientation.signs 5 0x31626341632143213210) = box21980_12_gram65_run0 :=
  box21980_12_gram65_run0_eq

def box21980_12_gram65 : Tree 12 := .close 5 0x31626341632143213210
private theorem box21980_12_gram65_checked : box21980_12_gram65.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram65_run (by decide +kernel)

private def box21980_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram64_right.bind (run row21980Orientation.signs 12 0x637271322130742071203210738540315321432121303210))).map Grid.toRows)
private def box21980_12_gram66_run0 : Option (Grid 12) := box21980_12_gram66_run0Rows.map Grid.ofRows
private theorem box21980_12_gram66_run0_eq : (box21980_12_gram64_right.bind (run row21980Orientation.signs 12 0x637271322130742071203210738540315321432121303210)) = box21980_12_gram66_run0 := by decide +kernel

private theorem box21980_12_gram66_run : box21980_12_gram64_right.bind (run row21980Orientation.signs 12 0x637271322130742071203210738540315321432121303210) = box21980_12_gram66_run0 :=
  box21980_12_gram66_run0_eq

private def box21980_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram66_run0 0 0 1 6 (-87471497490501) false).map Grid.toRows)
private def box21980_12_gram66_left : Option (Grid 12) := box21980_12_gram66_leftRows.map Grid.ofRows
private theorem box21980_12_gram66_left_eq : splitChild? row21980Orientation.signs box21980_12_gram66_run0 0 0 1 6 (-87471497490501) false = box21980_12_gram66_left := by decide +kernel

private def box21980_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram66_run0 0 0 1 6 (-87471497490501) true).map Grid.toRows)
private def box21980_12_gram66_right : Option (Grid 12) := box21980_12_gram66_rightRows.map Grid.ofRows
private theorem box21980_12_gram66_right_eq : splitChild? row21980Orientation.signs box21980_12_gram66_run0 0 0 1 6 (-87471497490501) true = box21980_12_gram66_right := by decide +kernel

private def box21980_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram66_left.bind (run row21980Orientation.signs 5 0x631042767461b6416031))).map Grid.toRows)
private def box21980_12_gram67_run0 : Option (Grid 12) := box21980_12_gram67_run0Rows.map Grid.ofRows
private theorem box21980_12_gram67_run0_eq : (box21980_12_gram66_left.bind (run row21980Orientation.signs 5 0x631042767461b6416031)) = box21980_12_gram67_run0 := by decide +kernel

private theorem box21980_12_gram67_run : box21980_12_gram66_left.bind (run row21980Orientation.signs 5 0x631042767461b6416031) = box21980_12_gram67_run0 :=
  box21980_12_gram67_run0_eq

private def box21980_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram67_run0 0 0 1 2 (101788808286212) false).map Grid.toRows)
private def box21980_12_gram67_left : Option (Grid 12) := box21980_12_gram67_leftRows.map Grid.ofRows
private theorem box21980_12_gram67_left_eq : splitChild? row21980Orientation.signs box21980_12_gram67_run0 0 0 1 2 (101788808286212) false = box21980_12_gram67_left := by decide +kernel

private def box21980_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_12_gram67_run0 0 0 1 2 (101788808286212) true).map Grid.toRows)
private def box21980_12_gram67_right : Option (Grid 12) := box21980_12_gram67_rightRows.map Grid.ofRows
private theorem box21980_12_gram67_right_eq : splitChild? row21980Orientation.signs box21980_12_gram67_run0 0 0 1 2 (101788808286212) true = box21980_12_gram67_right := by decide +kernel

private def box21980_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram67_left.bind (run row21980Orientation.signs 2 0x10626021))).map Grid.toRows)
private def box21980_12_gram68_run0 : Option (Grid 12) := box21980_12_gram68_run0Rows.map Grid.ofRows
private theorem box21980_12_gram68_run0_eq : (box21980_12_gram67_left.bind (run row21980Orientation.signs 2 0x10626021)) = box21980_12_gram68_run0 := by decide +kernel

private theorem box21980_12_gram68_run : box21980_12_gram67_left.bind (run row21980Orientation.signs 2 0x10626021) = box21980_12_gram68_run0 :=
  box21980_12_gram68_run0_eq

def box21980_12_gram68 : Tree 12 := .close 2 0x10626021
private theorem box21980_12_gram68_checked : box21980_12_gram68.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box21980_12_gram68_run (by decide +kernel)

private def box21980_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram67_right.bind (run row21980Orientation.signs 32 0x90b5b065b094b693908398639563946365328032987186718271436163212130321063b9637261727162b3527132b25173215321b640213071203210b4a5b1a57385b065b6939163b352b052a1426532a132b251405154215321502121303210))).map Grid.toRows)
private def box21980_12_gram69_run0 : Option (Grid 12) := box21980_12_gram69_run0Rows.map Grid.ofRows
private theorem box21980_12_gram69_run0_eq : (box21980_12_gram67_right.bind (run row21980Orientation.signs 32 0x90b5b065b094b693908398639563946365328032987186718271436163212130321063b9637261727162b3527132b25173215321b640213071203210b4a5b1a57385b065b6939163b352b052a1426532a132b251405154215321502121303210)) = box21980_12_gram69_run0 := by decide +kernel

private def box21980_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram69_run0.bind (run row21980Orientation.signs 16 0x90b5b065b094b693908398639563946365328032987186718271436163212130))).map Grid.toRows)
private def box21980_12_gram69_run32 : Option (Grid 12) := box21980_12_gram69_run32Rows.map Grid.ofRows
private theorem box21980_12_gram69_run32_eq : (box21980_12_gram69_run0.bind (run row21980Orientation.signs 16 0x90b5b065b094b693908398639563946365328032987186718271436163212130)) = box21980_12_gram69_run32 := by decide +kernel

private theorem box21980_12_gram69_run : box21980_12_gram67_right.bind (run row21980Orientation.signs 48 0x90b5b065b094b693908398639563946365328032987186718271436163212130321063b9637261727162b3527132b25173215321b640213071203210b4a5b1a57385b065b6939163b352b052a1426532a132b251405154215321502121303210) = box21980_12_gram69_run32 :=
  run_from_eq row21980Orientation.signs 32 16 0x90b5b065b094b693908398639563946365328032987186718271436163212130321063b9637261727162b3527132b25173215321b640213071203210b4a5b1a57385b065b6939163b352b052a1426532a132b251405154215321502121303210 box21980_12_gram69_run0_eq (box21980_12_gram69_run32_eq)

def box21980_12_gram69 : Tree 12 := .close 48 0x90b5b065b094b693908398639563946365328032987186718271436163212130321063b9637261727162b3527132b25173215321b640213071203210b4a5b1a57385b065b6939163b352b052a1426532a132b251405154215321502121303210
private theorem box21980_12_gram69_checked : box21980_12_gram69.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram69_run (by decide +kernel)

def box21980_12_gram67 : Tree 12 := .split 5 0x631042767461b6416031 1 2 (101788808286212) box21980_12_gram68 box21980_12_gram69
private theorem box21980_12_gram67_checked : box21980_12_gram67.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram67_run box21980_12_gram67_left_eq box21980_12_gram67_right_eq box21980_12_gram68_checked box21980_12_gram69_checked

private def box21980_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram66_right.bind (run row21980Orientation.signs 2 0x32616310))).map Grid.toRows)
private def box21980_12_gram70_run0 : Option (Grid 12) := box21980_12_gram70_run0Rows.map Grid.ofRows
private theorem box21980_12_gram70_run0_eq : (box21980_12_gram66_right.bind (run row21980Orientation.signs 2 0x32616310)) = box21980_12_gram70_run0 := by decide +kernel

private theorem box21980_12_gram70_run : box21980_12_gram66_right.bind (run row21980Orientation.signs 2 0x32616310) = box21980_12_gram70_run0 :=
  box21980_12_gram70_run0_eq

def box21980_12_gram70 : Tree 12 := .close 2 0x32616310
private theorem box21980_12_gram70_checked : box21980_12_gram70.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram70_run (by decide +kernel)

def box21980_12_gram66 : Tree 12 := .split 12 0x637271322130742071203210738540315321432121303210 1 6 (-87471497490501) box21980_12_gram67 box21980_12_gram70
private theorem box21980_12_gram66_checked : box21980_12_gram66.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram66_run box21980_12_gram66_left_eq box21980_12_gram66_right_eq box21980_12_gram67_checked box21980_12_gram70_checked

def box21980_12_gram64 : Tree 12 := .split 1 0x6310 1 2 (98152901341856) box21980_12_gram65 box21980_12_gram66
private theorem box21980_12_gram64_checked : box21980_12_gram64.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram64_run box21980_12_gram64_left_eq box21980_12_gram64_right_eq box21980_12_gram65_checked box21980_12_gram66_checked

private def box21980_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram63_right.bind (run row21980Orientation.signs 7 0x2176617321737362716263216310))).map Grid.toRows)
private def box21980_12_gram71_run0 : Option (Grid 12) := box21980_12_gram71_run0Rows.map Grid.ofRows
private theorem box21980_12_gram71_run0_eq : (box21980_12_gram63_right.bind (run row21980Orientation.signs 7 0x2176617321737362716263216310)) = box21980_12_gram71_run0 := by decide +kernel

private theorem box21980_12_gram71_run : box21980_12_gram63_right.bind (run row21980Orientation.signs 7 0x2176617321737362716263216310) = box21980_12_gram71_run0 :=
  box21980_12_gram71_run0_eq

def box21980_12_gram71 : Tree 12 := .close 7 0x2176617321737362716263216310
private theorem box21980_12_gram71_checked : box21980_12_gram71.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram71_run (by decide +kernel)

def box21980_12_gram63 : Tree 12 := .split 0 0x0 1 6 (-80791617719561) box21980_12_gram64 box21980_12_gram71
private theorem box21980_12_gram63_checked : box21980_12_gram63.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram63_run box21980_12_gram63_left_eq box21980_12_gram63_right_eq box21980_12_gram64_checked box21980_12_gram71_checked

private def box21980_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_12_gram62_right.bind (run row21980Orientation.signs 3 0x863186216321))).map Grid.toRows)
private def box21980_12_gram72_run0 : Option (Grid 12) := box21980_12_gram72_run0Rows.map Grid.ofRows
private theorem box21980_12_gram72_run0_eq : (box21980_12_gram62_right.bind (run row21980Orientation.signs 3 0x863186216321)) = box21980_12_gram72_run0 := by decide +kernel

private theorem box21980_12_gram72_run : box21980_12_gram62_right.bind (run row21980Orientation.signs 3 0x863186216321) = box21980_12_gram72_run0 :=
  box21980_12_gram72_run0_eq

def box21980_12_gram72 : Tree 12 := .close 3 0x863186216321
private theorem box21980_12_gram72_checked : box21980_12_gram72.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box21980_12_gram72_run (by decide +kernel)

def box21980_12_gram62 : Tree 12 := .split 14 0x61727132213071203210738554327032432121303210825321303210 1 6 (-67431858177681) box21980_12_gram63 box21980_12_gram72
private theorem box21980_12_gram62_checked : box21980_12_gram62.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram62_run box21980_12_gram62_left_eq box21980_12_gram62_right_eq box21980_12_gram63_checked box21980_12_gram72_checked

def box21980_12_gram60 : Tree 12 := .split 14 0x21533210215321303210215321303210215321303210213063103210 1 2 (88202709894933) box21980_12_gram61 box21980_12_gram62
theorem box21980_12_gram60_checked : box21980_12_gram60.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram60_run box21980_12_gram60_left_eq box21980_12_gram60_right_eq box21980_12_gram61_checked box21980_12_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
