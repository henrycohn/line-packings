module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8141_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box8141_3_start : Option (Grid 12) := box8141_3_startRows.map Grid.ofRows
private theorem box8141_3_start_eq : (some (angleStart row8141Pattern row8141Cuts (204896190859312, 205265626766245))) = box8141_3_start := by decide +kernel

private def box8141_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_start.bind (run row8141Orientation.signs 16 0x40217598a498b398839772b6b2a592a5a28585ba87b9a9b8b498729496745142))).map Grid.toRows)
private def box8141_3_gram0_run0 : Option (Grid 12) := box8141_3_gram0_run0Rows.map Grid.ofRows
private theorem box8141_3_gram0_run0_eq : (box8141_3_start.bind (run row8141Orientation.signs 16 0x40217598a498b398839772b6b2a592a5a28585ba87b9a9b8b498729496745142)) = box8141_3_gram0_run0 := by decide +kernel

private theorem box8141_3_gram0_run : box8141_3_start.bind (run row8141Orientation.signs 16 0x40217598a498b398839772b6b2a592a5a28585ba87b9a9b8b498729496745142) = box8141_3_gram0_run0 :=
  box8141_3_gram0_run0_eq

private def box8141_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram0_run0 0 0 1 9 (114321979684313) false).map Grid.toRows)
private def box8141_3_gram0_left : Option (Grid 12) := box8141_3_gram0_leftRows.map Grid.ofRows
private theorem box8141_3_gram0_left_eq : splitChild? row8141Orientation.signs box8141_3_gram0_run0 0 0 1 9 (114321979684313) false = box8141_3_gram0_left := by decide +kernel

private def box8141_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram0_run0 0 0 1 9 (114321979684313) true).map Grid.toRows)
private def box8141_3_gram0_right : Option (Grid 12) := box8141_3_gram0_rightRows.map Grid.ofRows
private theorem box8141_3_gram0_right_eq : splitChild? row8141Orientation.signs box8141_3_gram0_run0 0 0 1 9 (114321979684313) true = box8141_3_gram0_right := by decide +kernel

private def box8141_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram0_left.bind (run row8141Orientation.signs 12 0x76b996b776b996b776b996b7964176b996b776b996b776b9))).map Grid.toRows)
private def box8141_3_gram1_run0 : Option (Grid 12) := box8141_3_gram1_run0Rows.map Grid.ofRows
private theorem box8141_3_gram1_run0_eq : (box8141_3_gram0_left.bind (run row8141Orientation.signs 12 0x76b996b776b996b776b996b7964176b996b776b996b776b9)) = box8141_3_gram1_run0 := by decide +kernel

private theorem box8141_3_gram1_run : box8141_3_gram0_left.bind (run row8141Orientation.signs 12 0x76b996b776b996b776b996b7964176b996b776b996b776b9) = box8141_3_gram1_run0 :=
  box8141_3_gram1_run0_eq

private def box8141_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram1_run0 0 0 1 7 (77890455522366) false).map Grid.toRows)
private def box8141_3_gram1_left : Option (Grid 12) := box8141_3_gram1_leftRows.map Grid.ofRows
private theorem box8141_3_gram1_left_eq : splitChild? row8141Orientation.signs box8141_3_gram1_run0 0 0 1 7 (77890455522366) false = box8141_3_gram1_left := by decide +kernel

private def box8141_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram1_run0 0 0 1 7 (77890455522366) true).map Grid.toRows)
private def box8141_3_gram1_right : Option (Grid 12) := box8141_3_gram1_rightRows.map Grid.ofRows
private theorem box8141_3_gram1_right_eq : splitChild? row8141Orientation.signs box8141_3_gram1_run0 0 0 1 7 (77890455522366) true = box8141_3_gram1_right := by decide +kernel

private theorem box8141_3_gram2_run : box8141_3_gram1_left.bind (run row8141Orientation.signs 0 0x0) = box8141_3_gram1_left :=
  run_from_zero row8141Orientation.signs 0 box8141_3_gram1_left

private def box8141_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram1_left 0 0 1 9 (69819217715587) false).map Grid.toRows)
private def box8141_3_gram2_left : Option (Grid 12) := box8141_3_gram2_leftRows.map Grid.ofRows
private theorem box8141_3_gram2_left_eq : splitChild? row8141Orientation.signs box8141_3_gram1_left 0 0 1 9 (69819217715587) false = box8141_3_gram2_left := by decide +kernel

private def box8141_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram1_left 0 0 1 9 (69819217715587) true).map Grid.toRows)
private def box8141_3_gram2_right : Option (Grid 12) := box8141_3_gram2_rightRows.map Grid.ofRows
private theorem box8141_3_gram2_right_eq : splitChild? row8141Orientation.signs box8141_3_gram1_left 0 0 1 9 (69819217715587) true = box8141_3_gram2_right := by decide +kernel

private def box8141_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram2_left.bind (run row8141Orientation.signs 3 0x97b676919671))).map Grid.toRows)
private def box8141_3_gram3_run0 : Option (Grid 12) := box8141_3_gram3_run0Rows.map Grid.ofRows
private theorem box8141_3_gram3_run0_eq : (box8141_3_gram2_left.bind (run row8141Orientation.signs 3 0x97b676919671)) = box8141_3_gram3_run0 := by decide +kernel

private theorem box8141_3_gram3_run : box8141_3_gram2_left.bind (run row8141Orientation.signs 3 0x97b676919671) = box8141_3_gram3_run0 :=
  box8141_3_gram3_run0_eq

def box8141_3_gram3 : Tree 12 := .close 3 0x97b676919671
private theorem box8141_3_gram3_checked : box8141_3_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_3_gram3_run (by decide +kernel)

private def box8141_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram2_right.bind (run row8141Orientation.signs 13 0x96b776b996b776b996b776b996b776b996b776b9b198b1949641))).map Grid.toRows)
private def box8141_3_gram4_run0 : Option (Grid 12) := box8141_3_gram4_run0Rows.map Grid.ofRows
private theorem box8141_3_gram4_run0_eq : (box8141_3_gram2_right.bind (run row8141Orientation.signs 13 0x96b776b996b776b996b776b996b776b996b776b9b198b1949641)) = box8141_3_gram4_run0 := by decide +kernel

private theorem box8141_3_gram4_run : box8141_3_gram2_right.bind (run row8141Orientation.signs 13 0x96b776b996b776b996b776b996b776b996b776b9b198b1949641) = box8141_3_gram4_run0 :=
  box8141_3_gram4_run0_eq

private def box8141_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram4_run0 0 0 1 7 (47359360339504) false).map Grid.toRows)
private def box8141_3_gram4_left : Option (Grid 12) := box8141_3_gram4_leftRows.map Grid.ofRows
private theorem box8141_3_gram4_left_eq : splitChild? row8141Orientation.signs box8141_3_gram4_run0 0 0 1 7 (47359360339504) false = box8141_3_gram4_left := by decide +kernel

private def box8141_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram4_run0 0 0 1 7 (47359360339504) true).map Grid.toRows)
private def box8141_3_gram4_right : Option (Grid 12) := box8141_3_gram4_rightRows.map Grid.ofRows
private theorem box8141_3_gram4_right_eq : splitChild? row8141Orientation.signs box8141_3_gram4_run0 0 0 1 7 (47359360339504) true = box8141_3_gram4_right := by decide +kernel

private def box8141_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671))).map Grid.toRows)
private def box8141_3_gram5_run0 : Option (Grid 12) := box8141_3_gram5_run0Rows.map Grid.ofRows
private theorem box8141_3_gram5_run0_eq : (box8141_3_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671)) = box8141_3_gram5_run0 := by decide +kernel

private theorem box8141_3_gram5_run : box8141_3_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671) = box8141_3_gram5_run0 :=
  box8141_3_gram5_run0_eq

def box8141_3_gram5 : Tree 12 := .close 3 0x97b676919671
private theorem box8141_3_gram5_checked : box8141_3_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_3_gram5_run (by decide +kernel)

private def box8141_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram4_right.bind (run row8141Orientation.signs 10 0x107370919041903191b7b197b173907340717031))).map Grid.toRows)
private def box8141_3_gram6_run0 : Option (Grid 12) := box8141_3_gram6_run0Rows.map Grid.ofRows
private theorem box8141_3_gram6_run0_eq : (box8141_3_gram4_right.bind (run row8141Orientation.signs 10 0x107370919041903191b7b197b173907340717031)) = box8141_3_gram6_run0 := by decide +kernel

private theorem box8141_3_gram6_run : box8141_3_gram4_right.bind (run row8141Orientation.signs 10 0x107370919041903191b7b197b173907340717031) = box8141_3_gram6_run0 :=
  box8141_3_gram6_run0_eq

def box8141_3_gram6 : Tree 12 := .close 10 0x107370919041903191b7b197b173907340717031
private theorem box8141_3_gram6_checked : box8141_3_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box8141_3_gram6_run (by decide +kernel)

def box8141_3_gram4 : Tree 12 := .split 13 0x96b776b996b776b996b776b996b776b996b776b9b198b1949641 1 7 (47359360339504) box8141_3_gram5 box8141_3_gram6
private theorem box8141_3_gram4_checked : box8141_3_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_3_gram4_run box8141_3_gram4_left_eq box8141_3_gram4_right_eq box8141_3_gram5_checked box8141_3_gram6_checked

def box8141_3_gram2 : Tree 12 := .split 0 0x0 1 9 (69819217715587) box8141_3_gram3 box8141_3_gram4
private theorem box8141_3_gram2_checked : box8141_3_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_3_gram2_run box8141_3_gram2_left_eq box8141_3_gram2_right_eq box8141_3_gram3_checked box8141_3_gram4_checked

private def box8141_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram1_right.bind (run row8141Orientation.signs 25 0x91b851b8b194b4734371713081b9b173703171307031713070317130b19491647031713096b79073703176b996b771434371))).map Grid.toRows)
private def box8141_3_gram7_run0 : Option (Grid 12) := box8141_3_gram7_run0Rows.map Grid.ofRows
private theorem box8141_3_gram7_run0_eq : (box8141_3_gram1_right.bind (run row8141Orientation.signs 25 0x91b851b8b194b4734371713081b9b173703171307031713070317130b19491647031713096b79073703176b996b771434371)) = box8141_3_gram7_run0 := by decide +kernel

private theorem box8141_3_gram7_run : box8141_3_gram1_right.bind (run row8141Orientation.signs 25 0x91b851b8b194b4734371713081b9b173703171307031713070317130b19491647031713096b79073703176b996b771434371) = box8141_3_gram7_run0 :=
  box8141_3_gram7_run0_eq

private def box8141_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram7_run0 0 0 1 9 (72312665418696) false).map Grid.toRows)
private def box8141_3_gram7_left : Option (Grid 12) := box8141_3_gram7_leftRows.map Grid.ofRows
private theorem box8141_3_gram7_left_eq : splitChild? row8141Orientation.signs box8141_3_gram7_run0 0 0 1 9 (72312665418696) false = box8141_3_gram7_left := by decide +kernel

private def box8141_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram7_run0 0 0 1 9 (72312665418696) true).map Grid.toRows)
private def box8141_3_gram7_right : Option (Grid 12) := box8141_3_gram7_rightRows.map Grid.ofRows
private theorem box8141_3_gram7_right_eq : splitChild? row8141Orientation.signs box8141_3_gram7_run0 0 0 1 9 (72312665418696) true = box8141_3_gram7_right := by decide +kernel

private def box8141_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram7_left.bind (run row8141Orientation.signs 13 0x908580945094986496b154918091409196419041804190314031))).map Grid.toRows)
private def box8141_3_gram8_run0 : Option (Grid 12) := box8141_3_gram8_run0Rows.map Grid.ofRows
private theorem box8141_3_gram8_run0_eq : (box8141_3_gram7_left.bind (run row8141Orientation.signs 13 0x908580945094986496b154918091409196419041804190314031)) = box8141_3_gram8_run0 := by decide +kernel

private theorem box8141_3_gram8_run : box8141_3_gram7_left.bind (run row8141Orientation.signs 13 0x908580945094986496b154918091409196419041804190314031) = box8141_3_gram8_run0 :=
  box8141_3_gram8_run0_eq

def box8141_3_gram8 : Tree 12 := .close 13 0x908580945094986496b154918091409196419041804190314031
private theorem box8141_3_gram8_checked : box8141_3_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box8141_3_gram8_run (by decide +kernel)

private def box8141_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram7_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2b1b261b370217072407130b19872b6a1b5b2a5a285816472618241703140315190219072307130321051b890b792a5a285b0856194a184b17396b176b18091509143718241703151902190b370713081b9b19890b7b097b085b173b06260718041703180745091409190314031))).map Grid.toRows)
private def box8141_3_gram9_run0 : Option (Grid 12) := box8141_3_gram9_run0Rows.map Grid.ofRows
private theorem box8141_3_gram9_run0_eq : (box8141_3_gram7_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2b1b261b370217072407130b19872b6a1b5b2a5a285816472618241703140315190219072307130321051b890b792a5a285b0856194a184b17396b176b18091509143718241703151902190b370713081b9b19890b7b097b085b173b06260718041703180745091409190314031)) = box8141_3_gram9_run0 := by decide +kernel

private def box8141_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram9_run0.bind (run row8141Orientation.signs 28 0x721072b621b6b2a5b173a2b1b261b370217072407130b19872b6a1b5b2a5a285816472618241703140315190219072307130321051b890b7))).map Grid.toRows)
private def box8141_3_gram9_run32 : Option (Grid 12) := box8141_3_gram9_run32Rows.map Grid.ofRows
private theorem box8141_3_gram9_run32_eq : (box8141_3_gram9_run0.bind (run row8141Orientation.signs 28 0x721072b621b6b2a5b173a2b1b261b370217072407130b19872b6a1b5b2a5a285816472618241703140315190219072307130321051b890b7)) = box8141_3_gram9_run32 := by decide +kernel

private theorem box8141_3_gram9_run : box8141_3_gram7_right.bind (run row8141Orientation.signs 60 0x721072b621b6b2a5b173a2b1b261b370217072407130b19872b6a1b5b2a5a285816472618241703140315190219072307130321051b890b792a5a285b0856194a184b17396b176b18091509143718241703151902190b370713081b9b19890b7b097b085b173b06260718041703180745091409190314031) = box8141_3_gram9_run32 :=
  run_from_eq row8141Orientation.signs 32 28 0x721072b621b6b2a5b173a2b1b261b370217072407130b19872b6a1b5b2a5a285816472618241703140315190219072307130321051b890b792a5a285b0856194a184b17396b176b18091509143718241703151902190b370713081b9b19890b7b097b085b173b06260718041703180745091409190314031 box8141_3_gram9_run0_eq (box8141_3_gram9_run32_eq)

def box8141_3_gram9 : Tree 12 := .close 60 0x721072b621b6b2a5b173a2b1b261b370217072407130b19872b6a1b5b2a5a285816472618241703140315190219072307130321051b890b792a5a285b0856194a184b17396b176b18091509143718241703151902190b370713081b9b19890b7b097b085b173b06260718041703180745091409190314031
private theorem box8141_3_gram9_checked : box8141_3_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box8141_3_gram9_run (by decide +kernel)

def box8141_3_gram7 : Tree 12 := .split 25 0x91b851b8b194b4734371713081b9b173703171307031713070317130b19491647031713096b79073703176b996b771434371 1 9 (72312665418696) box8141_3_gram8 box8141_3_gram9
private theorem box8141_3_gram7_checked : box8141_3_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_3_gram7_run box8141_3_gram7_left_eq box8141_3_gram7_right_eq box8141_3_gram8_checked box8141_3_gram9_checked

def box8141_3_gram1 : Tree 12 := .split 12 0x76b996b776b996b776b996b7964176b996b776b996b776b9 1 7 (77890455522366) box8141_3_gram2 box8141_3_gram7
private theorem box8141_3_gram1_checked : box8141_3_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_3_gram1_run box8141_3_gram1_left_eq box8141_3_gram1_right_eq box8141_3_gram2_checked box8141_3_gram7_checked

private def box8141_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram0_right.bind (run row8141Orientation.signs 3 0x76b996b776b9))).map Grid.toRows)
private def box8141_3_gram10_run0 : Option (Grid 12) := box8141_3_gram10_run0Rows.map Grid.ofRows
private theorem box8141_3_gram10_run0_eq : (box8141_3_gram0_right.bind (run row8141Orientation.signs 3 0x76b996b776b9)) = box8141_3_gram10_run0 := by decide +kernel

private theorem box8141_3_gram10_run : box8141_3_gram0_right.bind (run row8141Orientation.signs 3 0x76b996b776b9) = box8141_3_gram10_run0 :=
  box8141_3_gram10_run0_eq

private def box8141_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram10_run0 0 0 1 7 (76349307059787) false).map Grid.toRows)
private def box8141_3_gram10_left : Option (Grid 12) := box8141_3_gram10_leftRows.map Grid.ofRows
private theorem box8141_3_gram10_left_eq : splitChild? row8141Orientation.signs box8141_3_gram10_run0 0 0 1 7 (76349307059787) false = box8141_3_gram10_left := by decide +kernel

private def box8141_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram10_run0 0 0 1 7 (76349307059787) true).map Grid.toRows)
private def box8141_3_gram10_right : Option (Grid 12) := box8141_3_gram10_rightRows.map Grid.ofRows
private theorem box8141_3_gram10_right_eq : splitChild? row8141Orientation.signs box8141_3_gram10_run0 0 0 1 7 (76349307059787) true = box8141_3_gram10_right := by decide +kernel

private def box8141_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram10_left.bind (run row8141Orientation.signs 4 0x76b996b776b996b7))).map Grid.toRows)
private def box8141_3_gram11_run0 : Option (Grid 12) := box8141_3_gram11_run0Rows.map Grid.ofRows
private theorem box8141_3_gram11_run0_eq : (box8141_3_gram10_left.bind (run row8141Orientation.signs 4 0x76b996b776b996b7)) = box8141_3_gram11_run0 := by decide +kernel

private theorem box8141_3_gram11_run : box8141_3_gram10_left.bind (run row8141Orientation.signs 4 0x76b996b776b996b7) = box8141_3_gram11_run0 :=
  box8141_3_gram11_run0_eq

private def box8141_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram11_run0 0 0 1 9 (159793803225279) false).map Grid.toRows)
private def box8141_3_gram11_left : Option (Grid 12) := box8141_3_gram11_leftRows.map Grid.ofRows
private theorem box8141_3_gram11_left_eq : splitChild? row8141Orientation.signs box8141_3_gram11_run0 0 0 1 9 (159793803225279) false = box8141_3_gram11_left := by decide +kernel

private def box8141_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram11_run0 0 0 1 9 (159793803225279) true).map Grid.toRows)
private def box8141_3_gram11_right : Option (Grid 12) := box8141_3_gram11_rightRows.map Grid.ofRows
private theorem box8141_3_gram11_right_eq : splitChild? row8141Orientation.signs box8141_3_gram11_run0 0 0 1 9 (159793803225279) true = box8141_3_gram11_right := by decide +kernel

private theorem box8141_3_gram12_run : box8141_3_gram11_left.bind (run row8141Orientation.signs 0 0x0) = box8141_3_gram11_left :=
  run_from_zero row8141Orientation.signs 0 box8141_3_gram11_left

private def box8141_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram11_left 0 0 1 7 (46588786108214) false).map Grid.toRows)
private def box8141_3_gram12_left : Option (Grid 12) := box8141_3_gram12_leftRows.map Grid.ofRows
private theorem box8141_3_gram12_left_eq : splitChild? row8141Orientation.signs box8141_3_gram11_left 0 0 1 7 (46588786108214) false = box8141_3_gram12_left := by decide +kernel

private def box8141_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram11_left 0 0 1 7 (46588786108214) true).map Grid.toRows)
private def box8141_3_gram12_right : Option (Grid 12) := box8141_3_gram12_rightRows.map Grid.ofRows
private theorem box8141_3_gram12_right_eq : splitChild? row8141Orientation.signs box8141_3_gram11_left 0 0 1 7 (46588786108214) true = box8141_3_gram12_right := by decide +kernel

private def box8141_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram12_left.bind (run row8141Orientation.signs 32 0x82b672b6b276b2a5a28521747042407172402130321082b672b6b276b2a5a2857042407172402130321082b6b27621747042407172402130321070424071704272b6b2a5a285213082b6b2767240b17340717031))).map Grid.toRows)
private def box8141_3_gram13_run0 : Option (Grid 12) := box8141_3_gram13_run0Rows.map Grid.ofRows
private theorem box8141_3_gram13_run0_eq : (box8141_3_gram12_left.bind (run row8141Orientation.signs 32 0x82b672b6b276b2a5a28521747042407172402130321082b672b6b276b2a5a2857042407172402130321082b6b27621747042407172402130321070424071704272b6b2a5a285213082b6b2767240b17340717031)) = box8141_3_gram13_run0 := by decide +kernel

private def box8141_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram13_run0.bind (run row8141Orientation.signs 10 0x82b672b6b276b2a5a28521747042407172402130))).map Grid.toRows)
private def box8141_3_gram13_run32 : Option (Grid 12) := box8141_3_gram13_run32Rows.map Grid.ofRows
private theorem box8141_3_gram13_run32_eq : (box8141_3_gram13_run0.bind (run row8141Orientation.signs 10 0x82b672b6b276b2a5a28521747042407172402130)) = box8141_3_gram13_run32 := by decide +kernel

private theorem box8141_3_gram13_run : box8141_3_gram12_left.bind (run row8141Orientation.signs 42 0x82b672b6b276b2a5a28521747042407172402130321082b672b6b276b2a5a2857042407172402130321082b6b27621747042407172402130321070424071704272b6b2a5a285213082b6b2767240b17340717031) = box8141_3_gram13_run32 :=
  run_from_eq row8141Orientation.signs 32 10 0x82b672b6b276b2a5a28521747042407172402130321082b672b6b276b2a5a2857042407172402130321082b6b27621747042407172402130321070424071704272b6b2a5a285213082b6b2767240b17340717031 box8141_3_gram13_run0_eq (box8141_3_gram13_run32_eq)

private def box8141_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram13_run32 0 0 1 9 (137057891454796) false).map Grid.toRows)
private def box8141_3_gram13_left : Option (Grid 12) := box8141_3_gram13_leftRows.map Grid.ofRows
private theorem box8141_3_gram13_left_eq : splitChild? row8141Orientation.signs box8141_3_gram13_run32 0 0 1 9 (137057891454796) false = box8141_3_gram13_left := by decide +kernel

private def box8141_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram13_run32 0 0 1 9 (137057891454796) true).map Grid.toRows)
private def box8141_3_gram13_right : Option (Grid 12) := box8141_3_gram13_rightRows.map Grid.ofRows
private theorem box8141_3_gram13_right_eq : splitChild? row8141Orientation.signs box8141_3_gram13_run32 0 0 1 9 (137057891454796) true = box8141_3_gram13_right := by decide +kernel

private def box8141_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram13_left.bind (run row8141Orientation.signs 32 0x72612130321076b996b721b772b6b276b2a5a2856194829396719271726193212130321085ba76b9b59896b772b6b2a592a5a285619421749864769196712130321076b996b782b672b6b276b2a5a285217496b176b1724021303210b19782b672b6b276b2a5a285b19421744071724021303210))).map Grid.toRows)
private def box8141_3_gram14_run0 : Option (Grid 12) := box8141_3_gram14_run0Rows.map Grid.ofRows
private theorem box8141_3_gram14_run0_eq : (box8141_3_gram13_left.bind (run row8141Orientation.signs 32 0x72612130321076b996b721b772b6b276b2a5a2856194829396719271726193212130321085ba76b9b59896b772b6b2a592a5a285619421749864769196712130321076b996b782b672b6b276b2a5a285217496b176b1724021303210b19782b672b6b276b2a5a285b19421744071724021303210)) = box8141_3_gram14_run0 := by decide +kernel

private def box8141_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram14_run0.bind (run row8141Orientation.signs 26 0x72612130321076b996b721b772b6b276b2a5a2856194829396719271726193212130321085ba76b9b59896b772b6b2a592a5a285))).map Grid.toRows)
private def box8141_3_gram14_run32 : Option (Grid 12) := box8141_3_gram14_run32Rows.map Grid.ofRows
private theorem box8141_3_gram14_run32_eq : (box8141_3_gram14_run0.bind (run row8141Orientation.signs 26 0x72612130321076b996b721b772b6b276b2a5a2856194829396719271726193212130321085ba76b9b59896b772b6b2a592a5a285)) = box8141_3_gram14_run32 := by decide +kernel

private theorem box8141_3_gram14_run : box8141_3_gram13_left.bind (run row8141Orientation.signs 58 0x72612130321076b996b721b772b6b276b2a5a2856194829396719271726193212130321085ba76b9b59896b772b6b2a592a5a285619421749864769196712130321076b996b782b672b6b276b2a5a285217496b176b1724021303210b19782b672b6b276b2a5a285b19421744071724021303210) = box8141_3_gram14_run32 :=
  run_from_eq row8141Orientation.signs 32 26 0x72612130321076b996b721b772b6b276b2a5a2856194829396719271726193212130321085ba76b9b59896b772b6b2a592a5a285619421749864769196712130321076b996b782b672b6b276b2a5a285217496b176b1724021303210b19782b672b6b276b2a5a285b19421744071724021303210 box8141_3_gram14_run0_eq (box8141_3_gram14_run32_eq)

def box8141_3_gram14 : Tree 12 := .close 58 0x72612130321076b996b721b772b6b276b2a5a2856194829396719271726193212130321085ba76b9b59896b772b6b2a592a5a285619421749864769196712130321076b996b782b672b6b276b2a5a285217496b176b1724021303210b19782b672b6b276b2a5a285b19421744071724021303210
private theorem box8141_3_gram14_checked : box8141_3_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box8141_3_gram14_run (by decide +kernel)

private def box8141_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram13_right.bind (run row8141Orientation.signs 32 0x82b672b6b276b2a5a285217470424071724082b672b6b276b2a5a28570424071724021307042407182b672b6b276b2a5a285704240717240321082b672b6b276b2a5a28570424071724082b672b6b276b2a5a2857042407170424071724082b6b276704276b140717240b19772b6b2a5a285b194))).map Grid.toRows)
private def box8141_3_gram15_run0 : Option (Grid 12) := box8141_3_gram15_run0Rows.map Grid.ofRows
private theorem box8141_3_gram15_run0_eq : (box8141_3_gram13_right.bind (run row8141Orientation.signs 32 0x82b672b6b276b2a5a285217470424071724082b672b6b276b2a5a28570424071724021307042407182b672b6b276b2a5a285704240717240321082b672b6b276b2a5a28570424071724082b672b6b276b2a5a2857042407170424071724082b6b276704276b140717240b19772b6b2a5a285b194)) = box8141_3_gram15_run0 := by decide +kernel

private def box8141_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram15_run0.bind (run row8141Orientation.signs 26 0x82b672b6b276b2a5a285217470424071724082b672b6b276b2a5a28570424071724021307042407182b672b6b276b2a5a2857042))).map Grid.toRows)
private def box8141_3_gram15_run32 : Option (Grid 12) := box8141_3_gram15_run32Rows.map Grid.ofRows
private theorem box8141_3_gram15_run32_eq : (box8141_3_gram15_run0.bind (run row8141Orientation.signs 26 0x82b672b6b276b2a5a285217470424071724082b672b6b276b2a5a28570424071724021307042407182b672b6b276b2a5a2857042)) = box8141_3_gram15_run32 := by decide +kernel

private theorem box8141_3_gram15_run : box8141_3_gram13_right.bind (run row8141Orientation.signs 58 0x82b672b6b276b2a5a285217470424071724082b672b6b276b2a5a28570424071724021307042407182b672b6b276b2a5a285704240717240321082b672b6b276b2a5a28570424071724082b672b6b276b2a5a2857042407170424071724082b6b276704276b140717240b19772b6b2a5a285b194) = box8141_3_gram15_run32 :=
  run_from_eq row8141Orientation.signs 32 26 0x82b672b6b276b2a5a285217470424071724082b672b6b276b2a5a28570424071724021307042407182b672b6b276b2a5a285704240717240321082b672b6b276b2a5a28570424071724082b672b6b276b2a5a2857042407170424071724082b6b276704276b140717240b19772b6b2a5a285b194 box8141_3_gram15_run0_eq (box8141_3_gram15_run32_eq)

private def box8141_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram15_run32 0 0 1 7 (31708525632428) false).map Grid.toRows)
private def box8141_3_gram15_left : Option (Grid 12) := box8141_3_gram15_leftRows.map Grid.ofRows
private theorem box8141_3_gram15_left_eq : splitChild? row8141Orientation.signs box8141_3_gram15_run32 0 0 1 7 (31708525632428) false = box8141_3_gram15_left := by decide +kernel

private def box8141_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram15_run32 0 0 1 7 (31708525632428) true).map Grid.toRows)
private def box8141_3_gram15_right : Option (Grid 12) := box8141_3_gram15_rightRows.map Grid.ofRows
private theorem box8141_3_gram15_right_eq : splitChild? row8141Orientation.signs box8141_3_gram15_run32 0 0 1 7 (31708525632428) true = box8141_3_gram15_right := by decide +kernel

private def box8141_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram15_left.bind (run row8141Orientation.signs 27 0x716461727462764276b14271726174212130321072b6b2a5a2956174217476b19241742121303210a297b19792a52174724121303210))).map Grid.toRows)
private def box8141_3_gram16_run0 : Option (Grid 12) := box8141_3_gram16_run0Rows.map Grid.ofRows
private theorem box8141_3_gram16_run0_eq : (box8141_3_gram15_left.bind (run row8141Orientation.signs 27 0x716461727462764276b14271726174212130321072b6b2a5a2956174217476b19241742121303210a297b19792a52174724121303210)) = box8141_3_gram16_run0 := by decide +kernel

private theorem box8141_3_gram16_run : box8141_3_gram15_left.bind (run row8141Orientation.signs 27 0x716461727462764276b14271726174212130321072b6b2a5a2956174217476b19241742121303210a297b19792a52174724121303210) = box8141_3_gram16_run0 :=
  box8141_3_gram16_run0_eq

def box8141_3_gram16 : Tree 12 := .close 27 0x716461727462764276b14271726174212130321072b6b2a5a2956174217476b19241742121303210a297b19792a52174724121303210
private theorem box8141_3_gram16_checked : box8141_3_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box8141_3_gram16_run (by decide +kernel)

private def box8141_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram15_right.bind (run row8141Orientation.signs 16 0x70424271407174217021217072b6b2a5a295a285217492437042437140717031))).map Grid.toRows)
private def box8141_3_gram17_run0 : Option (Grid 12) := box8141_3_gram17_run0Rows.map Grid.ofRows
private theorem box8141_3_gram17_run0_eq : (box8141_3_gram15_right.bind (run row8141Orientation.signs 16 0x70424271407174217021217072b6b2a5a295a285217492437042437140717031)) = box8141_3_gram17_run0 := by decide +kernel

private theorem box8141_3_gram17_run : box8141_3_gram15_right.bind (run row8141Orientation.signs 16 0x70424271407174217021217072b6b2a5a295a285217492437042437140717031) = box8141_3_gram17_run0 :=
  box8141_3_gram17_run0_eq

def box8141_3_gram17 : Tree 12 := .close 16 0x70424271407174217021217072b6b2a5a295a285217492437042437140717031
private theorem box8141_3_gram17_checked : box8141_3_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box8141_3_gram17_run (by decide +kernel)

def box8141_3_gram15 : Tree 12 := .split 58 0x82b672b6b276b2a5a285217470424071724082b672b6b276b2a5a28570424071724021307042407182b672b6b276b2a5a285704240717240321082b672b6b276b2a5a28570424071724082b672b6b276b2a5a2857042407170424071724082b6b276704276b140717240b19772b6b2a5a285b194 1 7 (31708525632428) box8141_3_gram16 box8141_3_gram17
private theorem box8141_3_gram15_checked : box8141_3_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box8141_3_gram15_run box8141_3_gram15_left_eq box8141_3_gram15_right_eq box8141_3_gram16_checked box8141_3_gram17_checked

def box8141_3_gram13 : Tree 12 := .split 42 0x82b672b6b276b2a5a28521747042407172402130321082b672b6b276b2a5a2857042407172402130321082b6b27621747042407172402130321070424071704272b6b2a5a285213082b6b2767240b17340717031 1 9 (137057891454796) box8141_3_gram14 box8141_3_gram15
private theorem box8141_3_gram13_checked : box8141_3_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box8141_3_gram13_run box8141_3_gram13_left_eq box8141_3_gram13_right_eq box8141_3_gram14_checked box8141_3_gram15_checked

private def box8141_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram12_right.bind (run row8141Orientation.signs 16 0x721072b621b6b2a5a297a29572959243724032402140b194b173437140717031))).map Grid.toRows)
private def box8141_3_gram18_run0 : Option (Grid 12) := box8141_3_gram18_run0Rows.map Grid.ofRows
private theorem box8141_3_gram18_run0_eq : (box8141_3_gram12_right.bind (run row8141Orientation.signs 16 0x721072b621b6b2a5a297a29572959243724032402140b194b173437140717031)) = box8141_3_gram18_run0 := by decide +kernel

private theorem box8141_3_gram18_run : box8141_3_gram12_right.bind (run row8141Orientation.signs 16 0x721072b621b6b2a5a297a29572959243724032402140b194b173437140717031) = box8141_3_gram18_run0 :=
  box8141_3_gram18_run0_eq

def box8141_3_gram18 : Tree 12 := .close 16 0x721072b621b6b2a5a297a29572959243724032402140b194b173437140717031
private theorem box8141_3_gram18_checked : box8141_3_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box8141_3_gram18_run (by decide +kernel)

def box8141_3_gram12 : Tree 12 := .split 0 0x0 1 7 (46588786108214) box8141_3_gram13 box8141_3_gram18
private theorem box8141_3_gram12_checked : box8141_3_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box8141_3_gram12_run box8141_3_gram12_left_eq box8141_3_gram12_right_eq box8141_3_gram13_checked box8141_3_gram18_checked

private theorem box8141_3_gram19_run : box8141_3_gram11_right.bind (run row8141Orientation.signs 0 0x0) = box8141_3_gram11_right :=
  run_from_zero row8141Orientation.signs 0 box8141_3_gram11_right

private def box8141_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram11_right 0 0 1 7 (46588786108214) false).map Grid.toRows)
private def box8141_3_gram19_left : Option (Grid 12) := box8141_3_gram19_leftRows.map Grid.ofRows
private theorem box8141_3_gram19_left_eq : splitChild? row8141Orientation.signs box8141_3_gram11_right 0 0 1 7 (46588786108214) false = box8141_3_gram19_left := by decide +kernel

private def box8141_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram11_right 0 0 1 7 (46588786108214) true).map Grid.toRows)
private def box8141_3_gram19_right : Option (Grid 12) := box8141_3_gram19_rightRows.map Grid.ofRows
private theorem box8141_3_gram19_right_eq : splitChild? row8141Orientation.signs box8141_3_gram11_right 0 0 1 7 (46588786108214) true = box8141_3_gram19_right := by decide +kernel

private def box8141_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram19_left.bind (run row8141Orientation.signs 32 0x74212130321074a872b6b2a52174a273a472a342427172402130321072b6b2a5a2952174a273a34240719241432172402130321072b6b2a5a295a28521747042407192412130321082b672b6b276b2a5a295217470424071924172402130321072b6b2a5a295704240719241213032102174704272b6b2a5a285213082b6b2767240324043103210437140717031))).map Grid.toRows)
private def box8141_3_gram20_run0 : Option (Grid 12) := box8141_3_gram20_run0Rows.map Grid.ofRows
private theorem box8141_3_gram20_run0_eq : (box8141_3_gram19_left.bind (run row8141Orientation.signs 32 0x74212130321074a872b6b2a52174a273a472a342427172402130321072b6b2a5a2952174a273a34240719241432172402130321072b6b2a5a295a28521747042407192412130321082b672b6b276b2a5a295217470424071924172402130321072b6b2a5a295704240719241213032102174704272b6b2a5a285213082b6b2767240324043103210437140717031)) = box8141_3_gram20_run0 := by decide +kernel

private def box8141_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram20_run0.bind (run row8141Orientation.signs 32 0x74212130321074a872b6b2a52174a273a472a342427172402130321072b6b2a5a2952174a273a34240719241432172402130321072b6b2a5a295a28521747042407192412130321082b672b6b276))).map Grid.toRows)
private def box8141_3_gram20_run32 : Option (Grid 12) := box8141_3_gram20_run32Rows.map Grid.ofRows
private theorem box8141_3_gram20_run32_eq : (box8141_3_gram20_run0.bind (run row8141Orientation.signs 32 0x74212130321074a872b6b2a52174a273a472a342427172402130321072b6b2a5a2952174a273a34240719241432172402130321072b6b2a5a295a28521747042407192412130321082b672b6b276)) = box8141_3_gram20_run32 := by decide +kernel

private def box8141_3_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram20_run32.bind (run row8141Orientation.signs 7 0x74212130321074a872b6b2a52174))).map Grid.toRows)
private def box8141_3_gram20_run64 : Option (Grid 12) := box8141_3_gram20_run64Rows.map Grid.ofRows
private theorem box8141_3_gram20_run64_eq : (box8141_3_gram20_run32.bind (run row8141Orientation.signs 7 0x74212130321074a872b6b2a52174)) = box8141_3_gram20_run64 := by decide +kernel

private theorem box8141_3_gram20_run : box8141_3_gram19_left.bind (run row8141Orientation.signs 71 0x74212130321074a872b6b2a52174a273a472a342427172402130321072b6b2a5a2952174a273a34240719241432172402130321072b6b2a5a295a28521747042407192412130321082b672b6b276b2a5a295217470424071924172402130321072b6b2a5a295704240719241213032102174704272b6b2a5a285213082b6b2767240324043103210437140717031) = box8141_3_gram20_run64 :=
  run_from_eq row8141Orientation.signs 32 39 0x74212130321074a872b6b2a52174a273a472a342427172402130321072b6b2a5a2952174a273a34240719241432172402130321072b6b2a5a295a28521747042407192412130321082b672b6b276b2a5a295217470424071924172402130321072b6b2a5a295704240719241213032102174704272b6b2a5a285213082b6b2767240324043103210437140717031 box8141_3_gram20_run0_eq (run_from_eq row8141Orientation.signs 32 7 0x74212130321074a872b6b2a52174a273a472a342427172402130321072b6b2a5a2952174a273a34240719241432172402130321072b6b2a5a295a28521747042407192412130321082b672b6b276 box8141_3_gram20_run32_eq (box8141_3_gram20_run64_eq))

def box8141_3_gram20 : Tree 12 := .close 71 0x74212130321074a872b6b2a52174a273a472a342427172402130321072b6b2a5a2952174a273a34240719241432172402130321072b6b2a5a295a28521747042407192412130321082b672b6b276b2a5a295217470424071924172402130321072b6b2a5a295704240719241213032102174704272b6b2a5a285213082b6b2767240324043103210437140717031
private theorem box8141_3_gram20_checked : box8141_3_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box8141_3_gram20_run (by decide +kernel)

private def box8141_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram19_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_3_gram21_run0 : Option (Grid 12) := box8141_3_gram21_run0Rows.map Grid.ofRows
private theorem box8141_3_gram21_run0_eq : (box8141_3_gram19_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_3_gram21_run0 := by decide +kernel

private theorem box8141_3_gram21_run : box8141_3_gram19_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_3_gram21_run0 :=
  box8141_3_gram21_run0_eq

def box8141_3_gram21 : Tree 12 := .close 1 0x9071
private theorem box8141_3_gram21_checked : box8141_3_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box8141_3_gram21_run (by decide +kernel)

def box8141_3_gram19 : Tree 12 := .split 0 0x0 1 7 (46588786108214) box8141_3_gram20 box8141_3_gram21
private theorem box8141_3_gram19_checked : box8141_3_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box8141_3_gram19_run box8141_3_gram19_left_eq box8141_3_gram19_right_eq box8141_3_gram20_checked box8141_3_gram21_checked

def box8141_3_gram11 : Tree 12 := .split 4 0x76b996b776b996b7 1 9 (159793803225279) box8141_3_gram12 box8141_3_gram19
private theorem box8141_3_gram11_checked : box8141_3_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box8141_3_gram11_run box8141_3_gram11_left_eq box8141_3_gram11_right_eq box8141_3_gram12_checked box8141_3_gram19_checked

private def box8141_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram10_right.bind (run row8141Orientation.signs 1 0x8174))).map Grid.toRows)
private def box8141_3_gram22_run0 : Option (Grid 12) := box8141_3_gram22_run0Rows.map Grid.ofRows
private theorem box8141_3_gram22_run0_eq : (box8141_3_gram10_right.bind (run row8141Orientation.signs 1 0x8174)) = box8141_3_gram22_run0 := by decide +kernel

private theorem box8141_3_gram22_run : box8141_3_gram10_right.bind (run row8141Orientation.signs 1 0x8174) = box8141_3_gram22_run0 :=
  box8141_3_gram22_run0_eq

private def box8141_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram22_run0 0 0 1 9 (141329335721245) false).map Grid.toRows)
private def box8141_3_gram22_left : Option (Grid 12) := box8141_3_gram22_leftRows.map Grid.ofRows
private theorem box8141_3_gram22_left_eq : splitChild? row8141Orientation.signs box8141_3_gram22_run0 0 0 1 9 (141329335721245) false = box8141_3_gram22_left := by decide +kernel

private def box8141_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram22_run0 0 0 1 9 (141329335721245) true).map Grid.toRows)
private def box8141_3_gram22_right : Option (Grid 12) := box8141_3_gram22_rightRows.map Grid.ofRows
private theorem box8141_3_gram22_right_eq : splitChild? row8141Orientation.signs box8141_3_gram22_run0 0 0 1 9 (141329335721245) true = box8141_3_gram22_right := by decide +kernel

private def box8141_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram22_left.bind (run row8141Orientation.signs 18 0x703171307031713070312140713070314031713043717031713070317130703171307031))).map Grid.toRows)
private def box8141_3_gram23_run0 : Option (Grid 12) := box8141_3_gram23_run0Rows.map Grid.ofRows
private theorem box8141_3_gram23_run0_eq : (box8141_3_gram22_left.bind (run row8141Orientation.signs 18 0x703171307031713070312140713070314031713043717031713070317130703171307031)) = box8141_3_gram23_run0 := by decide +kernel

private theorem box8141_3_gram23_run : box8141_3_gram22_left.bind (run row8141Orientation.signs 18 0x703171307031713070312140713070314031713043717031713070317130703171307031) = box8141_3_gram23_run0 :=
  box8141_3_gram23_run0_eq

private def box8141_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram23_run0 0 0 1 7 (98538798675731) false).map Grid.toRows)
private def box8141_3_gram23_left : Option (Grid 12) := box8141_3_gram23_leftRows.map Grid.ofRows
private theorem box8141_3_gram23_left_eq : splitChild? row8141Orientation.signs box8141_3_gram23_run0 0 0 1 7 (98538798675731) false = box8141_3_gram23_left := by decide +kernel

private def box8141_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_3_gram23_run0 0 0 1 7 (98538798675731) true).map Grid.toRows)
private def box8141_3_gram23_right : Option (Grid 12) := box8141_3_gram23_rightRows.map Grid.ofRows
private theorem box8141_3_gram23_right_eq : splitChild? row8141Orientation.signs box8141_3_gram23_run0 0 0 1 7 (98538798675731) true = box8141_3_gram23_right := by decide +kernel

private def box8141_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram23_left.bind (run row8141Orientation.signs 16 0x721072b621b6b2a5a285b194b173824121707240724343714071703172303210))).map Grid.toRows)
private def box8141_3_gram24_run0 : Option (Grid 12) := box8141_3_gram24_run0Rows.map Grid.ofRows
private theorem box8141_3_gram24_run0_eq : (box8141_3_gram23_left.bind (run row8141Orientation.signs 16 0x721072b621b6b2a5a285b194b173824121707240724343714071703172303210)) = box8141_3_gram24_run0 := by decide +kernel

private theorem box8141_3_gram24_run : box8141_3_gram23_left.bind (run row8141Orientation.signs 16 0x721072b621b6b2a5a285b194b173824121707240724343714071703172303210) = box8141_3_gram24_run0 :=
  box8141_3_gram24_run0_eq

def box8141_3_gram24 : Tree 12 := .close 16 0x721072b621b6b2a5a285b194b173824121707240724343714071703172303210
private theorem box8141_3_gram24_checked : box8141_3_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box8141_3_gram24_run (by decide +kernel)

private def box8141_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram23_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_3_gram25_run0 : Option (Grid 12) := box8141_3_gram25_run0Rows.map Grid.ofRows
private theorem box8141_3_gram25_run0_eq : (box8141_3_gram23_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_3_gram25_run0 := by decide +kernel

private theorem box8141_3_gram25_run : box8141_3_gram23_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_3_gram25_run0 :=
  box8141_3_gram25_run0_eq

def box8141_3_gram25 : Tree 12 := .close 1 0x9071
private theorem box8141_3_gram25_checked : box8141_3_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box8141_3_gram25_run (by decide +kernel)

def box8141_3_gram23 : Tree 12 := .split 18 0x703171307031713070312140713070314031713043717031713070317130703171307031 1 7 (98538798675731) box8141_3_gram24 box8141_3_gram25
private theorem box8141_3_gram23_checked : box8141_3_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box8141_3_gram23_run box8141_3_gram23_left_eq box8141_3_gram23_right_eq box8141_3_gram24_checked box8141_3_gram25_checked

private def box8141_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_3_gram22_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_3_gram26_run0 : Option (Grid 12) := box8141_3_gram26_run0Rows.map Grid.ofRows
private theorem box8141_3_gram26_run0_eq : (box8141_3_gram22_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_3_gram26_run0 := by decide +kernel

private theorem box8141_3_gram26_run : box8141_3_gram22_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_3_gram26_run0 :=
  box8141_3_gram26_run0_eq

def box8141_3_gram26 : Tree 12 := .close 1 0x9071
private theorem box8141_3_gram26_checked : box8141_3_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box8141_3_gram26_run (by decide +kernel)

def box8141_3_gram22 : Tree 12 := .split 1 0x8174 1 9 (141329335721245) box8141_3_gram23 box8141_3_gram26
private theorem box8141_3_gram22_checked : box8141_3_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box8141_3_gram22_run box8141_3_gram22_left_eq box8141_3_gram22_right_eq box8141_3_gram23_checked box8141_3_gram26_checked

def box8141_3_gram10 : Tree 12 := .split 3 0x76b996b776b9 1 7 (76349307059787) box8141_3_gram11 box8141_3_gram22
private theorem box8141_3_gram10_checked : box8141_3_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_3_gram10_run box8141_3_gram10_left_eq box8141_3_gram10_right_eq box8141_3_gram11_checked box8141_3_gram22_checked

def box8141_3_gram0 : Tree 12 := .split 16 0x40217598a498b398839772b6b2a592a5a28585ba87b9a9b8b498729496745142 1 9 (114321979684313) box8141_3_gram1 box8141_3_gram10
private theorem box8141_3_gram0_checked : box8141_3_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_3_start = true :=
  Tree.checkToFrom_split_eq box8141_3_gram0_run box8141_3_gram0_left_eq box8141_3_gram0_right_eq box8141_3_gram1_checked box8141_3_gram10_checked

def box8141_3 : CoherenceTree 12 := .box box8141_3_gram0

theorem box8141_3_checked : box8141_3.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box8141_3_gram0)
    box8141_3_start_eq box8141_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
