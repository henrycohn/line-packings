module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27789_12_start : Option (Grid 12) := box27789_12_startRows.map Grid.ofRows
private theorem box27789_12_start_eq : (some (angleStart row27789Pattern row27789Cuts (208221114021707, 208590549928640))) = box27789_12_start := by decide +kernel

private def box27789_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_start.bind (run row27789Orientation.signs 9 0xa395b184a95384b1b74153a961b8b184a093))).map Grid.toRows)
private def box27789_12_gram0_run0 : Option (Grid 12) := box27789_12_gram0_run0Rows.map Grid.ofRows
private theorem box27789_12_gram0_run0_eq : (box27789_12_start.bind (run row27789Orientation.signs 9 0xa395b184a95384b1b74153a961b8b184a093)) = box27789_12_gram0_run0 := by decide +kernel

private theorem box27789_12_gram0_run : box27789_12_start.bind (run row27789Orientation.signs 9 0xa395b184a95384b1b74153a961b8b184a093) = box27789_12_gram0_run0 :=
  box27789_12_gram0_run0_eq

private def box27789_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram0_run0 0 0 1 10 (127666609660591) false).map Grid.toRows)
private def box27789_12_gram0_left : Option (Grid 12) := box27789_12_gram0_leftRows.map Grid.ofRows
private theorem box27789_12_gram0_left_eq : splitChild? row27789Orientation.signs box27789_12_gram0_run0 0 0 1 10 (127666609660591) false = box27789_12_gram0_left := by decide +kernel

private def box27789_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram0_run0 0 0 1 10 (127666609660591) true).map Grid.toRows)
private def box27789_12_gram0_right : Option (Grid 12) := box27789_12_gram0_rightRows.map Grid.ofRows
private theorem box27789_12_gram0_right_eq : splitChild? row27789Orientation.signs box27789_12_gram0_run0 0 0 1 10 (127666609660591) true = box27789_12_gram0_right := by decide +kernel

private def box27789_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram0_left.bind (run row27789Orientation.signs 4 0x91a5a19591a4ba41))).map Grid.toRows)
private def box27789_12_gram1_run0 : Option (Grid 12) := box27789_12_gram1_run0Rows.map Grid.ofRows
private theorem box27789_12_gram1_run0_eq : (box27789_12_gram0_left.bind (run row27789Orientation.signs 4 0x91a5a19591a4ba41)) = box27789_12_gram1_run0 := by decide +kernel

private theorem box27789_12_gram1_run : box27789_12_gram0_left.bind (run row27789Orientation.signs 4 0x91a5a19591a4ba41) = box27789_12_gram1_run0 :=
  box27789_12_gram1_run0_eq

private def box27789_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram1_run0 0 0 1 10 (94010520027556) false).map Grid.toRows)
private def box27789_12_gram1_left : Option (Grid 12) := box27789_12_gram1_leftRows.map Grid.ofRows
private theorem box27789_12_gram1_left_eq : splitChild? row27789Orientation.signs box27789_12_gram1_run0 0 0 1 10 (94010520027556) false = box27789_12_gram1_left := by decide +kernel

private def box27789_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram1_run0 0 0 1 10 (94010520027556) true).map Grid.toRows)
private def box27789_12_gram1_right : Option (Grid 12) := box27789_12_gram1_rightRows.map Grid.ofRows
private theorem box27789_12_gram1_right_eq : splitChild? row27789Orientation.signs box27789_12_gram1_run0 0 0 1 10 (94010520027556) true = box27789_12_gram1_right := by decide +kernel

private def box27789_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram1_left.bind (run row27789Orientation.signs 2 0x905454a1))).map Grid.toRows)
private def box27789_12_gram2_run0 : Option (Grid 12) := box27789_12_gram2_run0Rows.map Grid.ofRows
private theorem box27789_12_gram2_run0_eq : (box27789_12_gram1_left.bind (run row27789Orientation.signs 2 0x905454a1)) = box27789_12_gram2_run0 := by decide +kernel

private theorem box27789_12_gram2_run : box27789_12_gram1_left.bind (run row27789Orientation.signs 2 0x905454a1) = box27789_12_gram2_run0 :=
  box27789_12_gram2_run0_eq

def box27789_12_gram2 : Tree 12 := .close 2 0x905454a1
private theorem box27789_12_gram2_checked : box27789_12_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27789_12_gram2_run (by decide +kernel)

private def box27789_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram1_right.bind (run row27789Orientation.signs 25 0x709454935341403163b943b8b3a55493a091534143b8b3a57395534143b8b3a597a4b384b7a1b751439571a497a154a1ba81))).map Grid.toRows)
private def box27789_12_gram3_run0 : Option (Grid 12) := box27789_12_gram3_run0Rows.map Grid.ofRows
private theorem box27789_12_gram3_run0_eq : (box27789_12_gram1_right.bind (run row27789Orientation.signs 25 0x709454935341403163b943b8b3a55493a091534143b8b3a57395534143b8b3a597a4b384b7a1b751439571a497a154a1ba81)) = box27789_12_gram3_run0 := by decide +kernel

private theorem box27789_12_gram3_run : box27789_12_gram1_right.bind (run row27789Orientation.signs 25 0x709454935341403163b943b8b3a55493a091534143b8b3a57395534143b8b3a597a4b384b7a1b751439571a497a154a1ba81) = box27789_12_gram3_run0 :=
  box27789_12_gram3_run0_eq

private def box27789_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram3_run0 0 0 3 10 (-48262354720156) false).map Grid.toRows)
private def box27789_12_gram3_left : Option (Grid 12) := box27789_12_gram3_leftRows.map Grid.ofRows
private theorem box27789_12_gram3_left_eq : splitChild? row27789Orientation.signs box27789_12_gram3_run0 0 0 3 10 (-48262354720156) false = box27789_12_gram3_left := by decide +kernel

private def box27789_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram3_run0 0 0 3 10 (-48262354720156) true).map Grid.toRows)
private def box27789_12_gram3_right : Option (Grid 12) := box27789_12_gram3_rightRows.map Grid.ofRows
private theorem box27789_12_gram3_right_eq : splitChild? row27789Orientation.signs box27789_12_gram3_run0 0 0 3 10 (-48262354720156) true = box27789_12_gram3_right := by decide +kernel

private def box27789_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram3_left.bind (run row27789Orientation.signs 32 0x763161807620709480a360a3a0838063a653607276b197a1a091768190317031403163b961b973a953a943a961a9b3a8a395739597a491a487a395a380a3a693ba53a953a65373a15341a031))).map Grid.toRows)
private def box27789_12_gram4_run0 : Option (Grid 12) := box27789_12_gram4_run0Rows.map Grid.ofRows
private theorem box27789_12_gram4_run0_eq : (box27789_12_gram3_left.bind (run row27789Orientation.signs 32 0x763161807620709480a360a3a0838063a653607276b197a1a091768190317031403163b961b973a953a943a961a9b3a8a395739597a491a487a395a380a3a693ba53a953a65373a15341a031)) = box27789_12_gram4_run0 := by decide +kernel

private def box27789_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram4_run0.bind (run row27789Orientation.signs 6 0x763161807620709480a360a3))).map Grid.toRows)
private def box27789_12_gram4_run32 : Option (Grid 12) := box27789_12_gram4_run32Rows.map Grid.ofRows
private theorem box27789_12_gram4_run32_eq : (box27789_12_gram4_run0.bind (run row27789Orientation.signs 6 0x763161807620709480a360a3)) = box27789_12_gram4_run32 := by decide +kernel

private theorem box27789_12_gram4_run : box27789_12_gram3_left.bind (run row27789Orientation.signs 38 0x763161807620709480a360a3a0838063a653607276b197a1a091768190317031403163b961b973a953a943a961a9b3a8a395739597a491a487a395a380a3a693ba53a953a65373a15341a031) = box27789_12_gram4_run32 :=
  run_from_eq row27789Orientation.signs 32 6 0x763161807620709480a360a3a0838063a653607276b197a1a091768190317031403163b961b973a953a943a961a9b3a8a395739597a491a487a395a380a3a693ba53a953a65373a15341a031 box27789_12_gram4_run0_eq (box27789_12_gram4_run32_eq)

def box27789_12_gram4 : Tree 12 := .close 38 0x763161807620709480a360a3a0838063a653607276b197a1a091768190317031403163b961b973a953a943a961a9b3a8a395739597a491a487a395a380a3a693ba53a953a65373a15341a031
private theorem box27789_12_gram4_checked : box27789_12_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27789_12_gram4_run (by decide +kernel)

private def box27789_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram3_right.bind (run row27789Orientation.signs 32 0xb09690a3a063a953607276b1b76170316130762073207310b79661a4a693a6736173a6537653607270625371b04170317620732063b9b3a560836573765360727032537170314031327063b943b8b3a5b384b08480a3765373a143a15341a031))).map Grid.toRows)
private def box27789_12_gram5_run0 : Option (Grid 12) := box27789_12_gram5_run0Rows.map Grid.ofRows
private theorem box27789_12_gram5_run0_eq : (box27789_12_gram3_right.bind (run row27789Orientation.signs 32 0xb09690a3a063a953607276b1b76170316130762073207310b79661a4a693a6736173a6537653607270625371b04170317620732063b9b3a560836573765360727032537170314031327063b943b8b3a5b384b08480a3765373a143a15341a031)) = box27789_12_gram5_run0 := by decide +kernel

private def box27789_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram5_run0.bind (run row27789Orientation.signs 16 0xb09690a3a063a953607276b1b76170316130762073207310b79661a4a693a673))).map Grid.toRows)
private def box27789_12_gram5_run32 : Option (Grid 12) := box27789_12_gram5_run32Rows.map Grid.ofRows
private theorem box27789_12_gram5_run32_eq : (box27789_12_gram5_run0.bind (run row27789Orientation.signs 16 0xb09690a3a063a953607276b1b76170316130762073207310b79661a4a693a673)) = box27789_12_gram5_run32 := by decide +kernel

private theorem box27789_12_gram5_run : box27789_12_gram3_right.bind (run row27789Orientation.signs 48 0xb09690a3a063a953607276b1b76170316130762073207310b79661a4a693a6736173a6537653607270625371b04170317620732063b9b3a560836573765360727032537170314031327063b943b8b3a5b384b08480a3765373a143a15341a031) = box27789_12_gram5_run32 :=
  run_from_eq row27789Orientation.signs 32 16 0xb09690a3a063a953607276b1b76170316130762073207310b79661a4a693a6736173a6537653607270625371b04170317620732063b9b3a560836573765360727032537170314031327063b943b8b3a5b384b08480a3765373a143a15341a031 box27789_12_gram5_run0_eq (box27789_12_gram5_run32_eq)

def box27789_12_gram5 : Tree 12 := .close 48 0xb09690a3a063a953607276b1b76170316130762073207310b79661a4a693a6736173a6537653607270625371b04170317620732063b9b3a560836573765360727032537170314031327063b943b8b3a5b384b08480a3765373a143a15341a031
private theorem box27789_12_gram5_checked : box27789_12_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box27789_12_gram5_run (by decide +kernel)

def box27789_12_gram3 : Tree 12 := .split 25 0x709454935341403163b943b8b3a55493a091534143b8b3a57395534143b8b3a597a4b384b7a1b751439571a497a154a1ba81 3 10 (-48262354720156) box27789_12_gram4 box27789_12_gram5
private theorem box27789_12_gram3_checked : box27789_12_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_12_gram3_run box27789_12_gram3_left_eq box27789_12_gram3_right_eq box27789_12_gram4_checked box27789_12_gram5_checked

def box27789_12_gram1 : Tree 12 := .split 4 0x91a5a19591a4ba41 1 10 (94010520027556) box27789_12_gram2 box27789_12_gram3
private theorem box27789_12_gram1_checked : box27789_12_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_12_gram1_run box27789_12_gram1_left_eq box27789_12_gram1_right_eq box27789_12_gram2_checked box27789_12_gram3_checked

private def box27789_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram0_right.bind (run row27789Orientation.signs 2 0xa6b9ba81))).map Grid.toRows)
private def box27789_12_gram6_run0 : Option (Grid 12) := box27789_12_gram6_run0Rows.map Grid.ofRows
private theorem box27789_12_gram6_run0_eq : (box27789_12_gram0_right.bind (run row27789Orientation.signs 2 0xa6b9ba81)) = box27789_12_gram6_run0 := by decide +kernel

private theorem box27789_12_gram6_run : box27789_12_gram0_right.bind (run row27789Orientation.signs 2 0xa6b9ba81) = box27789_12_gram6_run0 :=
  box27789_12_gram6_run0_eq

private def box27789_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram6_run0 0 0 1 10 (163383702188307) false).map Grid.toRows)
private def box27789_12_gram6_left : Option (Grid 12) := box27789_12_gram6_leftRows.map Grid.ofRows
private theorem box27789_12_gram6_left_eq : splitChild? row27789Orientation.signs box27789_12_gram6_run0 0 0 1 10 (163383702188307) false = box27789_12_gram6_left := by decide +kernel

private def box27789_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram6_run0 0 0 1 10 (163383702188307) true).map Grid.toRows)
private def box27789_12_gram6_right : Option (Grid 12) := box27789_12_gram6_rightRows.map Grid.ofRows
private theorem box27789_12_gram6_right_eq : splitChild? row27789Orientation.signs box27789_12_gram6_run0 0 0 1 10 (163383702188307) true = box27789_12_gram6_right := by decide +kernel

private def box27789_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram6_left.bind (run row27789Orientation.signs 8 0xb781439587a15471b1a591a571a4ba41))).map Grid.toRows)
private def box27789_12_gram7_run0 : Option (Grid 12) := box27789_12_gram7_run0Rows.map Grid.ofRows
private theorem box27789_12_gram7_run0_eq : (box27789_12_gram6_left.bind (run row27789Orientation.signs 8 0xb781439587a15471b1a591a571a4ba41)) = box27789_12_gram7_run0 := by decide +kernel

private theorem box27789_12_gram7_run : box27789_12_gram6_left.bind (run row27789Orientation.signs 8 0xb781439587a15471b1a591a571a4ba41) = box27789_12_gram7_run0 :=
  box27789_12_gram7_run0_eq

private def box27789_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram7_run0 0 0 3 10 (-48262354720156) false).map Grid.toRows)
private def box27789_12_gram7_left : Option (Grid 12) := box27789_12_gram7_leftRows.map Grid.ofRows
private theorem box27789_12_gram7_left_eq : splitChild? row27789Orientation.signs box27789_12_gram7_run0 0 0 3 10 (-48262354720156) false = box27789_12_gram7_left := by decide +kernel

private def box27789_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram7_run0 0 0 3 10 (-48262354720156) true).map Grid.toRows)
private def box27789_12_gram7_right : Option (Grid 12) := box27789_12_gram7_rightRows.map Grid.ofRows
private theorem box27789_12_gram7_right_eq : splitChild? row27789Orientation.signs box27789_12_gram7_run0 0 0 3 10 (-48262354720156) true = box27789_12_gram7_right := by decide +kernel

private def box27789_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram7_left.bind (run row27789Orientation.signs 32 0x409664b390a360a3a063a053607276b143a1a0517051b741903150314031a6b963b961b9b3a953a961a950a943b8b3a891a5a39571a495a391a3a693a193a093a953a031))).map Grid.toRows)
private def box27789_12_gram8_run0 : Option (Grid 12) := box27789_12_gram8_run0Rows.map Grid.ofRows
private theorem box27789_12_gram8_run0_eq : (box27789_12_gram7_left.bind (run row27789Orientation.signs 32 0x409664b390a360a3a063a053607276b143a1a0517051b741903150314031a6b963b961b9b3a953a961a950a943b8b3a891a5a39571a495a391a3a693a193a093a953a031)) = box27789_12_gram8_run0 := by decide +kernel

private def box27789_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram8_run0.bind (run row27789Orientation.signs 2 0x409664b3))).map Grid.toRows)
private def box27789_12_gram8_run32 : Option (Grid 12) := box27789_12_gram8_run32Rows.map Grid.ofRows
private theorem box27789_12_gram8_run32_eq : (box27789_12_gram8_run0.bind (run row27789Orientation.signs 2 0x409664b3)) = box27789_12_gram8_run32 := by decide +kernel

private theorem box27789_12_gram8_run : box27789_12_gram7_left.bind (run row27789Orientation.signs 34 0x409664b390a360a3a063a053607276b143a1a0517051b741903150314031a6b963b961b9b3a953a961a950a943b8b3a891a5a39571a495a391a3a693a193a093a953a031) = box27789_12_gram8_run32 :=
  run_from_eq row27789Orientation.signs 32 2 0x409664b390a360a3a063a053607276b143a1a0517051b741903150314031a6b963b961b9b3a953a961a950a943b8b3a891a5a39571a495a391a3a693a193a093a953a031 box27789_12_gram8_run0_eq (box27789_12_gram8_run32_eq)

def box27789_12_gram8 : Tree 12 := .close 34 0x409664b390a360a3a063a053607276b143a1a0517051b741903150314031a6b963b961b9b3a953a961a950a943b8b3a891a5a39571a495a391a3a693a193a093a953a031
private theorem box27789_12_gram8_checked : box27789_12_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27789_12_gram8_run (by decide +kernel)

private def box27789_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram7_right.bind (run row27789Orientation.signs 4 0xa09195a391a3a693))).map Grid.toRows)
private def box27789_12_gram9_run0 : Option (Grid 12) := box27789_12_gram9_run0Rows.map Grid.ofRows
private theorem box27789_12_gram9_run0_eq : (box27789_12_gram7_right.bind (run row27789Orientation.signs 4 0xa09195a391a3a693)) = box27789_12_gram9_run0 := by decide +kernel

private theorem box27789_12_gram9_run : box27789_12_gram7_right.bind (run row27789Orientation.signs 4 0xa09195a391a3a693) = box27789_12_gram9_run0 :=
  box27789_12_gram9_run0_eq

private def box27789_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram9_run0 0 0 1 10 (145525155924449) false).map Grid.toRows)
private def box27789_12_gram9_left : Option (Grid 12) := box27789_12_gram9_leftRows.map Grid.ofRows
private theorem box27789_12_gram9_left_eq : splitChild? row27789Orientation.signs box27789_12_gram9_run0 0 0 1 10 (145525155924449) false = box27789_12_gram9_left := by decide +kernel

private def box27789_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram9_run0 0 0 1 10 (145525155924449) true).map Grid.toRows)
private def box27789_12_gram9_right : Option (Grid 12) := box27789_12_gram9_rightRows.map Grid.ofRows
private theorem box27789_12_gram9_right_eq : splitChild? row27789Orientation.signs box27789_12_gram9_run0 0 0 1 10 (145525155924449) true = box27789_12_gram9_right := by decide +kernel

private def box27789_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram9_left.bind (run row27789Orientation.signs 17 0x76206072706276b17051739560a350a3b7419741a03161b991a575a471a454a1a091))).map Grid.toRows)
private def box27789_12_gram10_run0 : Option (Grid 12) := box27789_12_gram10_run0Rows.map Grid.ofRows
private theorem box27789_12_gram10_run0_eq : (box27789_12_gram9_left.bind (run row27789Orientation.signs 17 0x76206072706276b17051739560a350a3b7419741a03161b991a575a471a454a1a091)) = box27789_12_gram10_run0 := by decide +kernel

private theorem box27789_12_gram10_run : box27789_12_gram9_left.bind (run row27789Orientation.signs 17 0x76206072706276b17051739560a350a3b7419741a03161b991a575a471a454a1a091) = box27789_12_gram10_run0 :=
  box27789_12_gram10_run0_eq

private def box27789_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram10_run0 0 0 3 10 (-37425258102307) false).map Grid.toRows)
private def box27789_12_gram10_left : Option (Grid 12) := box27789_12_gram10_leftRows.map Grid.ofRows
private theorem box27789_12_gram10_left_eq : splitChild? row27789Orientation.signs box27789_12_gram10_run0 0 0 3 10 (-37425258102307) false = box27789_12_gram10_left := by decide +kernel

private def box27789_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_12_gram10_run0 0 0 3 10 (-37425258102307) true).map Grid.toRows)
private def box27789_12_gram10_right : Option (Grid 12) := box27789_12_gram10_rightRows.map Grid.ofRows
private theorem box27789_12_gram10_right_eq : splitChild? row27789Orientation.signs box27789_12_gram10_run0 0 0 3 10 (-37425258102307) true = box27789_12_gram10_right := by decide +kernel

private def box27789_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram10_left.bind (run row27789Orientation.signs 16 0x706276b1b761705150316180762061b953a9619898a391a380a360a350a3a031))).map Grid.toRows)
private def box27789_12_gram11_run0 : Option (Grid 12) := box27789_12_gram11_run0Rows.map Grid.ofRows
private theorem box27789_12_gram11_run0_eq : (box27789_12_gram10_left.bind (run row27789Orientation.signs 16 0x706276b1b761705150316180762061b953a9619898a391a380a360a350a3a031)) = box27789_12_gram11_run0 := by decide +kernel

private theorem box27789_12_gram11_run : box27789_12_gram10_left.bind (run row27789Orientation.signs 16 0x706276b1b761705150316180762061b953a9619898a391a380a360a350a3a031) = box27789_12_gram11_run0 :=
  box27789_12_gram11_run0_eq

def box27789_12_gram11 : Tree 12 := .close 16 0x706276b1b761705150316180762061b953a9619898a391a380a360a350a3a031
private theorem box27789_12_gram11_checked : box27789_12_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27789_12_gram11_run (by decide +kernel)

private def box27789_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram10_right.bind (run row27789Orientation.signs 7 0x7062703176a360a3a693a67373a1))).map Grid.toRows)
private def box27789_12_gram12_run0 : Option (Grid 12) := box27789_12_gram12_run0Rows.map Grid.ofRows
private theorem box27789_12_gram12_run0_eq : (box27789_12_gram10_right.bind (run row27789Orientation.signs 7 0x7062703176a360a3a693a67373a1)) = box27789_12_gram12_run0 := by decide +kernel

private theorem box27789_12_gram12_run : box27789_12_gram10_right.bind (run row27789Orientation.signs 7 0x7062703176a360a3a693a67373a1) = box27789_12_gram12_run0 :=
  box27789_12_gram12_run0_eq

def box27789_12_gram12 : Tree 12 := .close 7 0x7062703176a360a3a693a67373a1
private theorem box27789_12_gram12_checked : box27789_12_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27789_12_gram12_run (by decide +kernel)

def box27789_12_gram10 : Tree 12 := .split 17 0x76206072706276b17051739560a350a3b7419741a03161b991a575a471a454a1a091 3 10 (-37425258102307) box27789_12_gram11 box27789_12_gram12
private theorem box27789_12_gram10_checked : box27789_12_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27789_12_gram10_run box27789_12_gram10_left_eq box27789_12_gram10_right_eq box27789_12_gram11_checked box27789_12_gram12_checked

private def box27789_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram9_right.bind (run row27789Orientation.signs 29 0xa960a640a6306430a063607276b1b7a1a0517051b74190314031a6b963b961b9b3a9b3a5b1a575a471a491a350a3504354a143a1ba81ba51a031))).map Grid.toRows)
private def box27789_12_gram13_run0 : Option (Grid 12) := box27789_12_gram13_run0Rows.map Grid.ofRows
private theorem box27789_12_gram13_run0_eq : (box27789_12_gram9_right.bind (run row27789Orientation.signs 29 0xa960a640a6306430a063607276b1b7a1a0517051b74190314031a6b963b961b9b3a9b3a5b1a575a471a491a350a3504354a143a1ba81ba51a031)) = box27789_12_gram13_run0 := by decide +kernel

private theorem box27789_12_gram13_run : box27789_12_gram9_right.bind (run row27789Orientation.signs 29 0xa960a640a6306430a063607276b1b7a1a0517051b74190314031a6b963b961b9b3a9b3a5b1a575a471a491a350a3504354a143a1ba81ba51a031) = box27789_12_gram13_run0 :=
  box27789_12_gram13_run0_eq

def box27789_12_gram13 : Tree 12 := .close 29 0xa960a640a6306430a063607276b1b7a1a0517051b74190314031a6b963b961b9b3a9b3a5b1a575a471a491a350a3504354a143a1ba81ba51a031
private theorem box27789_12_gram13_checked : box27789_12_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box27789_12_gram13_run (by decide +kernel)

def box27789_12_gram9 : Tree 12 := .split 4 0xa09195a391a3a693 1 10 (145525155924449) box27789_12_gram10 box27789_12_gram13
private theorem box27789_12_gram9_checked : box27789_12_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27789_12_gram9_run box27789_12_gram9_left_eq box27789_12_gram9_right_eq box27789_12_gram10_checked box27789_12_gram13_checked

def box27789_12_gram7 : Tree 12 := .split 8 0xb781439587a15471b1a591a571a4ba41 3 10 (-48262354720156) box27789_12_gram8 box27789_12_gram9
private theorem box27789_12_gram7_checked : box27789_12_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27789_12_gram7_run box27789_12_gram7_left_eq box27789_12_gram7_right_eq box27789_12_gram8_checked box27789_12_gram9_checked

private def box27789_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_12_gram6_right.bind (run row27789Orientation.signs 2 0xa1b5ba81))).map Grid.toRows)
private def box27789_12_gram14_run0 : Option (Grid 12) := box27789_12_gram14_run0Rows.map Grid.ofRows
private theorem box27789_12_gram14_run0_eq : (box27789_12_gram6_right.bind (run row27789Orientation.signs 2 0xa1b5ba81)) = box27789_12_gram14_run0 := by decide +kernel

private theorem box27789_12_gram14_run : box27789_12_gram6_right.bind (run row27789Orientation.signs 2 0xa1b5ba81) = box27789_12_gram14_run0 :=
  box27789_12_gram14_run0_eq

def box27789_12_gram14 : Tree 12 := .close 2 0xa1b5ba81
private theorem box27789_12_gram14_checked : box27789_12_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27789_12_gram14_run (by decide +kernel)

def box27789_12_gram6 : Tree 12 := .split 2 0xa6b9ba81 1 10 (163383702188307) box27789_12_gram7 box27789_12_gram14
private theorem box27789_12_gram6_checked : box27789_12_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_12_gram6_run box27789_12_gram6_left_eq box27789_12_gram6_right_eq box27789_12_gram7_checked box27789_12_gram14_checked

def box27789_12_gram0 : Tree 12 := .split 9 0xa395b184a95384b1b74153a961b8b184a093 1 10 (127666609660591) box27789_12_gram1 box27789_12_gram6
private theorem box27789_12_gram0_checked : box27789_12_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_12_start = true :=
  Tree.checkToFrom_split_eq box27789_12_gram0_run box27789_12_gram0_left_eq box27789_12_gram0_right_eq box27789_12_gram1_checked box27789_12_gram6_checked

def box27789_12 : CoherenceTree 12 := .box box27789_12_gram0

theorem box27789_12_checked : box27789_12.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27789_12_gram0)
    box27789_12_start_eq box27789_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
