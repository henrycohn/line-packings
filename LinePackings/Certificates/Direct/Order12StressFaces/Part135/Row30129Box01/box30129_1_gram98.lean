module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box01.Bounds

/-! # Gram checks for row 30129 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_1_gram98_run : box30129_1_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_1_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_1_gram0_right

private def box30129_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram0_right 0 0 4 5 (112005162850217) false).map Grid.toRows)
private def box30129_1_gram98_left : Option (Grid 12) := box30129_1_gram98_leftRows.map Grid.ofRows
private theorem box30129_1_gram98_left_eq : splitChild? row30129Orientation.signs box30129_1_gram0_right 0 0 4 5 (112005162850217) false = box30129_1_gram98_left := by decide +kernel

private def box30129_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram0_right 0 0 4 5 (112005162850217) true).map Grid.toRows)
private def box30129_1_gram98_right : Option (Grid 12) := box30129_1_gram98_rightRows.map Grid.ofRows
private theorem box30129_1_gram98_right_eq : splitChild? row30129Orientation.signs box30129_1_gram0_right 0 0 4 5 (112005162850217) true = box30129_1_gram98_right := by decide +kernel

private def box30129_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram98_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_1_gram99_run0 : Option (Grid 12) := box30129_1_gram99_run0Rows.map Grid.ofRows
private theorem box30129_1_gram99_run0_eq : (box30129_1_gram98_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_1_gram99_run0 := by decide +kernel

private theorem box30129_1_gram99_run : box30129_1_gram98_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_1_gram99_run0 :=
  box30129_1_gram99_run0_eq

private def box30129_1_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram99_run0 0 0 2 8 (29533066077712) false).map Grid.toRows)
private def box30129_1_gram99_left : Option (Grid 12) := box30129_1_gram99_leftRows.map Grid.ofRows
private theorem box30129_1_gram99_left_eq : splitChild? row30129Orientation.signs box30129_1_gram99_run0 0 0 2 8 (29533066077712) false = box30129_1_gram99_left := by decide +kernel

private def box30129_1_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram99_run0 0 0 2 8 (29533066077712) true).map Grid.toRows)
private def box30129_1_gram99_right : Option (Grid 12) := box30129_1_gram99_rightRows.map Grid.ofRows
private theorem box30129_1_gram99_right_eq : splitChild? row30129Orientation.signs box30129_1_gram99_run0 0 0 2 8 (29533066077712) true = box30129_1_gram99_right := by decide +kernel

private def box30129_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram99_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_1_gram100_run0 : Option (Grid 12) := box30129_1_gram100_run0Rows.map Grid.ofRows
private theorem box30129_1_gram100_run0_eq : (box30129_1_gram99_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_1_gram100_run0 := by decide +kernel

private theorem box30129_1_gram100_run : box30129_1_gram99_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_1_gram100_run0 :=
  box30129_1_gram100_run0_eq

private def box30129_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram100_run0 0 0 5 8 (-79141623271361) false).map Grid.toRows)
private def box30129_1_gram100_left : Option (Grid 12) := box30129_1_gram100_leftRows.map Grid.ofRows
private theorem box30129_1_gram100_left_eq : splitChild? row30129Orientation.signs box30129_1_gram100_run0 0 0 5 8 (-79141623271361) false = box30129_1_gram100_left := by decide +kernel

private def box30129_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram100_run0 0 0 5 8 (-79141623271361) true).map Grid.toRows)
private def box30129_1_gram100_right : Option (Grid 12) := box30129_1_gram100_rightRows.map Grid.ofRows
private theorem box30129_1_gram100_right_eq : splitChild? row30129Orientation.signs box30129_1_gram100_run0 0 0 5 8 (-79141623271361) true = box30129_1_gram100_right := by decide +kernel

private def box30129_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram100_left.bind (run row30129Orientation.signs 23 0x5241542142b882b52194b2845492425142b882b5b285b284549242512194549285ba42b8b4988295ba85b2859852))).map Grid.toRows)
private def box30129_1_gram101_run0 : Option (Grid 12) := box30129_1_gram101_run0Rows.map Grid.ofRows
private theorem box30129_1_gram101_run0_eq : (box30129_1_gram100_left.bind (run row30129Orientation.signs 23 0x5241542142b882b52194b2845492425142b882b5b285b284549242512194549285ba42b8b4988295ba85b2859852)) = box30129_1_gram101_run0 := by decide +kernel

private theorem box30129_1_gram101_run : box30129_1_gram100_left.bind (run row30129Orientation.signs 23 0x5241542142b882b52194b2845492425142b882b5b285b284549242512194549285ba42b8b4988295ba85b2859852) = box30129_1_gram101_run0 :=
  box30129_1_gram101_run0_eq

def box30129_1_gram101 : Tree 12 := .close 23 0x5241542142b882b52194b2845492425142b882b5b285b284549242512194549285ba42b8b4988295ba85b2859852
private theorem box30129_1_gram101_checked : box30129_1_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram100_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram101_run (by decide +kernel)

private def box30129_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram100_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285))).map Grid.toRows)
private def box30129_1_gram102_run0 : Option (Grid 12) := box30129_1_gram102_run0Rows.map Grid.ofRows
private theorem box30129_1_gram102_run0_eq : (box30129_1_gram100_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285)) = box30129_1_gram102_run0 := by decide +kernel

private theorem box30129_1_gram102_run : box30129_1_gram100_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285) = box30129_1_gram102_run0 :=
  box30129_1_gram102_run0_eq

private def box30129_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram102_run0 0 0 4 5 (65744366799136) false).map Grid.toRows)
private def box30129_1_gram102_left : Option (Grid 12) := box30129_1_gram102_leftRows.map Grid.ofRows
private theorem box30129_1_gram102_left_eq : splitChild? row30129Orientation.signs box30129_1_gram102_run0 0 0 4 5 (65744366799136) false = box30129_1_gram102_left := by decide +kernel

private def box30129_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram102_run0 0 0 4 5 (65744366799136) true).map Grid.toRows)
private def box30129_1_gram102_right : Option (Grid 12) := box30129_1_gram102_rightRows.map Grid.ofRows
private theorem box30129_1_gram102_right_eq : splitChild? row30129Orientation.signs box30129_1_gram102_run0 0 0 4 5 (65744366799136) true = box30129_1_gram102_right := by decide +kernel

private def box30129_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram102_left.bind (run row30129Orientation.signs 10 0xb874b7548754854254b942b8b4954295b4857594))).map Grid.toRows)
private def box30129_1_gram103_run0 : Option (Grid 12) := box30129_1_gram103_run0Rows.map Grid.ofRows
private theorem box30129_1_gram103_run0_eq : (box30129_1_gram102_left.bind (run row30129Orientation.signs 10 0xb874b7548754854254b942b8b4954295b4857594)) = box30129_1_gram103_run0 := by decide +kernel

private theorem box30129_1_gram103_run : box30129_1_gram102_left.bind (run row30129Orientation.signs 10 0xb874b7548754854254b942b8b4954295b4857594) = box30129_1_gram103_run0 :=
  box30129_1_gram103_run0_eq

def box30129_1_gram103 : Tree 12 := .close 10 0xb874b7548754854254b942b8b4954295b4857594
private theorem box30129_1_gram103_checked : box30129_1_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram102_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram103_run (by decide +kernel)

private def box30129_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram102_right.bind (run row30129Orientation.signs 24 0xb9849842425154b842b8b498b2982194984242a8a2b5b2844251a4b854b8b49821989842425142b8b498219898424251))).map Grid.toRows)
private def box30129_1_gram104_run0 : Option (Grid 12) := box30129_1_gram104_run0Rows.map Grid.ofRows
private theorem box30129_1_gram104_run0_eq : (box30129_1_gram102_right.bind (run row30129Orientation.signs 24 0xb9849842425154b842b8b498b2982194984242a8a2b5b2844251a4b854b8b49821989842425142b8b498219898424251)) = box30129_1_gram104_run0 := by decide +kernel

private theorem box30129_1_gram104_run : box30129_1_gram102_right.bind (run row30129Orientation.signs 24 0xb9849842425154b842b8b498b2982194984242a8a2b5b2844251a4b854b8b49821989842425142b8b498219898424251) = box30129_1_gram104_run0 :=
  box30129_1_gram104_run0_eq

def box30129_1_gram104 : Tree 12 := .close 24 0xb9849842425154b842b8b498b2982194984242a8a2b5b2844251a4b854b8b49821989842425142b8b498219898424251
private theorem box30129_1_gram104_checked : box30129_1_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram102_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram104_run (by decide +kernel)

def box30129_1_gram102 : Tree 12 := .split 4 0x219442b8ba85b285 4 5 (65744366799136) box30129_1_gram103 box30129_1_gram104
private theorem box30129_1_gram102_checked : box30129_1_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram100_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram102_run box30129_1_gram102_left_eq box30129_1_gram102_right_eq box30129_1_gram103_checked box30129_1_gram104_checked

def box30129_1_gram100 : Tree 12 := .split 1 0x9852 5 8 (-79141623271361) box30129_1_gram101 box30129_1_gram102
private theorem box30129_1_gram100_checked : box30129_1_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram99_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram100_run box30129_1_gram100_left_eq box30129_1_gram100_right_eq box30129_1_gram101_checked box30129_1_gram102_checked

private def box30129_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram99_right.bind (run row30129Orientation.signs 28 0x542142b882b521b5b2858594b29498b25492b1529842b25142b942a8b285b19421948592b152a4b842b8b4982198b28598b28592ba829852))).map Grid.toRows)
private def box30129_1_gram105_run0 : Option (Grid 12) := box30129_1_gram105_run0Rows.map Grid.ofRows
private theorem box30129_1_gram105_run0_eq : (box30129_1_gram99_right.bind (run row30129Orientation.signs 28 0x542142b882b521b5b2858594b29498b25492b1529842b25142b942a8b285b19421948592b152a4b842b8b4982198b28598b28592ba829852)) = box30129_1_gram105_run0 := by decide +kernel

private theorem box30129_1_gram105_run : box30129_1_gram99_right.bind (run row30129Orientation.signs 28 0x542142b882b521b5b2858594b29498b25492b1529842b25142b942a8b285b19421948592b152a4b842b8b4982198b28598b28592ba829852) = box30129_1_gram105_run0 :=
  box30129_1_gram105_run0_eq

def box30129_1_gram105 : Tree 12 := .close 28 0x542142b882b521b5b2858594b29498b25492b1529842b25142b942a8b285b19421948592b152a4b842b8b4982198b28598b28592ba829852
private theorem box30129_1_gram105_checked : box30129_1_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram99_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram105_run (by decide +kernel)

def box30129_1_gram99 : Tree 12 := .split 3 0xb49542959154 2 8 (29533066077712) box30129_1_gram100 box30129_1_gram105
private theorem box30129_1_gram99_checked : box30129_1_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram98_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram99_run box30129_1_gram99_left_eq box30129_1_gram99_right_eq box30129_1_gram100_checked box30129_1_gram105_checked

private def box30129_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram98_right.bind (run row30129Orientation.signs 3 0x42a881a4a451))).map Grid.toRows)
private def box30129_1_gram106_run0 : Option (Grid 12) := box30129_1_gram106_run0Rows.map Grid.ofRows
private theorem box30129_1_gram106_run0_eq : (box30129_1_gram98_right.bind (run row30129Orientation.signs 3 0x42a881a4a451)) = box30129_1_gram106_run0 := by decide +kernel

private theorem box30129_1_gram106_run : box30129_1_gram98_right.bind (run row30129Orientation.signs 3 0x42a881a4a451) = box30129_1_gram106_run0 :=
  box30129_1_gram106_run0_eq

private def box30129_1_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram106_run0 0 0 2 8 (29533066077712) false).map Grid.toRows)
private def box30129_1_gram106_left : Option (Grid 12) := box30129_1_gram106_leftRows.map Grid.ofRows
private theorem box30129_1_gram106_left_eq : splitChild? row30129Orientation.signs box30129_1_gram106_run0 0 0 2 8 (29533066077712) false = box30129_1_gram106_left := by decide +kernel

private def box30129_1_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram106_run0 0 0 2 8 (29533066077712) true).map Grid.toRows)
private def box30129_1_gram106_right : Option (Grid 12) := box30129_1_gram106_rightRows.map Grid.ofRows
private theorem box30129_1_gram106_right_eq : splitChild? row30129Orientation.signs box30129_1_gram106_run0 0 0 2 8 (29533066077712) true = box30129_1_gram106_right := by decide +kernel

private def box30129_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram106_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_1_gram107_run0 : Option (Grid 12) := box30129_1_gram107_run0Rows.map Grid.ofRows
private theorem box30129_1_gram107_run0_eq : (box30129_1_gram106_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_1_gram107_run0 := by decide +kernel

private theorem box30129_1_gram107_run : box30129_1_gram106_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_1_gram107_run0 :=
  box30129_1_gram107_run0_eq

private def box30129_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram107_run0 0 0 5 8 (-79141623271361) false).map Grid.toRows)
private def box30129_1_gram107_left : Option (Grid 12) := box30129_1_gram107_leftRows.map Grid.ofRows
private theorem box30129_1_gram107_left_eq : splitChild? row30129Orientation.signs box30129_1_gram107_run0 0 0 5 8 (-79141623271361) false = box30129_1_gram107_left := by decide +kernel

private def box30129_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram107_run0 0 0 5 8 (-79141623271361) true).map Grid.toRows)
private def box30129_1_gram107_right : Option (Grid 12) := box30129_1_gram107_rightRows.map Grid.ofRows
private theorem box30129_1_gram107_right_eq : splitChild? row30129Orientation.signs box30129_1_gram107_run0 0 0 5 8 (-79141623271361) true = box30129_1_gram107_right := by decide +kernel

private def box30129_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram107_left.bind (run row30129Orientation.signs 21 0x918291428142425142b882b5b2852194b284825491545482425185ba54b82198ba85b485428591859852))).map Grid.toRows)
private def box30129_1_gram108_run0 : Option (Grid 12) := box30129_1_gram108_run0Rows.map Grid.ofRows
private theorem box30129_1_gram108_run0_eq : (box30129_1_gram107_left.bind (run row30129Orientation.signs 21 0x918291428142425142b882b5b2852194b284825491545482425185ba54b82198ba85b485428591859852)) = box30129_1_gram108_run0 := by decide +kernel

private theorem box30129_1_gram108_run : box30129_1_gram107_left.bind (run row30129Orientation.signs 21 0x918291428142425142b882b5b2852194b284825491545482425185ba54b82198ba85b485428591859852) = box30129_1_gram108_run0 :=
  box30129_1_gram108_run0_eq

def box30129_1_gram108 : Tree 12 := .close 21 0x918291428142425142b882b5b2852194b284825491545482425185ba54b82198ba85b485428591859852
private theorem box30129_1_gram108_checked : box30129_1_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram107_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram108_run (by decide +kernel)

private def box30129_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram107_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_1_gram109_run0 : Option (Grid 12) := box30129_1_gram109_run0Rows.map Grid.ofRows
private theorem box30129_1_gram109_run0_eq : (box30129_1_gram107_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_1_gram109_run0 := by decide +kernel

private theorem box30129_1_gram109_run : box30129_1_gram107_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_1_gram109_run0 :=
  box30129_1_gram109_run0_eq

private def box30129_1_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram109_run0 0 0 4 5 (158265958901298) false).map Grid.toRows)
private def box30129_1_gram109_left : Option (Grid 12) := box30129_1_gram109_leftRows.map Grid.ofRows
private theorem box30129_1_gram109_left_eq : splitChild? row30129Orientation.signs box30129_1_gram109_run0 0 0 4 5 (158265958901298) false = box30129_1_gram109_left := by decide +kernel

private def box30129_1_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram109_run0 0 0 4 5 (158265958901298) true).map Grid.toRows)
private def box30129_1_gram109_right : Option (Grid 12) := box30129_1_gram109_rightRows.map Grid.ofRows
private theorem box30129_1_gram109_right_eq : splitChild? row30129Orientation.signs box30129_1_gram109_run0 0 0 4 5 (158265958901298) true = box30129_1_gram109_right := by decide +kernel

private def box30129_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram109_left.bind (run row30129Orientation.signs 3 0x425121989154))).map Grid.toRows)
private def box30129_1_gram110_run0 : Option (Grid 12) := box30129_1_gram110_run0Rows.map Grid.ofRows
private theorem box30129_1_gram110_run0_eq : (box30129_1_gram109_left.bind (run row30129Orientation.signs 3 0x425121989154)) = box30129_1_gram110_run0 := by decide +kernel

private theorem box30129_1_gram110_run : box30129_1_gram109_left.bind (run row30129Orientation.signs 3 0x425121989154) = box30129_1_gram110_run0 :=
  box30129_1_gram110_run0_eq

private def box30129_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram110_run0 0 0 2 8 (-9476904093970) false).map Grid.toRows)
private def box30129_1_gram110_left : Option (Grid 12) := box30129_1_gram110_leftRows.map Grid.ofRows
private theorem box30129_1_gram110_left_eq : splitChild? row30129Orientation.signs box30129_1_gram110_run0 0 0 2 8 (-9476904093970) false = box30129_1_gram110_left := by decide +kernel

private def box30129_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram110_run0 0 0 2 8 (-9476904093970) true).map Grid.toRows)
private def box30129_1_gram110_right : Option (Grid 12) := box30129_1_gram110_rightRows.map Grid.ofRows
private theorem box30129_1_gram110_right_eq : splitChild? row30129Orientation.signs box30129_1_gram110_run0 0 0 2 8 (-9476904093970) true = box30129_1_gram110_right := by decide +kernel

private def box30129_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram110_left.bind (run row30129Orientation.signs 8 0xb9849842425142b8b498219898429852))).map Grid.toRows)
private def box30129_1_gram111_run0 : Option (Grid 12) := box30129_1_gram111_run0Rows.map Grid.ofRows
private theorem box30129_1_gram111_run0_eq : (box30129_1_gram110_left.bind (run row30129Orientation.signs 8 0xb9849842425142b8b498219898429852)) = box30129_1_gram111_run0 := by decide +kernel

private theorem box30129_1_gram111_run : box30129_1_gram110_left.bind (run row30129Orientation.signs 8 0xb9849842425142b8b498219898429852) = box30129_1_gram111_run0 :=
  box30129_1_gram111_run0_eq

def box30129_1_gram111 : Tree 12 := .close 8 0xb9849842425142b8b498219898429852
private theorem box30129_1_gram111_checked : box30129_1_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram111_run (by decide +kernel)

private def box30129_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram110_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842))).map Grid.toRows)
private def box30129_1_gram112_run0 : Option (Grid 12) := box30129_1_gram112_run0Rows.map Grid.ofRows
private theorem box30129_1_gram112_run0_eq : (box30129_1_gram110_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842)) = box30129_1_gram112_run0 := by decide +kernel

private theorem box30129_1_gram112_run : box30129_1_gram110_right.bind (run row30129Orientation.signs 7 0xb284425142b8b4982198b2859842) = box30129_1_gram112_run0 :=
  box30129_1_gram112_run0_eq

def box30129_1_gram112 : Tree 12 := .close 7 0xb284425142b8b4982198b2859842
private theorem box30129_1_gram112_checked : box30129_1_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram110_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram112_run (by decide +kernel)

def box30129_1_gram110 : Tree 12 := .split 3 0x425121989154 2 8 (-9476904093970) box30129_1_gram111 box30129_1_gram112
private theorem box30129_1_gram110_checked : box30129_1_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram109_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram110_run box30129_1_gram110_left_eq box30129_1_gram110_right_eq box30129_1_gram111_checked box30129_1_gram112_checked

private def box30129_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram109_right.bind (run row30129Orientation.signs 14 0x21505041405150414051504140515041b48581a49154a45140515041))).map Grid.toRows)
private def box30129_1_gram113_run0 : Option (Grid 12) := box30129_1_gram113_run0Rows.map Grid.ofRows
private theorem box30129_1_gram113_run0_eq : (box30129_1_gram109_right.bind (run row30129Orientation.signs 14 0x21505041405150414051504140515041b48581a49154a45140515041)) = box30129_1_gram113_run0 := by decide +kernel

private theorem box30129_1_gram113_run : box30129_1_gram109_right.bind (run row30129Orientation.signs 14 0x21505041405150414051504140515041b48581a49154a45140515041) = box30129_1_gram113_run0 :=
  box30129_1_gram113_run0_eq

private def box30129_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram113_run0 0 0 2 8 (-9476904093970) false).map Grid.toRows)
private def box30129_1_gram113_left : Option (Grid 12) := box30129_1_gram113_leftRows.map Grid.ofRows
private theorem box30129_1_gram113_left_eq : splitChild? row30129Orientation.signs box30129_1_gram113_run0 0 0 2 8 (-9476904093970) false = box30129_1_gram113_left := by decide +kernel

private def box30129_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram113_run0 0 0 2 8 (-9476904093970) true).map Grid.toRows)
private def box30129_1_gram113_right : Option (Grid 12) := box30129_1_gram113_rightRows.map Grid.ofRows
private theorem box30129_1_gram113_right_eq : splitChild? row30129Orientation.signs box30129_1_gram113_run0 0 0 2 8 (-9476904093970) true = box30129_1_gram113_right := by decide +kernel

private def box30129_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram113_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_1_gram114_run0 : Option (Grid 12) := box30129_1_gram114_run0Rows.map Grid.ofRows
private theorem box30129_1_gram114_run0_eq : (box30129_1_gram113_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_1_gram114_run0 := by decide +kernel

private theorem box30129_1_gram114_run : box30129_1_gram113_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_1_gram114_run0 :=
  box30129_1_gram114_run0_eq

private def box30129_1_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram114_run0 0 0 5 8 (-46911178750501) false).map Grid.toRows)
private def box30129_1_gram114_left : Option (Grid 12) := box30129_1_gram114_leftRows.map Grid.ofRows
private theorem box30129_1_gram114_left_eq : splitChild? row30129Orientation.signs box30129_1_gram114_run0 0 0 5 8 (-46911178750501) false = box30129_1_gram114_left := by decide +kernel

private def box30129_1_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_1_gram114_run0 0 0 5 8 (-46911178750501) true).map Grid.toRows)
private def box30129_1_gram114_right : Option (Grid 12) := box30129_1_gram114_rightRows.map Grid.ofRows
private theorem box30129_1_gram114_right_eq : splitChild? row30129Orientation.signs box30129_1_gram114_run0 0 0 5 8 (-46911178750501) true = box30129_1_gram114_right := by decide +kernel

private def box30129_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram114_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_1_gram115_run0 : Option (Grid 12) := box30129_1_gram115_run0Rows.map Grid.ofRows
private theorem box30129_1_gram115_run0_eq : (box30129_1_gram114_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_1_gram115_run0 := by decide +kernel

private theorem box30129_1_gram115_run : box30129_1_gram114_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_1_gram115_run0 :=
  box30129_1_gram115_run0_eq

def box30129_1_gram115 : Tree 12 := .close 1 0x8054
private theorem box30129_1_gram115_checked : box30129_1_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram114_left = true :=
  Tree.checkToFrom_close_eq box30129_1_gram115_run (by decide +kernel)

private def box30129_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram114_right.bind (run row30129Orientation.signs 32 0x865285b165b1b561825161b9619886b59685b1852185b184918281526152984242512198918581929842425121ba42b8b265b1846582815221ba86b5b265b1846582815221ba86b5b265658286b5658286b5658286b5658286b565b2ba85b285a285b185b1848152))).map Grid.toRows)
private def box30129_1_gram116_run0 : Option (Grid 12) := box30129_1_gram116_run0Rows.map Grid.ofRows
private theorem box30129_1_gram116_run0_eq : (box30129_1_gram114_right.bind (run row30129Orientation.signs 32 0x865285b165b1b561825161b9619886b59685b1852185b184918281526152984242512198918581929842425121ba42b8b265b1846582815221ba86b5b265b1846582815221ba86b5b265658286b5658286b5658286b5658286b565b2ba85b285a285b185b1848152)) = box30129_1_gram116_run0 := by decide +kernel

private def box30129_1_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram116_run0.bind (run row30129Orientation.signs 20 0x865285b165b1b561825161b9619886b59685b1852185b18491828152615298424251219891858192))).map Grid.toRows)
private def box30129_1_gram116_run32 : Option (Grid 12) := box30129_1_gram116_run32Rows.map Grid.ofRows
private theorem box30129_1_gram116_run32_eq : (box30129_1_gram116_run0.bind (run row30129Orientation.signs 20 0x865285b165b1b561825161b9619886b59685b1852185b18491828152615298424251219891858192)) = box30129_1_gram116_run32 := by decide +kernel

private theorem box30129_1_gram116_run : box30129_1_gram114_right.bind (run row30129Orientation.signs 52 0x865285b165b1b561825161b9619886b59685b1852185b184918281526152984242512198918581929842425121ba42b8b265b1846582815221ba86b5b265b1846582815221ba86b5b265658286b5658286b5658286b5658286b565b2ba85b285a285b185b1848152) = box30129_1_gram116_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0x865285b165b1b561825161b9619886b59685b1852185b184918281526152984242512198918581929842425121ba42b8b265b1846582815221ba86b5b265b1846582815221ba86b5b265658286b5658286b5658286b5658286b565b2ba85b285a285b185b1848152 box30129_1_gram116_run0_eq (box30129_1_gram116_run32_eq)

def box30129_1_gram116 : Tree 12 := .close 52 0x865285b165b1b561825161b9619886b59685b1852185b184918281526152984242512198918581929842425121ba42b8b265b1846582815221ba86b5b265b1846582815221ba86b5b265658286b5658286b5658286b5658286b565b2ba85b285a285b185b1848152
private theorem box30129_1_gram116_checked : box30129_1_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram114_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram116_run (by decide +kernel)

def box30129_1_gram114 : Tree 12 := .split 1 0x9852 5 8 (-46911178750501) box30129_1_gram115 box30129_1_gram116
private theorem box30129_1_gram114_checked : box30129_1_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram113_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram114_run box30129_1_gram114_left_eq box30129_1_gram114_right_eq box30129_1_gram115_checked box30129_1_gram116_checked

private def box30129_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram113_right.bind (run row30129Orientation.signs 11 0x81428291429192814251984121984285819291829852))).map Grid.toRows)
private def box30129_1_gram117_run0 : Option (Grid 12) := box30129_1_gram117_run0Rows.map Grid.ofRows
private theorem box30129_1_gram117_run0_eq : (box30129_1_gram113_right.bind (run row30129Orientation.signs 11 0x81428291429192814251984121984285819291829852)) = box30129_1_gram117_run0 := by decide +kernel

private theorem box30129_1_gram117_run : box30129_1_gram113_right.bind (run row30129Orientation.signs 11 0x81428291429192814251984121984285819291829852) = box30129_1_gram117_run0 :=
  box30129_1_gram117_run0_eq

def box30129_1_gram117 : Tree 12 := .close 11 0x81428291429192814251984121984285819291829852
private theorem box30129_1_gram117_checked : box30129_1_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram113_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram117_run (by decide +kernel)

def box30129_1_gram113 : Tree 12 := .split 14 0x21505041405150414051504140515041b48581a49154a45140515041 2 8 (-9476904093970) box30129_1_gram114 box30129_1_gram117
private theorem box30129_1_gram113_checked : box30129_1_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram109_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram113_run box30129_1_gram113_left_eq box30129_1_gram113_right_eq box30129_1_gram114_checked box30129_1_gram117_checked

def box30129_1_gram109 : Tree 12 := .split 1 0xb285 4 5 (158265958901298) box30129_1_gram110 box30129_1_gram113
private theorem box30129_1_gram109_checked : box30129_1_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram107_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram109_run box30129_1_gram109_left_eq box30129_1_gram109_right_eq box30129_1_gram110_checked box30129_1_gram113_checked

def box30129_1_gram107 : Tree 12 := .split 1 0x9852 5 8 (-79141623271361) box30129_1_gram108 box30129_1_gram109
private theorem box30129_1_gram107_checked : box30129_1_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram106_left = true :=
  Tree.checkToFrom_split_eq box30129_1_gram107_run box30129_1_gram107_left_eq box30129_1_gram107_right_eq box30129_1_gram108_checked box30129_1_gram109_checked

private def box30129_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_1_gram106_right.bind (run row30129Orientation.signs 25 0x9154548291828152984285424251542182b521b5b294b19421949182b1529842425142b942a8b4982198b285859291829852))).map Grid.toRows)
private def box30129_1_gram118_run0 : Option (Grid 12) := box30129_1_gram118_run0Rows.map Grid.ofRows
private theorem box30129_1_gram118_run0_eq : (box30129_1_gram106_right.bind (run row30129Orientation.signs 25 0x9154548291828152984285424251542182b521b5b294b19421949182b1529842425142b942a8b4982198b285859291829852)) = box30129_1_gram118_run0 := by decide +kernel

private theorem box30129_1_gram118_run : box30129_1_gram106_right.bind (run row30129Orientation.signs 25 0x9154548291828152984285424251542182b521b5b294b19421949182b1529842425142b942a8b4982198b285859291829852) = box30129_1_gram118_run0 :=
  box30129_1_gram118_run0_eq

def box30129_1_gram118 : Tree 12 := .close 25 0x9154548291828152984285424251542182b521b5b294b19421949182b1529842425142b942a8b4982198b285859291829852
private theorem box30129_1_gram118_checked : box30129_1_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram106_right = true :=
  Tree.checkToFrom_close_eq box30129_1_gram118_run (by decide +kernel)

def box30129_1_gram106 : Tree 12 := .split 3 0x42a881a4a451 2 8 (29533066077712) box30129_1_gram107 box30129_1_gram118
private theorem box30129_1_gram106_checked : box30129_1_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram98_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram106_run box30129_1_gram106_left_eq box30129_1_gram106_right_eq box30129_1_gram107_checked box30129_1_gram118_checked

def box30129_1_gram98 : Tree 12 := .split 0 0x0 4 5 (112005162850217) box30129_1_gram99 box30129_1_gram106
theorem box30129_1_gram98_checked : box30129_1_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_1_gram98_run box30129_1_gram98_left_eq box30129_1_gram98_right_eq box30129_1_gram99_checked box30129_1_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
