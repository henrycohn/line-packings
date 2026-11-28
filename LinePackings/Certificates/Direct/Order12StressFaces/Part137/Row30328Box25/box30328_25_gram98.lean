module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram97_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_25_gram98_run0 : Option (Grid 12) := box30328_25_gram98_run0Rows.map Grid.ofRows
private theorem box30328_25_gram98_run0_eq : (box30328_25_gram97_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_25_gram98_run0 := by decide +kernel

private theorem box30328_25_gram98_run : box30328_25_gram97_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_25_gram98_run0 :=
  box30328_25_gram98_run0_eq

private def box30328_25_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram98_run0 0 0 0 5 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram98_left : Option (Grid 12) := box30328_25_gram98_leftRows.map Grid.ofRows
private theorem box30328_25_gram98_left_eq : splitChild? row30328Orientation.signs box30328_25_gram98_run0 0 0 0 5 (95180821442663) false = box30328_25_gram98_left := by decide +kernel

private def box30328_25_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram98_run0 0 0 0 5 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram98_right : Option (Grid 12) := box30328_25_gram98_rightRows.map Grid.ofRows
private theorem box30328_25_gram98_right_eq : splitChild? row30328Orientation.signs box30328_25_gram98_run0 0 0 0 5 (95180821442663) true = box30328_25_gram98_right := by decide +kernel

private def box30328_25_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram98_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram99_run0 : Option (Grid 12) := box30328_25_gram99_run0Rows.map Grid.ofRows
private theorem box30328_25_gram99_run0_eq : (box30328_25_gram98_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram99_run0 := by decide +kernel

private theorem box30328_25_gram99_run : box30328_25_gram98_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram99_run0 :=
  box30328_25_gram99_run0_eq

private def box30328_25_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram99_run0 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram99_left : Option (Grid 12) := box30328_25_gram99_leftRows.map Grid.ofRows
private theorem box30328_25_gram99_left_eq : splitChild? row30328Orientation.signs box30328_25_gram99_run0 0 0 0 7 (140544712837054) false = box30328_25_gram99_left := by decide +kernel

private def box30328_25_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram99_run0 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram99_right : Option (Grid 12) := box30328_25_gram99_rightRows.map Grid.ofRows
private theorem box30328_25_gram99_right_eq : splitChild? row30328Orientation.signs box30328_25_gram99_run0 0 0 0 7 (140544712837054) true = box30328_25_gram99_right := by decide +kernel

private def box30328_25_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram99_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_25_gram100_run0 : Option (Grid 12) := box30328_25_gram100_run0Rows.map Grid.ofRows
private theorem box30328_25_gram100_run0_eq : (box30328_25_gram99_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_25_gram100_run0 := by decide +kernel

private theorem box30328_25_gram100_run : box30328_25_gram99_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_25_gram100_run0 :=
  box30328_25_gram100_run0_eq

private def box30328_25_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram100_run0 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram100_left : Option (Grid 12) := box30328_25_gram100_leftRows.map Grid.ofRows
private theorem box30328_25_gram100_left_eq : splitChild? row30328Orientation.signs box30328_25_gram100_run0 0 0 5 7 (-188082736438698) false = box30328_25_gram100_left := by decide +kernel

private def box30328_25_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram100_run0 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram100_right : Option (Grid 12) := box30328_25_gram100_rightRows.map Grid.ofRows
private theorem box30328_25_gram100_right_eq : splitChild? row30328Orientation.signs box30328_25_gram100_run0 0 0 5 7 (-188082736438698) true = box30328_25_gram100_right := by decide +kernel

private def box30328_25_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram100_left.bind (run row30328Orientation.signs 32 0x632032767620632060736372321063b831a5a37286b0a1b0b3a03270865072b5b0738053b05265b0b3a053203120b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram101_run0 : Option (Grid 12) := box30328_25_gram101_run0Rows.map Grid.ofRows
private theorem box30328_25_gram101_run0_eq : (box30328_25_gram100_left.bind (run row30328Orientation.signs 32 0x632032767620632060736372321063b831a5a37286b0a1b0b3a03270865072b5b0738053b05265b0b3a053203120b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75)) = box30328_25_gram101_run0 := by decide +kernel

private def box30328_25_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram101_run0.bind (run row30328Orientation.signs 8 0x632032767620632060736372321063b8))).map Grid.toRows)
private def box30328_25_gram101_run32 : Option (Grid 12) := box30328_25_gram101_run32Rows.map Grid.ofRows
private theorem box30328_25_gram101_run32_eq : (box30328_25_gram101_run0.bind (run row30328Orientation.signs 8 0x632032767620632060736372321063b8)) = box30328_25_gram101_run32 := by decide +kernel

private theorem box30328_25_gram101_run : box30328_25_gram100_left.bind (run row30328Orientation.signs 40 0x632032767620632060736372321063b831a5a37286b0a1b0b3a03270865072b5b0738053b05265b0b3a053203120b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75) = box30328_25_gram101_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x632032767620632060736372321063b831a5a37286b0a1b0b3a03270865072b5b0738053b05265b0b3a053203120b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75 box30328_25_gram101_run0_eq (box30328_25_gram101_run32_eq)

def box30328_25_gram101 : Tree 12 := .close 40 0x632032767620632060736372321063b831a5a37286b0a1b0b3a03270865072b5b0738053b05265b0b3a053203120b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75
private theorem box30328_25_gram101_checked : box30328_25_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram100_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram101_run (by decide +kernel)

private def box30328_25_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram100_right.bind (run row30328Orientation.signs 6 0xb3a7a372a07272b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram102_run0 : Option (Grid 12) := box30328_25_gram102_run0Rows.map Grid.ofRows
private theorem box30328_25_gram102_run0_eq : (box30328_25_gram100_right.bind (run row30328Orientation.signs 6 0xb3a7a372a07272b5b2a5ba75)) = box30328_25_gram102_run0 := by decide +kernel

private theorem box30328_25_gram102_run : box30328_25_gram100_right.bind (run row30328Orientation.signs 6 0xb3a7a372a07272b5b2a5ba75) = box30328_25_gram102_run0 :=
  box30328_25_gram102_run0_eq

private def box30328_25_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram102_run0 0 0 0 5 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram102_left : Option (Grid 12) := box30328_25_gram102_leftRows.map Grid.ofRows
private theorem box30328_25_gram102_left_eq : splitChild? row30328Orientation.signs box30328_25_gram102_run0 0 0 0 5 (83839848594065) false = box30328_25_gram102_left := by decide +kernel

private def box30328_25_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram102_run0 0 0 0 5 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram102_right : Option (Grid 12) := box30328_25_gram102_rightRows.map Grid.ofRows
private theorem box30328_25_gram102_right_eq : splitChild? row30328Orientation.signs box30328_25_gram102_run0 0 0 0 5 (83839848594065) true = box30328_25_gram102_right := by decide +kernel

private def box30328_25_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram102_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram103_run0 : Option (Grid 12) := box30328_25_gram103_run0Rows.map Grid.ofRows
private theorem box30328_25_gram103_run0_eq : (box30328_25_gram102_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram103_run0 := by decide +kernel

private theorem box30328_25_gram103_run : box30328_25_gram102_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram103_run0 :=
  box30328_25_gram103_run0_eq

private def box30328_25_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram103_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram103_left : Option (Grid 12) := box30328_25_gram103_leftRows.map Grid.ofRows
private theorem box30328_25_gram103_left_eq : splitChild? row30328Orientation.signs box30328_25_gram103_run0 0 0 0 7 (129203739988456) false = box30328_25_gram103_left := by decide +kernel

private def box30328_25_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram103_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram103_right : Option (Grid 12) := box30328_25_gram103_rightRows.map Grid.ofRows
private theorem box30328_25_gram103_right_eq : splitChild? row30328Orientation.signs box30328_25_gram103_run0 0 0 0 7 (129203739988456) true = box30328_25_gram103_right := by decide +kernel

private def box30328_25_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram103_left.bind (run row30328Orientation.signs 8 0xb750b0a5a075b073b3a2a07232707250))).map Grid.toRows)
private def box30328_25_gram104_run0 : Option (Grid 12) := box30328_25_gram104_run0Rows.map Grid.ofRows
private theorem box30328_25_gram104_run0_eq : (box30328_25_gram103_left.bind (run row30328Orientation.signs 8 0xb750b0a5a075b073b3a2a07232707250)) = box30328_25_gram104_run0 := by decide +kernel

private theorem box30328_25_gram104_run : box30328_25_gram103_left.bind (run row30328Orientation.signs 8 0xb750b0a5a075b073b3a2a07232707250) = box30328_25_gram104_run0 :=
  box30328_25_gram104_run0_eq

def box30328_25_gram104 : Tree 12 := .close 8 0xb750b0a5a075b073b3a2a07232707250
private theorem box30328_25_gram104_checked : box30328_25_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram103_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram104_run (by decide +kernel)

private def box30328_25_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram103_right.bind (run row30328Orientation.signs 19 0x503131505320312053b731b771a5b3a032a0a1207120b0a5b073a073a372a072327072507230))).map Grid.toRows)
private def box30328_25_gram105_run0 : Option (Grid 12) := box30328_25_gram105_run0Rows.map Grid.ofRows
private theorem box30328_25_gram105_run0_eq : (box30328_25_gram103_right.bind (run row30328Orientation.signs 19 0x503131505320312053b731b771a5b3a032a0a1207120b0a5b073a073a372a072327072507230)) = box30328_25_gram105_run0 := by decide +kernel

private theorem box30328_25_gram105_run : box30328_25_gram103_right.bind (run row30328Orientation.signs 19 0x503131505320312053b731b771a5b3a032a0a1207120b0a5b073a073a372a072327072507230) = box30328_25_gram105_run0 :=
  box30328_25_gram105_run0_eq

def box30328_25_gram105 : Tree 12 := .close 19 0x503131505320312053b731b771a5b3a032a0a1207120b0a5b073a073a372a072327072507230
private theorem box30328_25_gram105_checked : box30328_25_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram103_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram105_run (by decide +kernel)

def box30328_25_gram103 : Tree 12 := .split 1 0x2150 0 7 (129203739988456) box30328_25_gram104 box30328_25_gram105
private theorem box30328_25_gram103_checked : box30328_25_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram103_run box30328_25_gram103_left_eq box30328_25_gram103_right_eq box30328_25_gram104_checked box30328_25_gram105_checked

private def box30328_25_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram102_right.bind (run row30328Orientation.signs 4 0xb3a0b073b0522150))).map Grid.toRows)
private def box30328_25_gram106_run0 : Option (Grid 12) := box30328_25_gram106_run0Rows.map Grid.ofRows
private theorem box30328_25_gram106_run0_eq : (box30328_25_gram102_right.bind (run row30328Orientation.signs 4 0xb3a0b073b0522150)) = box30328_25_gram106_run0 := by decide +kernel

private theorem box30328_25_gram106_run : box30328_25_gram102_right.bind (run row30328Orientation.signs 4 0xb3a0b073b0522150) = box30328_25_gram106_run0 :=
  box30328_25_gram106_run0_eq

private def box30328_25_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram106_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram106_left : Option (Grid 12) := box30328_25_gram106_leftRows.map Grid.ofRows
private theorem box30328_25_gram106_left_eq : splitChild? row30328Orientation.signs box30328_25_gram106_run0 0 0 0 7 (129203739988456) false = box30328_25_gram106_left := by decide +kernel

private def box30328_25_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram106_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram106_right : Option (Grid 12) := box30328_25_gram106_rightRows.map Grid.ofRows
private theorem box30328_25_gram106_right_eq : splitChild? row30328Orientation.signs box30328_25_gram106_run0 0 0 0 7 (129203739988456) true = box30328_25_gram106_right := by decide +kernel

private def box30328_25_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram106_left.bind (run row30328Orientation.signs 32 0x85636372763265325310321063b853b772b5b3a58653a37265b06370315053203120b210321063b853b731b771a5b0736072b3a072a08650a12071203120b0736572a372a072607232707250))).map Grid.toRows)
private def box30328_25_gram107_run0 : Option (Grid 12) := box30328_25_gram107_run0Rows.map Grid.ofRows
private theorem box30328_25_gram107_run0_eq : (box30328_25_gram106_left.bind (run row30328Orientation.signs 32 0x85636372763265325310321063b853b772b5b3a58653a37265b06370315053203120b210321063b853b731b771a5b0736072b3a072a08650a12071203120b0736572a372a072607232707250)) = box30328_25_gram107_run0 := by decide +kernel

private def box30328_25_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram107_run0.bind (run row30328Orientation.signs 6 0x856363727632653253103210))).map Grid.toRows)
private def box30328_25_gram107_run32 : Option (Grid 12) := box30328_25_gram107_run32Rows.map Grid.ofRows
private theorem box30328_25_gram107_run32_eq : (box30328_25_gram107_run0.bind (run row30328Orientation.signs 6 0x856363727632653253103210)) = box30328_25_gram107_run32 := by decide +kernel

private theorem box30328_25_gram107_run : box30328_25_gram106_left.bind (run row30328Orientation.signs 38 0x85636372763265325310321063b853b772b5b3a58653a37265b06370315053203120b210321063b853b731b771a5b0736072b3a072a08650a12071203120b0736572a372a072607232707250) = box30328_25_gram107_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x85636372763265325310321063b853b772b5b3a58653a37265b06370315053203120b210321063b853b731b771a5b0736072b3a072a08650a12071203120b0736572a372a072607232707250 box30328_25_gram107_run0_eq (box30328_25_gram107_run32_eq)

def box30328_25_gram107 : Tree 12 := .close 38 0x85636372763265325310321063b853b772b5b3a58653a37265b06370315053203120b210321063b853b731b771a5b0736072b3a072a08650a12071203120b0736572a372a072607232707250
private theorem box30328_25_gram107_checked : box30328_25_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram106_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram107_run (by decide +kernel)

private def box30328_25_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram106_right.bind (run row30328Orientation.signs 32 0x508660856583865380536372607265b072a05320321063b853b731b771a5b073a0726072b052b3a0b2a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_25_gram108_run0 : Option (Grid 12) := box30328_25_gram108_run0Rows.map Grid.ofRows
private theorem box30328_25_gram108_run0_eq : (box30328_25_gram106_right.bind (run row30328Orientation.signs 32 0x508660856583865380536372607265b072a05320321063b853b731b771a5b073a0726072b052b3a0b2a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230)) = box30328_25_gram108_run0 := by decide +kernel

private def box30328_25_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram108_run0.bind (run row30328Orientation.signs 5 0x50866085658386538053))).map Grid.toRows)
private def box30328_25_gram108_run32 : Option (Grid 12) := box30328_25_gram108_run32Rows.map Grid.ofRows
private theorem box30328_25_gram108_run32_eq : (box30328_25_gram108_run0.bind (run row30328Orientation.signs 5 0x50866085658386538053)) = box30328_25_gram108_run32 := by decide +kernel

private theorem box30328_25_gram108_run : box30328_25_gram106_right.bind (run row30328Orientation.signs 37 0x508660856583865380536372607265b072a05320321063b853b731b771a5b073a0726072b052b3a0b2a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230) = box30328_25_gram108_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x508660856583865380536372607265b072a05320321063b853b731b771a5b073a0726072b052b3a0b2a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230 box30328_25_gram108_run0_eq (box30328_25_gram108_run32_eq)

def box30328_25_gram108 : Tree 12 := .close 37 0x508660856583865380536372607265b072a05320321063b853b731b771a5b073a0726072b052b3a0b2a072a08650a12071203120b073a0738073b3a26572a372a0726072327072507230
private theorem box30328_25_gram108_checked : box30328_25_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram106_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram108_run (by decide +kernel)

def box30328_25_gram106 : Tree 12 := .split 4 0xb3a0b073b0522150 0 7 (129203739988456) box30328_25_gram107 box30328_25_gram108
private theorem box30328_25_gram106_checked : box30328_25_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram106_run box30328_25_gram106_left_eq box30328_25_gram106_right_eq box30328_25_gram107_checked box30328_25_gram108_checked

def box30328_25_gram102 : Tree 12 := .split 6 0xb3a7a372a07272b5b2a5ba75 0 5 (83839848594065) box30328_25_gram103 box30328_25_gram106
private theorem box30328_25_gram102_checked : box30328_25_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram102_run box30328_25_gram102_left_eq box30328_25_gram102_right_eq box30328_25_gram103_checked box30328_25_gram106_checked

def box30328_25_gram100 : Tree 12 := .split 2 0x63723270 5 7 (-188082736438698) box30328_25_gram101 box30328_25_gram102
private theorem box30328_25_gram100_checked : box30328_25_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram99_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram100_run box30328_25_gram100_left_eq box30328_25_gram100_right_eq box30328_25_gram101_checked box30328_25_gram102_checked

private def box30328_25_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram99_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_25_gram109_run0 : Option (Grid 12) := box30328_25_gram109_run0Rows.map Grid.ofRows
private theorem box30328_25_gram109_run0_eq : (box30328_25_gram99_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230)) = box30328_25_gram109_run0 := by decide +kernel

private theorem box30328_25_gram109_run : box30328_25_gram99_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230) = box30328_25_gram109_run0 :=
  box30328_25_gram109_run0_eq

def box30328_25_gram109 : Tree 12 := .close 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230
private theorem box30328_25_gram109_checked : box30328_25_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram99_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram109_run (by decide +kernel)

def box30328_25_gram99 : Tree 12 := .split 1 0x2150 0 7 (140544712837054) box30328_25_gram100 box30328_25_gram109
private theorem box30328_25_gram99_checked : box30328_25_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram98_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram99_run box30328_25_gram99_left_eq box30328_25_gram99_right_eq box30328_25_gram100_checked box30328_25_gram109_checked

private def box30328_25_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram98_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram110_run0 : Option (Grid 12) := box30328_25_gram110_run0Rows.map Grid.ofRows
private theorem box30328_25_gram110_run0_eq : (box30328_25_gram98_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram110_run0 := by decide +kernel

private theorem box30328_25_gram110_run : box30328_25_gram98_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram110_run0 :=
  box30328_25_gram110_run0_eq

private def box30328_25_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram110_run0 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram110_left : Option (Grid 12) := box30328_25_gram110_leftRows.map Grid.ofRows
private theorem box30328_25_gram110_left_eq : splitChild? row30328Orientation.signs box30328_25_gram110_run0 0 0 0 7 (140544712837054) false = box30328_25_gram110_left := by decide +kernel

private def box30328_25_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram110_run0 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram110_right : Option (Grid 12) := box30328_25_gram110_rightRows.map Grid.ofRows
private theorem box30328_25_gram110_right_eq : splitChild? row30328Orientation.signs box30328_25_gram110_run0 0 0 0 7 (140544712837054) true = box30328_25_gram110_right := by decide +kernel

private def box30328_25_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram110_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_25_gram111_run0 : Option (Grid 12) := box30328_25_gram111_run0Rows.map Grid.ofRows
private theorem box30328_25_gram111_run0_eq : (box30328_25_gram110_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_25_gram111_run0 := by decide +kernel

private theorem box30328_25_gram111_run : box30328_25_gram110_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_25_gram111_run0 :=
  box30328_25_gram111_run0_eq

private def box30328_25_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram111_run0 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram111_left : Option (Grid 12) := box30328_25_gram111_leftRows.map Grid.ofRows
private theorem box30328_25_gram111_left_eq : splitChild? row30328Orientation.signs box30328_25_gram111_run0 0 0 5 7 (-188082736438698) false = box30328_25_gram111_left := by decide +kernel

private def box30328_25_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram111_run0 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram111_right : Option (Grid 12) := box30328_25_gram111_rightRows.map Grid.ofRows
private theorem box30328_25_gram111_right_eq : splitChild? row30328Orientation.signs box30328_25_gram111_run0 0 0 5 7 (-188082736438698) true = box30328_25_gram111_right := by decide +kernel

private def box30328_25_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram111_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b872b58653a3725372a072605265b063703270b21063b853b772b5b073b3a0b210b073b052b3a08650b210b073a372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250))).map Grid.toRows)
private def box30328_25_gram112_run0 : Option (Grid 12) := box30328_25_gram112_run0Rows.map Grid.ofRows
private theorem box30328_25_gram112_run0_eq : (box30328_25_gram111_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b872b58653a3725372a072605265b063703270b21063b853b772b5b073b3a0b210b073b052b3a08650b210b073a372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250)) = box30328_25_gram112_run0 := by decide +kernel

private def box30328_25_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram112_run0.bind (run row30328Orientation.signs 23 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b872b58653a3725372))).map Grid.toRows)
private def box30328_25_gram112_run32 : Option (Grid 12) := box30328_25_gram112_run32Rows.map Grid.ofRows
private theorem box30328_25_gram112_run32_eq : (box30328_25_gram112_run0.bind (run row30328Orientation.signs 23 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b872b58653a3725372)) = box30328_25_gram112_run32 := by decide +kernel

private theorem box30328_25_gram112_run : box30328_25_gram111_left.bind (run row30328Orientation.signs 55 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b872b58653a3725372a072605265b063703270b21063b853b772b5b073b3a0b210b073b052b3a08650b210b073a372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250) = box30328_25_gram112_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b872b58653a3725372a072605265b063703270b21063b853b772b5b073b3a0b210b073b052b3a08650b210b073a372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250 box30328_25_gram112_run0_eq (box30328_25_gram112_run32_eq)

def box30328_25_gram112 : Tree 12 := .close 55 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b872b58653a3725372a072605265b063703270b21063b853b772b5b073b3a0b210b073b052b3a08650b210b073a372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250
private theorem box30328_25_gram112_checked : box30328_25_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram111_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram112_run (by decide +kernel)

private def box30328_25_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram111_right.bind (run row30328Orientation.signs 8 0xb3a7a372a072327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram113_run0 : Option (Grid 12) := box30328_25_gram113_run0Rows.map Grid.ofRows
private theorem box30328_25_gram113_run0_eq : (box30328_25_gram111_right.bind (run row30328Orientation.signs 8 0xb3a7a372a072327072b5a1b5b2a5ba75)) = box30328_25_gram113_run0 := by decide +kernel

private theorem box30328_25_gram113_run : box30328_25_gram111_right.bind (run row30328Orientation.signs 8 0xb3a7a372a072327072b5a1b5b2a5ba75) = box30328_25_gram113_run0 :=
  box30328_25_gram113_run0_eq

private def box30328_25_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram113_run0 0 0 0 5 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram113_left : Option (Grid 12) := box30328_25_gram113_leftRows.map Grid.ofRows
private theorem box30328_25_gram113_left_eq : splitChild? row30328Orientation.signs box30328_25_gram113_run0 0 0 0 5 (106521794291261) false = box30328_25_gram113_left := by decide +kernel

private def box30328_25_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram113_run0 0 0 0 5 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram113_right : Option (Grid 12) := box30328_25_gram113_rightRows.map Grid.ofRows
private theorem box30328_25_gram113_right_eq : splitChild? row30328Orientation.signs box30328_25_gram113_run0 0 0 0 5 (106521794291261) true = box30328_25_gram113_right := by decide +kernel

private def box30328_25_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram113_left.bind (run row30328Orientation.signs 6 0xb3a0b073b3a0b073b0522150))).map Grid.toRows)
private def box30328_25_gram114_run0 : Option (Grid 12) := box30328_25_gram114_run0Rows.map Grid.ofRows
private theorem box30328_25_gram114_run0_eq : (box30328_25_gram113_left.bind (run row30328Orientation.signs 6 0xb3a0b073b3a0b073b0522150)) = box30328_25_gram114_run0 := by decide +kernel

private theorem box30328_25_gram114_run : box30328_25_gram113_left.bind (run row30328Orientation.signs 6 0xb3a0b073b3a0b073b0522150) = box30328_25_gram114_run0 :=
  box30328_25_gram114_run0_eq

private def box30328_25_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram114_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram114_left : Option (Grid 12) := box30328_25_gram114_leftRows.map Grid.ofRows
private theorem box30328_25_gram114_left_eq : splitChild? row30328Orientation.signs box30328_25_gram114_run0 0 0 0 7 (129203739988456) false = box30328_25_gram114_left := by decide +kernel

private def box30328_25_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram114_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram114_right : Option (Grid 12) := box30328_25_gram114_rightRows.map Grid.ofRows
private theorem box30328_25_gram114_right_eq : splitChild? row30328Orientation.signs box30328_25_gram114_run0 0 0 0 7 (129203739988456) true = box30328_25_gram114_right := by decide +kernel

private def box30328_25_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram114_left.bind (run row30328Orientation.signs 32 0x856086508520652080b682766583b0736073726382538053637260728732763282305320b310321063b853b731b782b672b58653b05265b0b3a06370b250532071203120b210321063b853b731b771a5b073a372a0726072b052a051b3a072a032a08650a12071203120b210b0736572a372a072607232707250))).map Grid.toRows)
private def box30328_25_gram115_run0 : Option (Grid 12) := box30328_25_gram115_run0Rows.map Grid.ofRows
private theorem box30328_25_gram115_run0_eq : (box30328_25_gram114_left.bind (run row30328Orientation.signs 32 0x856086508520652080b682766583b0736073726382538053637260728732763282305320b310321063b853b731b782b672b58653b05265b0b3a06370b250532071203120b210321063b853b731b771a5b073a372a0726072b052a051b3a072a032a08650a12071203120b210b0736572a372a072607232707250)) = box30328_25_gram115_run0 := by decide +kernel

private def box30328_25_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram115_run0.bind (run row30328Orientation.signs 29 0x856086508520652080b682766583b0736073726382538053637260728732763282305320b310321063b853b731b782b672b58653b05265b0b3a0))).map Grid.toRows)
private def box30328_25_gram115_run32 : Option (Grid 12) := box30328_25_gram115_run32Rows.map Grid.ofRows
private theorem box30328_25_gram115_run32_eq : (box30328_25_gram115_run0.bind (run row30328Orientation.signs 29 0x856086508520652080b682766583b0736073726382538053637260728732763282305320b310321063b853b731b782b672b58653b05265b0b3a0)) = box30328_25_gram115_run32 := by decide +kernel

private theorem box30328_25_gram115_run : box30328_25_gram114_left.bind (run row30328Orientation.signs 61 0x856086508520652080b682766583b0736073726382538053637260728732763282305320b310321063b853b731b782b672b58653b05265b0b3a06370b250532071203120b210321063b853b731b771a5b073a372a0726072b052a051b3a072a032a08650a12071203120b210b0736572a372a072607232707250) = box30328_25_gram115_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x856086508520652080b682766583b0736073726382538053637260728732763282305320b310321063b853b731b782b672b58653b05265b0b3a06370b250532071203120b210321063b853b731b771a5b073a372a0726072b052a051b3a072a032a08650a12071203120b210b0736572a372a072607232707250 box30328_25_gram115_run0_eq (box30328_25_gram115_run32_eq)

def box30328_25_gram115 : Tree 12 := .close 61 0x856086508520652080b682766583b0736073726382538053637260728732763282305320b310321063b853b731b782b672b58653b05265b0b3a06370b250532071203120b210321063b853b731b771a5b073a372a0726072b052a051b3a072a032a08650a12071203120b210b0736572a372a072607232707250
private theorem box30328_25_gram115_checked : box30328_25_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram114_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram115_run (by decide +kernel)

private def box30328_25_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram114_right.bind (run row30328Orientation.signs 32 0x763063b860b880b68653805363726072b05265b072a05320b210321063b853b731b771a5b073b3a08650a12071203120a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_25_gram116_run0 : Option (Grid 12) := box30328_25_gram116_run0Rows.map Grid.ofRows
private theorem box30328_25_gram116_run0_eq : (box30328_25_gram114_right.bind (run row30328Orientation.signs 32 0x763063b860b880b68653805363726072b05265b072a05320b210321063b853b731b771a5b073b3a08650a12071203120a07380736572a372a0726072327072507230)) = box30328_25_gram116_run0 := by decide +kernel

private def box30328_25_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram116_run0.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_25_gram116_run32 : Option (Grid 12) := box30328_25_gram116_run32Rows.map Grid.ofRows
private theorem box30328_25_gram116_run32_eq : (box30328_25_gram116_run0.bind (run row30328Orientation.signs 1 0x7630)) = box30328_25_gram116_run32 := by decide +kernel

private theorem box30328_25_gram116_run : box30328_25_gram114_right.bind (run row30328Orientation.signs 33 0x763063b860b880b68653805363726072b05265b072a05320b210321063b853b731b771a5b073b3a08650a12071203120a07380736572a372a0726072327072507230) = box30328_25_gram116_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x763063b860b880b68653805363726072b05265b072a05320b210321063b853b731b771a5b073b3a08650a12071203120a07380736572a372a0726072327072507230 box30328_25_gram116_run0_eq (box30328_25_gram116_run32_eq)

def box30328_25_gram116 : Tree 12 := .close 33 0x763063b860b880b68653805363726072b05265b072a05320b210321063b853b731b771a5b073b3a08650a12071203120a07380736572a372a0726072327072507230
private theorem box30328_25_gram116_checked : box30328_25_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram114_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram116_run (by decide +kernel)

def box30328_25_gram114 : Tree 12 := .split 6 0xb3a0b073b3a0b073b0522150 0 7 (129203739988456) box30328_25_gram115 box30328_25_gram116
private theorem box30328_25_gram114_checked : box30328_25_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram114_run box30328_25_gram114_left_eq box30328_25_gram114_right_eq box30328_25_gram115_checked box30328_25_gram116_checked

private def box30328_25_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram113_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_25_gram117_run0 : Option (Grid 12) := box30328_25_gram117_run0Rows.map Grid.ofRows
private theorem box30328_25_gram117_run0_eq : (box30328_25_gram113_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_25_gram117_run0 := by decide +kernel

private theorem box30328_25_gram117_run : box30328_25_gram113_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_25_gram117_run0 :=
  box30328_25_gram117_run0_eq

private def box30328_25_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram117_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram117_left : Option (Grid 12) := box30328_25_gram117_leftRows.map Grid.ofRows
private theorem box30328_25_gram117_left_eq : splitChild? row30328Orientation.signs box30328_25_gram117_run0 0 0 0 7 (129203739988456) false = box30328_25_gram117_left := by decide +kernel

private def box30328_25_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram117_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram117_right : Option (Grid 12) := box30328_25_gram117_rightRows.map Grid.ofRows
private theorem box30328_25_gram117_right_eq : splitChild? row30328Orientation.signs box30328_25_gram117_run0 0 0 0 7 (129203739988456) true = box30328_25_gram117_right := by decide +kernel

private def box30328_25_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram117_left.bind (run row30328Orientation.signs 32 0x85636372763265325320321063b872b5865365b06370865031505320b210321063b853b731b7b0736072b3a072a08650b0736572a372a0726072b052a051b3a072a032a0a120b21071a5b073b3a2a372a172a072327072507120))).map Grid.toRows)
private def box30328_25_gram118_run0 : Option (Grid 12) := box30328_25_gram118_run0Rows.map Grid.ofRows
private theorem box30328_25_gram118_run0_eq : (box30328_25_gram117_left.bind (run row30328Orientation.signs 32 0x85636372763265325320321063b872b5865365b06370865031505320b210321063b853b731b7b0736072b3a072a08650b0736572a372a0726072b052a051b3a072a032a0a120b21071a5b073b3a2a372a172a072327072507120)) = box30328_25_gram118_run0 := by decide +kernel

private def box30328_25_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram118_run0.bind (run row30328Orientation.signs 13 0x85636372763265325320321063b872b5865365b0637086503150))).map Grid.toRows)
private def box30328_25_gram118_run32 : Option (Grid 12) := box30328_25_gram118_run32Rows.map Grid.ofRows
private theorem box30328_25_gram118_run32_eq : (box30328_25_gram118_run0.bind (run row30328Orientation.signs 13 0x85636372763265325320321063b872b5865365b0637086503150)) = box30328_25_gram118_run32 := by decide +kernel

private theorem box30328_25_gram118_run : box30328_25_gram117_left.bind (run row30328Orientation.signs 45 0x85636372763265325320321063b872b5865365b06370865031505320b210321063b853b731b7b0736072b3a072a08650b0736572a372a0726072b052a051b3a072a032a0a120b21071a5b073b3a2a372a172a072327072507120) = box30328_25_gram118_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x85636372763265325320321063b872b5865365b06370865031505320b210321063b853b731b7b0736072b3a072a08650b0736572a372a0726072b052a051b3a072a032a0a120b21071a5b073b3a2a372a172a072327072507120 box30328_25_gram118_run0_eq (box30328_25_gram118_run32_eq)

def box30328_25_gram118 : Tree 12 := .close 45 0x85636372763265325320321063b872b5865365b06370865031505320b210321063b853b731b7b0736072b3a072a08650b0736572a372a0726072b052a051b3a072a032a0a120b21071a5b073b3a2a372a172a072327072507120
private theorem box30328_25_gram118_checked : box30328_25_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram117_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram118_run (by decide +kernel)

private def box30328_25_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram117_right.bind (run row30328Orientation.signs 32 0x852080b6827672b587658073607386538253873287b065b06370b250873082305320321063b853b731b782b680b671a5b073b0526052b3a08650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_25_gram119_run0 : Option (Grid 12) := box30328_25_gram119_run0Rows.map Grid.ofRows
private theorem box30328_25_gram119_run0_eq : (box30328_25_gram117_right.bind (run row30328Orientation.signs 32 0x852080b6827672b587658073607386538253873287b065b06370b250873082305320321063b853b731b782b680b671a5b073b0526052b3a08650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230)) = box30328_25_gram119_run0 := by decide +kernel

private def box30328_25_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram119_run0.bind (run row30328Orientation.signs 11 0x852080b6827672b587658073607386538253873287b0))).map Grid.toRows)
private def box30328_25_gram119_run32 : Option (Grid 12) := box30328_25_gram119_run32Rows.map Grid.ofRows
private theorem box30328_25_gram119_run32_eq : (box30328_25_gram119_run0.bind (run row30328Orientation.signs 11 0x852080b6827672b587658073607386538253873287b0)) = box30328_25_gram119_run32 := by decide +kernel

private theorem box30328_25_gram119_run : box30328_25_gram117_right.bind (run row30328Orientation.signs 43 0x852080b6827672b587658073607386538253873287b065b06370b250873082305320321063b853b731b782b680b671a5b073b0526052b3a08650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230) = box30328_25_gram119_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x852080b6827672b587658073607386538253873287b065b06370b250873082305320321063b853b731b782b680b671a5b073b0526052b3a08650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230 box30328_25_gram119_run0_eq (box30328_25_gram119_run32_eq)

def box30328_25_gram119 : Tree 12 := .close 43 0x852080b6827672b587658073607386538253873287b065b06370b250873082305320321063b853b731b782b680b671a5b073b0526052b3a08650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230
private theorem box30328_25_gram119_checked : box30328_25_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram117_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram119_run (by decide +kernel)

def box30328_25_gram117 : Tree 12 := .split 3 0x3120b0522150 0 7 (129203739988456) box30328_25_gram118 box30328_25_gram119
private theorem box30328_25_gram117_checked : box30328_25_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram117_run box30328_25_gram117_left_eq box30328_25_gram117_right_eq box30328_25_gram118_checked box30328_25_gram119_checked

def box30328_25_gram113 : Tree 12 := .split 8 0xb3a7a372a072327072b5a1b5b2a5ba75 0 5 (106521794291261) box30328_25_gram114 box30328_25_gram117
private theorem box30328_25_gram113_checked : box30328_25_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram111_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram113_run box30328_25_gram113_left_eq box30328_25_gram113_right_eq box30328_25_gram114_checked box30328_25_gram117_checked

def box30328_25_gram111 : Tree 12 := .split 2 0x63723270 5 7 (-188082736438698) box30328_25_gram112 box30328_25_gram113
private theorem box30328_25_gram111_checked : box30328_25_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram110_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram111_run box30328_25_gram111_left_eq box30328_25_gram111_right_eq box30328_25_gram112_checked box30328_25_gram113_checked

private def box30328_25_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram110_right.bind (run row30328Orientation.signs 29 0x763063b8b3876073876363708650873063b880b6b073605265a0b3a0865060a2b0526052b2a7b0a5a07380736572a3726372a072327072507230))).map Grid.toRows)
private def box30328_25_gram120_run0 : Option (Grid 12) := box30328_25_gram120_run0Rows.map Grid.ofRows
private theorem box30328_25_gram120_run0_eq : (box30328_25_gram110_right.bind (run row30328Orientation.signs 29 0x763063b8b3876073876363708650873063b880b6b073605265a0b3a0865060a2b0526052b2a7b0a5a07380736572a3726372a072327072507230)) = box30328_25_gram120_run0 := by decide +kernel

private theorem box30328_25_gram120_run : box30328_25_gram110_right.bind (run row30328Orientation.signs 29 0x763063b8b3876073876363708650873063b880b6b073605265a0b3a0865060a2b0526052b2a7b0a5a07380736572a3726372a072327072507230) = box30328_25_gram120_run0 :=
  box30328_25_gram120_run0_eq

def box30328_25_gram120 : Tree 12 := .close 29 0x763063b8b3876073876363708650873063b880b6b073605265a0b3a0865060a2b0526052b2a7b0a5a07380736572a3726372a072327072507230
private theorem box30328_25_gram120_checked : box30328_25_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram110_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram120_run (by decide +kernel)

def box30328_25_gram110 : Tree 12 := .split 1 0x2150 0 7 (140544712837054) box30328_25_gram111 box30328_25_gram120
private theorem box30328_25_gram110_checked : box30328_25_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram98_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram110_run box30328_25_gram110_left_eq box30328_25_gram110_right_eq box30328_25_gram111_checked box30328_25_gram120_checked

def box30328_25_gram98 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (95180821442663) box30328_25_gram99 box30328_25_gram110
theorem box30328_25_gram98_checked : box30328_25_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram97_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram98_run box30328_25_gram98_left_eq box30328_25_gram98_right_eq box30328_25_gram99_checked box30328_25_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
