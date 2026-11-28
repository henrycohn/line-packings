module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.Bounds

/-! # Gram checks for row 11104 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram0_right.bind (run row11104Orientation.signs 2 0x84634362))).map Grid.toRows)
private def box11104_8_gram44_run0 : Option (Grid 12) := box11104_8_gram44_run0Rows.map Grid.ofRows
private theorem box11104_8_gram44_run0_eq : (box11104_8_gram0_right.bind (run row11104Orientation.signs 2 0x84634362)) = box11104_8_gram44_run0 := by decide +kernel

private theorem box11104_8_gram44_run : box11104_8_gram0_right.bind (run row11104Orientation.signs 2 0x84634362) = box11104_8_gram44_run0 :=
  box11104_8_gram44_run0_eq

private def box11104_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram44_run0 0 0 3 4 (63986418592703) false).map Grid.toRows)
private def box11104_8_gram44_left : Option (Grid 12) := box11104_8_gram44_leftRows.map Grid.ofRows
private theorem box11104_8_gram44_left_eq : splitChild? row11104Orientation.signs box11104_8_gram44_run0 0 0 3 4 (63986418592703) false = box11104_8_gram44_left := by decide +kernel

private def box11104_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram44_run0 0 0 3 4 (63986418592703) true).map Grid.toRows)
private def box11104_8_gram44_right : Option (Grid 12) := box11104_8_gram44_rightRows.map Grid.ofRows
private theorem box11104_8_gram44_right_eq : splitChild? row11104Orientation.signs box11104_8_gram44_run0 0 0 3 4 (63986418592703) true = box11104_8_gram44_right := by decide +kernel

private def box11104_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram44_left.bind (run row11104Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11104_8_gram45_run0 : Option (Grid 12) := box11104_8_gram45_run0Rows.map Grid.ofRows
private theorem box11104_8_gram45_run0_eq : (box11104_8_gram44_left.bind (run row11104Orientation.signs 1 0x3210)) = box11104_8_gram45_run0 := by decide +kernel

private theorem box11104_8_gram45_run : box11104_8_gram44_left.bind (run row11104Orientation.signs 1 0x3210) = box11104_8_gram45_run0 :=
  box11104_8_gram45_run0_eq

private def box11104_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram45_run0 0 0 3 6 (139308699093772) false).map Grid.toRows)
private def box11104_8_gram45_left : Option (Grid 12) := box11104_8_gram45_leftRows.map Grid.ofRows
private theorem box11104_8_gram45_left_eq : splitChild? row11104Orientation.signs box11104_8_gram45_run0 0 0 3 6 (139308699093772) false = box11104_8_gram45_left := by decide +kernel

private def box11104_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram45_run0 0 0 3 6 (139308699093772) true).map Grid.toRows)
private def box11104_8_gram45_right : Option (Grid 12) := box11104_8_gram45_rightRows.map Grid.ofRows
private theorem box11104_8_gram45_right_eq : splitChild? row11104Orientation.signs box11104_8_gram45_run0 0 0 3 6 (139308699093772) true = box11104_8_gram45_right := by decide +kernel

private theorem box11104_8_gram46_run : box11104_8_gram45_left.bind (run row11104Orientation.signs 0 0x0) = box11104_8_gram45_left :=
  run_from_zero row11104Orientation.signs 0 box11104_8_gram45_left

private def box11104_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram45_left 0 0 3 4 (43108726495397) false).map Grid.toRows)
private def box11104_8_gram46_left : Option (Grid 12) := box11104_8_gram46_leftRows.map Grid.ofRows
private theorem box11104_8_gram46_left_eq : splitChild? row11104Orientation.signs box11104_8_gram45_left 0 0 3 4 (43108726495397) false = box11104_8_gram46_left := by decide +kernel

private def box11104_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram45_left 0 0 3 4 (43108726495397) true).map Grid.toRows)
private def box11104_8_gram46_right : Option (Grid 12) := box11104_8_gram46_rightRows.map Grid.ofRows
private theorem box11104_8_gram46_right_eq : splitChild? row11104Orientation.signs box11104_8_gram45_left 0 0 3 4 (43108726495397) true = box11104_8_gram46_right := by decide +kernel

private def box11104_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram46_left.bind (run row11104Orientation.signs 14 0x7562743275bab593b483726395433240b398936432646543a3414031))).map Grid.toRows)
private def box11104_8_gram47_run0 : Option (Grid 12) := box11104_8_gram47_run0Rows.map Grid.ofRows
private theorem box11104_8_gram47_run0_eq : (box11104_8_gram46_left.bind (run row11104Orientation.signs 14 0x7562743275bab593b483726395433240b398936432646543a3414031)) = box11104_8_gram47_run0 := by decide +kernel

private theorem box11104_8_gram47_run : box11104_8_gram46_left.bind (run row11104Orientation.signs 14 0x7562743275bab593b483726395433240b398936432646543a3414031) = box11104_8_gram47_run0 :=
  box11104_8_gram47_run0_eq

private def box11104_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram47_run0 0 0 3 6 (126051044827959) false).map Grid.toRows)
private def box11104_8_gram47_left : Option (Grid 12) := box11104_8_gram47_leftRows.map Grid.ofRows
private theorem box11104_8_gram47_left_eq : splitChild? row11104Orientation.signs box11104_8_gram47_run0 0 0 3 6 (126051044827959) false = box11104_8_gram47_left := by decide +kernel

private def box11104_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram47_run0 0 0 3 6 (126051044827959) true).map Grid.toRows)
private def box11104_8_gram47_right : Option (Grid 12) := box11104_8_gram47_rightRows.map Grid.ofRows
private theorem box11104_8_gram47_right_eq : splitChild? row11104Orientation.signs box11104_8_gram47_run0 0 0 3 6 (126051044827959) true = box11104_8_gram47_right := by decide +kernel

private def box11104_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram47_left.bind (run row11104Orientation.signs 32 0x32b732b6b376b2a5b685b673b5736573756372638653a243b3625362b6326532321072b9b297b2a5a2543254657372639243213054ba72b975b8b2a5a25432548753b45354ba53b8b5737563b453653254ba53b8b5737563b263b45354ba75b853b8b493b673b5738753a24375bab397a397a376a6749364b573b273876375637463))).map Grid.toRows)
private def box11104_8_gram48_run0 : Option (Grid 12) := box11104_8_gram48_run0Rows.map Grid.ofRows
private theorem box11104_8_gram48_run0_eq : (box11104_8_gram47_left.bind (run row11104Orientation.signs 32 0x32b732b6b376b2a5b685b673b5736573756372638653a243b3625362b6326532321072b9b297b2a5a2543254657372639243213054ba72b975b8b2a5a25432548753b45354ba53b8b5737563b453653254ba53b8b5737563b263b45354ba75b853b8b493b673b5738753a24375bab397a397a376a6749364b573b273876375637463)) = box11104_8_gram48_run0 := by decide +kernel

private def box11104_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram48_run0.bind (run row11104Orientation.signs 32 0x32b732b6b376b2a5b685b673b5736573756372638653a243b3625362b6326532321072b9b297b2a5a2543254657372639243213054ba72b975b8b2a5a25432548753))).map Grid.toRows)
private def box11104_8_gram48_run32 : Option (Grid 12) := box11104_8_gram48_run32Rows.map Grid.ofRows
private theorem box11104_8_gram48_run32_eq : (box11104_8_gram48_run0.bind (run row11104Orientation.signs 32 0x32b732b6b376b2a5b685b673b5736573756372638653a243b3625362b6326532321072b9b297b2a5a2543254657372639243213054ba72b975b8b2a5a25432548753)) = box11104_8_gram48_run32 := by decide +kernel

private def box11104_8_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram48_run32.bind (run row11104Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box11104_8_gram48_run64 : Option (Grid 12) := box11104_8_gram48_run64Rows.map Grid.ofRows
private theorem box11104_8_gram48_run64_eq : (box11104_8_gram48_run32.bind (run row11104Orientation.signs 1 0x32b7)) = box11104_8_gram48_run64 := by decide +kernel

private theorem box11104_8_gram48_run : box11104_8_gram47_left.bind (run row11104Orientation.signs 65 0x32b732b6b376b2a5b685b673b5736573756372638653a243b3625362b6326532321072b9b297b2a5a2543254657372639243213054ba72b975b8b2a5a25432548753b45354ba53b8b5737563b453653254ba53b8b5737563b263b45354ba75b853b8b493b673b5738753a24375bab397a397a376a6749364b573b273876375637463) = box11104_8_gram48_run64 :=
  run_from_eq row11104Orientation.signs 32 33 0x32b732b6b376b2a5b685b673b5736573756372638653a243b3625362b6326532321072b9b297b2a5a2543254657372639243213054ba72b975b8b2a5a25432548753b45354ba53b8b5737563b453653254ba53b8b5737563b263b45354ba75b853b8b493b673b5738753a24375bab397a397a376a6749364b573b273876375637463 box11104_8_gram48_run0_eq (run_from_eq row11104Orientation.signs 32 1 0x32b732b6b376b2a5b685b673b5736573756372638653a243b3625362b6326532321072b9b297b2a5a2543254657372639243213054ba72b975b8b2a5a25432548753 box11104_8_gram48_run32_eq (box11104_8_gram48_run64_eq))

def box11104_8_gram48 : Tree 12 := .close 65 0x32b732b6b376b2a5b685b673b5736573756372638653a243b3625362b6326532321072b9b297b2a5a2543254657372639243213054ba72b975b8b2a5a25432548753b45354ba53b8b5737563b453653254ba53b8b5737563b263b45354ba75b853b8b493b673b5738753a24375bab397a397a376a6749364b573b273876375637463
private theorem box11104_8_gram48_checked : box11104_8_gram48.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box11104_8_gram48_run (by decide +kernel)

private def box11104_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram47_right.bind (run row11104Orientation.signs 17 0xb68565b3b673b5737563b6538653653275ba53b8b398b39793643264b57375636543))).map Grid.toRows)
private def box11104_8_gram49_run0 : Option (Grid 12) := box11104_8_gram49_run0Rows.map Grid.ofRows
private theorem box11104_8_gram49_run0_eq : (box11104_8_gram47_right.bind (run row11104Orientation.signs 17 0xb68565b3b673b5737563b6538653653275ba53b8b398b39793643264b57375636543)) = box11104_8_gram49_run0 := by decide +kernel

private theorem box11104_8_gram49_run : box11104_8_gram47_right.bind (run row11104Orientation.signs 17 0xb68565b3b673b5737563b6538653653275ba53b8b398b39793643264b57375636543) = box11104_8_gram49_run0 :=
  box11104_8_gram49_run0_eq

def box11104_8_gram49 : Tree 12 := .close 17 0xb68565b3b673b5737563b6538653653275ba53b8b398b39793643264b57375636543
private theorem box11104_8_gram49_checked : box11104_8_gram49.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram49_run (by decide +kernel)

def box11104_8_gram47 : Tree 12 := .split 14 0x7562743275bab593b483726395433240b398936432646543a3414031 3 6 (126051044827959) box11104_8_gram48 box11104_8_gram49
private theorem box11104_8_gram47_checked : box11104_8_gram47.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram47_run box11104_8_gram47_left_eq box11104_8_gram47_right_eq box11104_8_gram48_checked box11104_8_gram49_checked

private def box11104_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram46_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_8_gram50_run0 : Option (Grid 12) := box11104_8_gram50_run0Rows.map Grid.ofRows
private theorem box11104_8_gram50_run0_eq : (box11104_8_gram46_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_8_gram50_run0 := by decide +kernel

private theorem box11104_8_gram50_run : box11104_8_gram46_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_8_gram50_run0 :=
  box11104_8_gram50_run0_eq

def box11104_8_gram50 : Tree 12 := .close 3 0x432032644031
private theorem box11104_8_gram50_checked : box11104_8_gram50.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram50_run (by decide +kernel)

def box11104_8_gram46 : Tree 12 := .split 0 0x0 3 4 (43108726495397) box11104_8_gram47 box11104_8_gram50
private theorem box11104_8_gram46_checked : box11104_8_gram46.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram46_run box11104_8_gram46_left_eq box11104_8_gram46_right_eq box11104_8_gram47_checked box11104_8_gram50_checked

private def box11104_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram45_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_8_gram51_run0 : Option (Grid 12) := box11104_8_gram51_run0Rows.map Grid.ofRows
private theorem box11104_8_gram51_run0_eq : (box11104_8_gram45_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_8_gram51_run0 := by decide +kernel

private theorem box11104_8_gram51_run : box11104_8_gram45_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_8_gram51_run0 :=
  box11104_8_gram51_run0_eq

def box11104_8_gram51 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_8_gram51_checked : box11104_8_gram51.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram51_run (by decide +kernel)

def box11104_8_gram45 : Tree 12 := .split 1 0x3210 3 6 (139308699093772) box11104_8_gram46 box11104_8_gram51
private theorem box11104_8_gram45_checked : box11104_8_gram45.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram45_run box11104_8_gram45_left_eq box11104_8_gram45_right_eq box11104_8_gram46_checked box11104_8_gram51_checked

private def box11104_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram44_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_8_gram52_run0 : Option (Grid 12) := box11104_8_gram52_run0Rows.map Grid.ofRows
private theorem box11104_8_gram52_run0_eq : (box11104_8_gram44_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_8_gram52_run0 := by decide +kernel

private theorem box11104_8_gram52_run : box11104_8_gram44_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_8_gram52_run0 :=
  box11104_8_gram52_run0_eq

def box11104_8_gram52 : Tree 12 := .close 3 0x432032644031
private theorem box11104_8_gram52_checked : box11104_8_gram52.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram52_run (by decide +kernel)

def box11104_8_gram44 : Tree 12 := .split 2 0x84634362 3 4 (63986418592703) box11104_8_gram45 box11104_8_gram52
theorem box11104_8_gram44_checked : box11104_8_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_8_gram44_run box11104_8_gram44_left_eq box11104_8_gram44_right_eq box11104_8_gram45_checked box11104_8_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
