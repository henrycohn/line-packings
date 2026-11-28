module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_26_gram37_run : box30328_26_gram36_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram36_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram36_left

private def box30328_26_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram36_left 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram37_left : Option (Grid 12) := box30328_26_gram37_leftRows.map Grid.ofRows
private theorem box30328_26_gram37_left_eq : splitChild? row30328Orientation.signs box30328_26_gram36_left 0 0 5 7 (-188398786697939) false = box30328_26_gram37_left := by decide +kernel

private def box30328_26_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram36_left 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram37_right : Option (Grid 12) := box30328_26_gram37_rightRows.map Grid.ofRows
private theorem box30328_26_gram37_right_eq : splitChild? row30328Orientation.signs box30328_26_gram36_left 0 0 5 7 (-188398786697939) true = box30328_26_gram37_right := by decide +kernel

private def box30328_26_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram37_left.bind (run row30328Orientation.signs 6 0x327071a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram38_run0 : Option (Grid 12) := box30328_26_gram38_run0Rows.map Grid.ofRows
private theorem box30328_26_gram38_run0_eq : (box30328_26_gram37_left.bind (run row30328Orientation.signs 6 0x327071a572b5a1b5b2a5ba75)) = box30328_26_gram38_run0 := by decide +kernel

private theorem box30328_26_gram38_run : box30328_26_gram37_left.bind (run row30328Orientation.signs 6 0x327071a572b5a1b5b2a5ba75) = box30328_26_gram38_run0 :=
  box30328_26_gram38_run0_eq

private def box30328_26_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram38_run0 0 0 0 5 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram38_left : Option (Grid 12) := box30328_26_gram38_leftRows.map Grid.ofRows
private theorem box30328_26_gram38_left_eq : splitChild? row30328Orientation.signs box30328_26_gram38_run0 0 0 0 5 (106910469005980) false = box30328_26_gram38_left := by decide +kernel

private def box30328_26_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram38_run0 0 0 0 5 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram38_right : Option (Grid 12) := box30328_26_gram38_rightRows.map Grid.ofRows
private theorem box30328_26_gram38_right_eq : splitChild? row30328Orientation.signs box30328_26_gram38_run0 0 0 0 5 (106910469005980) true = box30328_26_gram38_right := by decide +kernel

private def box30328_26_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram38_left.bind (run row30328Orientation.signs 32 0xa372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a07120b073a372a072b3a032703120721072b571a5b073a372a072b052b271a0513270a120712072b5a072b271a0517210b3a772b571a5b271a370a120721071a5a172a072712072104251a0512150))).map Grid.toRows)
private def box30328_26_gram39_run0 : Option (Grid 12) := box30328_26_gram39_run0Rows.map Grid.ofRows
private theorem box30328_26_gram39_run0_eq : (box30328_26_gram38_left.bind (run row30328Orientation.signs 32 0xa372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a07120b073a372a072b3a032703120721072b571a5b073a372a072b052b271a0513270a120712072b5a072b271a0517210b3a772b571a5b271a370a120721071a5a172a072712072104251a0512150)) = box30328_26_gram39_run0 := by decide +kernel

private def box30328_26_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram39_run0.bind (run row30328Orientation.signs 20 0xa372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a07120b073a372a072b3a032703120))).map Grid.toRows)
private def box30328_26_gram39_run32 : Option (Grid 12) := box30328_26_gram39_run32Rows.map Grid.ofRows
private theorem box30328_26_gram39_run32_eq : (box30328_26_gram39_run0.bind (run row30328Orientation.signs 20 0xa372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a07120b073a372a072b3a032703120)) = box30328_26_gram39_run32 := by decide +kernel

private theorem box30328_26_gram39_run : box30328_26_gram38_left.bind (run row30328Orientation.signs 52 0xa372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a07120b073a372a072b3a032703120721072b571a5b073a372a072b052b271a0513270a120712072b5a072b271a0517210b3a772b571a5b271a370a120721071a5a172a072712072104251a0512150) = box30328_26_gram39_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0xa372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a07120b073a372a072b3a032703120721072b571a5b073a372a072b052b271a0513270a120712072b5a072b271a0517210b3a772b571a5b271a370a120721071a5a172a072712072104251a0512150 box30328_26_gram39_run0_eq (box30328_26_gram39_run32_eq)

private def box30328_26_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram39_run32 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram39_left : Option (Grid 12) := box30328_26_gram39_leftRows.map Grid.ofRows
private theorem box30328_26_gram39_left_eq : splitChild? row30328Orientation.signs box30328_26_gram39_run32 0 0 0 7 (84273847033508) false = box30328_26_gram39_left := by decide +kernel

private def box30328_26_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram39_run32 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram39_right : Option (Grid 12) := box30328_26_gram39_rightRows.map Grid.ofRows
private theorem box30328_26_gram39_right_eq : splitChild? row30328Orientation.signs box30328_26_gram39_run32 0 0 0 7 (84273847033508) true = box30328_26_gram39_right := by decide +kernel

private def box30328_26_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram39_left.bind (run row30328Orientation.signs 32 0x634164a963b843a2438286728732a632a43242714231748063b882b68073805343a243828672a37261728052873242714231403182b674838653a25382538732321063b843b882b68653a372637265b0b370532071203120b4107210321053b76072b271b0714031b3a0ba70317071207210))).map Grid.toRows)
private def box30328_26_gram40_run0 : Option (Grid 12) := box30328_26_gram40_run0Rows.map Grid.ofRows
private theorem box30328_26_gram40_run0_eq : (box30328_26_gram39_left.bind (run row30328Orientation.signs 32 0x634164a963b843a2438286728732a632a43242714231748063b882b68073805343a243828672a37261728052873242714231403182b674838653a25382538732321063b843b882b68653a372637265b0b370532071203120b4107210321053b76072b271b0714031b3a0ba70317071207210)) = box30328_26_gram40_run0 := by decide +kernel

private def box30328_26_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram40_run0.bind (run row30328Orientation.signs 25 0x634164a963b843a2438286728732a632a43242714231748063b882b68073805343a243828672a37261728052873242714231))).map Grid.toRows)
private def box30328_26_gram40_run32 : Option (Grid 12) := box30328_26_gram40_run32Rows.map Grid.ofRows
private theorem box30328_26_gram40_run32_eq : (box30328_26_gram40_run0.bind (run row30328Orientation.signs 25 0x634164a963b843a2438286728732a632a43242714231748063b882b68073805343a243828672a37261728052873242714231)) = box30328_26_gram40_run32 := by decide +kernel

private theorem box30328_26_gram40_run : box30328_26_gram39_left.bind (run row30328Orientation.signs 57 0x634164a963b843a2438286728732a632a43242714231748063b882b68073805343a243828672a37261728052873242714231403182b674838653a25382538732321063b843b882b68653a372637265b0b370532071203120b4107210321053b76072b271b0714031b3a0ba70317071207210) = box30328_26_gram40_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x634164a963b843a2438286728732a632a43242714231748063b882b68073805343a243828672a37261728052873242714231403182b674838653a25382538732321063b843b882b68653a372637265b0b370532071203120b4107210321053b76072b271b0714031b3a0ba70317071207210 box30328_26_gram40_run0_eq (box30328_26_gram40_run32_eq)

def box30328_26_gram40 : Tree 12 := .close 57 0x634164a963b843a2438286728732a632a43242714231748063b882b68073805343a243828672a37261728052873242714231403182b674838653a25382538732321063b843b882b68653a372637265b0b370532071203120b4107210321053b76072b271b0714031b3a0ba70317071207210
private theorem box30328_26_gram40_checked : box30328_26_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram39_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram40_run (by decide +kernel)

private def box30328_26_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram39_right.bind (run row30328Orientation.signs 3 0xb370b073b3a0))).map Grid.toRows)
private def box30328_26_gram41_run0 : Option (Grid 12) := box30328_26_gram41_run0Rows.map Grid.ofRows
private theorem box30328_26_gram41_run0_eq : (box30328_26_gram39_right.bind (run row30328Orientation.signs 3 0xb370b073b3a0)) = box30328_26_gram41_run0 := by decide +kernel

private theorem box30328_26_gram41_run : box30328_26_gram39_right.bind (run row30328Orientation.signs 3 0xb370b073b3a0) = box30328_26_gram41_run0 :=
  box30328_26_gram41_run0_eq

private def box30328_26_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram41_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram41_left : Option (Grid 12) := box30328_26_gram41_leftRows.map Grid.ofRows
private theorem box30328_26_gram41_left_eq : splitChild? row30328Orientation.signs box30328_26_gram41_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram41_left := by decide +kernel

private def box30328_26_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram41_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram41_right : Option (Grid 12) := box30328_26_gram41_rightRows.map Grid.ofRows
private theorem box30328_26_gram41_right_eq : splitChild? row30328Orientation.signs box30328_26_gram41_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram41_right := by decide +kernel

private def box30328_26_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram41_left.bind (run row30328Orientation.signs 32 0xa4324361423164a9426343a24382a632a432427164314231748064a963b88276748386534382617280528732a6326532a4324271423140317130312063b882b674838653a253825380538732653263b843b882b687a3a8538653a372637265b082305320321086ba8073a85387536572a3726072317031207210321053b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_26_gram42_run0 : Option (Grid 12) := box30328_26_gram42_run0Rows.map Grid.ofRows
private theorem box30328_26_gram42_run0_eq : (box30328_26_gram41_left.bind (run row30328Orientation.signs 32 0xa4324361423164a9426343a24382a632a432427164314231748064a963b88276748386534382617280528732a6326532a4324271423140317130312063b882b674838653a253825380538732653263b843b882b687a3a8538653a372637265b082305320321086ba8073a85387536572a3726072317031207210321053b731b7a8b572b571a5ba75)) = box30328_26_gram42_run0 := by decide +kernel

private def box30328_26_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram42_run0.bind (run row30328Orientation.signs 32 0xa4324361423164a9426343a24382a632a432427164314231748064a963b88276748386534382617280528732a6326532a4324271423140317130312063b882b674838653a2538253))).map Grid.toRows)
private def box30328_26_gram42_run32 : Option (Grid 12) := box30328_26_gram42_run32Rows.map Grid.ofRows
private theorem box30328_26_gram42_run32_eq : (box30328_26_gram42_run0.bind (run row30328Orientation.signs 32 0xa4324361423164a9426343a24382a632a432427164314231748064a963b88276748386534382617280528732a6326532a4324271423140317130312063b882b674838653a2538253)) = box30328_26_gram42_run32 := by decide +kernel

private def box30328_26_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram42_run32.bind (run row30328Orientation.signs 4 0xa4324361423164a9))).map Grid.toRows)
private def box30328_26_gram42_run64 : Option (Grid 12) := box30328_26_gram42_run64Rows.map Grid.ofRows
private theorem box30328_26_gram42_run64_eq : (box30328_26_gram42_run32.bind (run row30328Orientation.signs 4 0xa4324361423164a9)) = box30328_26_gram42_run64 := by decide +kernel

private theorem box30328_26_gram42_run : box30328_26_gram41_left.bind (run row30328Orientation.signs 68 0xa4324361423164a9426343a24382a632a432427164314231748064a963b88276748386534382617280528732a6326532a4324271423140317130312063b882b674838653a253825380538732653263b843b882b687a3a8538653a372637265b082305320321086ba8073a85387536572a3726072317031207210321053b731b7a8b572b571a5ba75) = box30328_26_gram42_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0xa4324361423164a9426343a24382a632a432427164314231748064a963b88276748386534382617280528732a6326532a4324271423140317130312063b882b674838653a253825380538732653263b843b882b687a3a8538653a372637265b082305320321086ba8073a85387536572a3726072317031207210321053b731b7a8b572b571a5ba75 box30328_26_gram42_run0_eq (run_from_eq row30328Orientation.signs 32 4 0xa4324361423164a9426343a24382a632a432427164314231748064a963b88276748386534382617280528732a6326532a4324271423140317130312063b882b674838653a2538253 box30328_26_gram42_run32_eq (box30328_26_gram42_run64_eq))

def box30328_26_gram42 : Tree 12 := .close 68 0xa4324361423164a9426343a24382a632a432427164314231748064a963b88276748386534382617280528732a6326532a4324271423140317130312063b882b674838653a253825380538732653263b843b882b687a3a8538653a372637265b082305320321086ba8073a85387536572a3726072317031207210321053b731b7a8b572b571a5ba75
private theorem box30328_26_gram42_checked : box30328_26_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram41_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram42_run (by decide +kernel)

private def box30328_26_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram41_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075))).map Grid.toRows)
private def box30328_26_gram43_run0 : Option (Grid 12) := box30328_26_gram43_run0Rows.map Grid.ofRows
private theorem box30328_26_gram43_run0_eq : (box30328_26_gram41_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075)) = box30328_26_gram43_run0 := by decide +kernel

private theorem box30328_26_gram43_run : box30328_26_gram41_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075) = box30328_26_gram43_run0 :=
  box30328_26_gram43_run0_eq

def box30328_26_gram43 : Tree 12 := .close 4 0xb0a5ba75b075a075
private theorem box30328_26_gram43_checked : box30328_26_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram43_run (by decide +kernel)

def box30328_26_gram41 : Tree 12 := .split 3 0xb370b073b3a0 5 7 (-198587027290023) box30328_26_gram42 box30328_26_gram43
private theorem box30328_26_gram41_checked : box30328_26_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram41_run box30328_26_gram41_left_eq box30328_26_gram41_right_eq box30328_26_gram42_checked box30328_26_gram43_checked

def box30328_26_gram39 : Tree 12 := .split 52 0xa372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a07120b073a372a072b3a032703120721072b571a5b073a372a072b052b271a0513270a120712072b5a072b271a0517210b3a772b571a5b271a370a120721071a5a172a072712072104251a0512150 0 7 (84273847033508) box30328_26_gram40 box30328_26_gram41
private theorem box30328_26_gram39_checked : box30328_26_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram38_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram39_run box30328_26_gram39_left_eq box30328_26_gram39_right_eq box30328_26_gram40_checked box30328_26_gram41_checked

private def box30328_26_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram38_right.bind (run row30328Orientation.signs 32 0xb073b3a072b5a372a072b052b271a0513270721072b571a5b0a5a172b2717120721072b571a5b271a1207120721072b571a5a072b271a1207120721072b571a5a172a072b271712072b5b271721071a5a120a0727120312072104251a0512150))).map Grid.toRows)
private def box30328_26_gram44_run0 : Option (Grid 12) := box30328_26_gram44_run0Rows.map Grid.ofRows
private theorem box30328_26_gram44_run0_eq : (box30328_26_gram38_right.bind (run row30328Orientation.signs 32 0xb073b3a072b5a372a072b052b271a0513270721072b571a5b0a5a172b2717120721072b571a5b271a1207120721072b571a5a072b271a1207120721072b571a5a172a072b271712072b5b271721071a5a120a0727120312072104251a0512150)) = box30328_26_gram44_run0 := by decide +kernel

private def box30328_26_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram44_run0.bind (run row30328Orientation.signs 16 0xb073b3a072b5a372a072b052b271a0513270721072b571a5b0a5a172b2717120))).map Grid.toRows)
private def box30328_26_gram44_run32 : Option (Grid 12) := box30328_26_gram44_run32Rows.map Grid.ofRows
private theorem box30328_26_gram44_run32_eq : (box30328_26_gram44_run0.bind (run row30328Orientation.signs 16 0xb073b3a072b5a372a072b052b271a0513270721072b571a5b0a5a172b2717120)) = box30328_26_gram44_run32 := by decide +kernel

private theorem box30328_26_gram44_run : box30328_26_gram38_right.bind (run row30328Orientation.signs 48 0xb073b3a072b5a372a072b052b271a0513270721072b571a5b0a5a172b2717120721072b571a5b271a1207120721072b571a5a072b271a1207120721072b571a5a172a072b271712072b5b271721071a5a120a0727120312072104251a0512150) = box30328_26_gram44_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0xb073b3a072b5a372a072b052b271a0513270721072b571a5b0a5a172b2717120721072b571a5b271a1207120721072b571a5a072b271a1207120721072b571a5a172a072b271712072b5b271721071a5a120a0727120312072104251a0512150 box30328_26_gram44_run0_eq (box30328_26_gram44_run32_eq)

private def box30328_26_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram44_run32 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram44_left : Option (Grid 12) := box30328_26_gram44_leftRows.map Grid.ofRows
private theorem box30328_26_gram44_left_eq : splitChild? row30328Orientation.signs box30328_26_gram44_run32 0 0 0 7 (84273847033508) false = box30328_26_gram44_left := by decide +kernel

private def box30328_26_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram44_run32 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram44_right : Option (Grid 12) := box30328_26_gram44_rightRows.map Grid.ofRows
private theorem box30328_26_gram44_right_eq : splitChild? row30328Orientation.signs box30328_26_gram44_run32 0 0 0 7 (84273847033508) true = box30328_26_gram44_right := by decide +kernel

private def box30328_26_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram44_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a9a43242717432427163b8748343824271423143b882b6748386728732b41043b882b6865382534031b41063b843b882b68653a37263726532403165b0b3705320321043b853b7a6b0b3a0ba703170b25031b7a37263726172a0726072b071b3a0ba70a370327071207210))).map Grid.toRows)
private def box30328_26_gram45_run0 : Option (Grid 12) := box30328_26_gram45_run0Rows.map Grid.ofRows
private theorem box30328_26_gram45_run0_eq : (box30328_26_gram44_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a9a43242717432427163b8748343824271423143b882b6748386728732b41043b882b6865382534031b41063b843b882b68653a37263726532403165b0b3705320321043b853b7a6b0b3a0ba703170b25031b7a37263726172a0726072b071b3a0ba70a370327071207210)) = box30328_26_gram45_run0 := by decide +kernel

private def box30328_26_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram45_run0.bind (run row30328Orientation.signs 26 0x42a342634361643164a9a43242717432427163b8748343824271423143b882b6748386728732b41043b882b6865382534031b410))).map Grid.toRows)
private def box30328_26_gram45_run32 : Option (Grid 12) := box30328_26_gram45_run32Rows.map Grid.ofRows
private theorem box30328_26_gram45_run32_eq : (box30328_26_gram45_run0.bind (run row30328Orientation.signs 26 0x42a342634361643164a9a43242717432427163b8748343824271423143b882b6748386728732b41043b882b6865382534031b410)) = box30328_26_gram45_run32 := by decide +kernel

private theorem box30328_26_gram45_run : box30328_26_gram44_left.bind (run row30328Orientation.signs 58 0x42a342634361643164a9a43242717432427163b8748343824271423143b882b6748386728732b41043b882b6865382534031b41063b843b882b68653a37263726532403165b0b3705320321043b853b7a6b0b3a0ba703170b25031b7a37263726172a0726072b071b3a0ba70a370327071207210) = box30328_26_gram45_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x42a342634361643164a9a43242717432427163b8748343824271423143b882b6748386728732b41043b882b6865382534031b41063b843b882b68653a37263726532403165b0b3705320321043b853b7a6b0b3a0ba703170b25031b7a37263726172a0726072b071b3a0ba70a370327071207210 box30328_26_gram45_run0_eq (box30328_26_gram45_run32_eq)

def box30328_26_gram45 : Tree 12 := .close 58 0x42a342634361643164a9a43242717432427163b8748343824271423143b882b6748386728732b41043b882b6865382534031b41063b843b882b68653a37263726532403165b0b3705320321043b853b7a6b0b3a0ba703170b25031b7a37263726172a0726072b071b3a0ba70a370327071207210
private theorem box30328_26_gram45_checked : box30328_26_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram44_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram45_run (by decide +kernel)

private def box30328_26_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram44_right.bind (run row30328Orientation.signs 2 0xb3a0a370))).map Grid.toRows)
private def box30328_26_gram46_run0 : Option (Grid 12) := box30328_26_gram46_run0Rows.map Grid.ofRows
private theorem box30328_26_gram46_run0_eq : (box30328_26_gram44_right.bind (run row30328Orientation.signs 2 0xb3a0a370)) = box30328_26_gram46_run0 := by decide +kernel

private theorem box30328_26_gram46_run : box30328_26_gram44_right.bind (run row30328Orientation.signs 2 0xb3a0a370) = box30328_26_gram46_run0 :=
  box30328_26_gram46_run0_eq

private def box30328_26_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram46_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram46_left : Option (Grid 12) := box30328_26_gram46_leftRows.map Grid.ofRows
private theorem box30328_26_gram46_left_eq : splitChild? row30328Orientation.signs box30328_26_gram46_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram46_left := by decide +kernel

private def box30328_26_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram46_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram46_right : Option (Grid 12) := box30328_26_gram46_rightRows.map Grid.ofRows
private theorem box30328_26_gram46_right_eq : splitChild? row30328Orientation.signs box30328_26_gram46_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram46_right := by decide +kernel

private def box30328_26_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram46_left.bind (run row30328Orientation.signs 16 0x8073875353b731b7b073b3a0a372a072b0717120321031b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_26_gram47_run0 : Option (Grid 12) := box30328_26_gram47_run0Rows.map Grid.ofRows
private theorem box30328_26_gram47_run0_eq : (box30328_26_gram46_left.bind (run row30328Orientation.signs 16 0x8073875353b731b7b073b3a0a372a072b0717120321031b7a8b572b571a5ba75)) = box30328_26_gram47_run0 := by decide +kernel

private theorem box30328_26_gram47_run : box30328_26_gram46_left.bind (run row30328Orientation.signs 16 0x8073875353b731b7b073b3a0a372a072b0717120321031b7a8b572b571a5ba75) = box30328_26_gram47_run0 :=
  box30328_26_gram47_run0_eq

private def box30328_26_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram47_run0 0 0 0 5 (112569624499098) false).map Grid.toRows)
private def box30328_26_gram47_left : Option (Grid 12) := box30328_26_gram47_leftRows.map Grid.ofRows
private theorem box30328_26_gram47_left_eq : splitChild? row30328Orientation.signs box30328_26_gram47_run0 0 0 0 5 (112569624499098) false = box30328_26_gram47_left := by decide +kernel

private def box30328_26_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram47_run0 0 0 0 5 (112569624499098) true).map Grid.toRows)
private def box30328_26_gram47_right : Option (Grid 12) := box30328_26_gram47_rightRows.map Grid.ofRows
private theorem box30328_26_gram47_right_eq : splitChild? row30328Orientation.signs box30328_26_gram47_run0 0 0 0 5 (112569624499098) true = box30328_26_gram47_right := by decide +kernel

private def box30328_26_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram47_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a342a4326432427143614231748064a963b8748372638653a25343a2a4824382a3728052a8328732a6326532a43242714231403163b843b882b674838653a2538253a37287326532b410721063b882b687a3a85386536532403165b07130532086ba43b8a853a253a37263726172607253107210321053b7b3703170b25071203120721032102150))).map Grid.toRows)
private def box30328_26_gram48_run0 : Option (Grid 12) := box30328_26_gram48_run0Rows.map Grid.ofRows
private theorem box30328_26_gram48_run0_eq : (box30328_26_gram47_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a342a4326432427143614231748064a963b8748372638653a25343a2a4824382a3728052a8328732a6326532a43242714231403163b843b882b674838653a2538253a37287326532b410721063b882b687a3a85386536532403165b07130532086ba43b8a853a253a37263726172607253107210321053b7b3703170b25071203120721032102150)) = box30328_26_gram48_run0 := by decide +kernel

private def box30328_26_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram48_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a342a4326432427143614231748064a963b8748372638653a25343a2a4824382a3728052a8328732a6326532a43242714231403163b843b882b674838653a2538253a37287326532))).map Grid.toRows)
private def box30328_26_gram48_run32 : Option (Grid 12) := box30328_26_gram48_run32Rows.map Grid.ofRows
private theorem box30328_26_gram48_run32_eq : (box30328_26_gram48_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a342a4326432427143614231748064a963b8748372638653a25343a2a4824382a3728052a8328732a6326532a43242714231403163b843b882b674838653a2538253a37287326532)) = box30328_26_gram48_run32 := by decide +kernel

private def box30328_26_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram48_run32.bind (run row30328Orientation.signs 8 0xa64343a2a672a372a342a43264324271))).map Grid.toRows)
private def box30328_26_gram48_run64 : Option (Grid 12) := box30328_26_gram48_run64Rows.map Grid.ofRows
private theorem box30328_26_gram48_run64_eq : (box30328_26_gram48_run32.bind (run row30328Orientation.signs 8 0xa64343a2a672a372a342a43264324271)) = box30328_26_gram48_run64 := by decide +kernel

private theorem box30328_26_gram48_run : box30328_26_gram47_left.bind (run row30328Orientation.signs 72 0xa64343a2a672a372a342a4326432427143614231748064a963b8748372638653a25343a2a4824382a3728052a8328732a6326532a43242714231403163b843b882b674838653a2538253a37287326532b410721063b882b687a3a85386536532403165b07130532086ba43b8a853a253a37263726172607253107210321053b7b3703170b25071203120721032102150) = box30328_26_gram48_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0xa64343a2a672a372a342a4326432427143614231748064a963b8748372638653a25343a2a4824382a3728052a8328732a6326532a43242714231403163b843b882b674838653a2538253a37287326532b410721063b882b687a3a85386536532403165b07130532086ba43b8a853a253a37263726172607253107210321053b7b3703170b25071203120721032102150 box30328_26_gram48_run0_eq (run_from_eq row30328Orientation.signs 32 8 0xa64343a2a672a372a342a4326432427143614231748064a963b8748372638653a25343a2a4824382a3728052a8328732a6326532a43242714231403163b843b882b674838653a2538253a37287326532 box30328_26_gram48_run32_eq (box30328_26_gram48_run64_eq))

def box30328_26_gram48 : Tree 12 := .close 72 0xa64343a2a672a372a342a4326432427143614231748064a963b8748372638653a25343a2a4824382a3728052a8328732a6326532a43242714231403163b843b882b674838653a2538253a37287326532b410721063b882b687a3a85386536532403165b07130532086ba43b8a853a253a37263726172607253107210321053b7b3703170b25071203120721032102150
private theorem box30328_26_gram48_checked : box30328_26_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram47_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram48_run (by decide +kernel)

private def box30328_26_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram47_right.bind (run row30328Orientation.signs 32 0xa432436164a94263a432643242714231748064a963b87483a482438286728052a8328732a632a4328032427163b882b67483867287324231403143b882b6865365b063b865a286baa853a2538253a372637282305320321061726072b37031707120312072102150))).map Grid.toRows)
private def box30328_26_gram49_run0 : Option (Grid 12) := box30328_26_gram49_run0Rows.map Grid.ofRows
private theorem box30328_26_gram49_run0_eq : (box30328_26_gram47_right.bind (run row30328Orientation.signs 32 0xa432436164a94263a432643242714231748064a963b87483a482438286728052a8328732a632a4328032427163b882b67483867287324231403143b882b6865365b063b865a286baa853a2538253a372637282305320321061726072b37031707120312072102150)) = box30328_26_gram49_run0 := by decide +kernel

private def box30328_26_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram49_run0.bind (run row30328Orientation.signs 20 0xa432436164a94263a432643242714231748064a963b87483a482438286728052a8328732a632a432))).map Grid.toRows)
private def box30328_26_gram49_run32 : Option (Grid 12) := box30328_26_gram49_run32Rows.map Grid.ofRows
private theorem box30328_26_gram49_run32_eq : (box30328_26_gram49_run0.bind (run row30328Orientation.signs 20 0xa432436164a94263a432643242714231748064a963b87483a482438286728052a8328732a632a432)) = box30328_26_gram49_run32 := by decide +kernel

private theorem box30328_26_gram49_run : box30328_26_gram47_right.bind (run row30328Orientation.signs 52 0xa432436164a94263a432643242714231748064a963b87483a482438286728052a8328732a632a4328032427163b882b67483867287324231403143b882b6865365b063b865a286baa853a2538253a372637282305320321061726072b37031707120312072102150) = box30328_26_gram49_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0xa432436164a94263a432643242714231748064a963b87483a482438286728052a8328732a632a4328032427163b882b67483867287324231403143b882b6865365b063b865a286baa853a2538253a372637282305320321061726072b37031707120312072102150 box30328_26_gram49_run0_eq (box30328_26_gram49_run32_eq)

def box30328_26_gram49 : Tree 12 := .close 52 0xa432436164a94263a432643242714231748064a963b87483a482438286728052a8328732a632a4328032427163b882b67483867287324231403143b882b6865365b063b865a286baa853a2538253a372637282305320321061726072b37031707120312072102150
private theorem box30328_26_gram49_checked : box30328_26_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram47_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram49_run (by decide +kernel)

def box30328_26_gram47 : Tree 12 := .split 16 0x8073875353b731b7b073b3a0a372a072b0717120321031b7a8b572b571a5ba75 0 5 (112569624499098) box30328_26_gram48 box30328_26_gram49
private theorem box30328_26_gram47_checked : box30328_26_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram46_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram47_run box30328_26_gram47_left_eq box30328_26_gram47_right_eq box30328_26_gram48_checked box30328_26_gram49_checked

private def box30328_26_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram46_right.bind (run row30328Orientation.signs 32 0xa4324271746143616431746064a97483a37261728732a6327632a43242714231403163b843b882b68653a253a372637265b0b3705320b4107410321053b7607274b1b0714031b3a031707120721031b7a0b7b0a772b571a5ba75))).map Grid.toRows)
private def box30328_26_gram50_run0 : Option (Grid 12) := box30328_26_gram50_run0Rows.map Grid.ofRows
private theorem box30328_26_gram50_run0_eq : (box30328_26_gram46_right.bind (run row30328Orientation.signs 32 0xa4324271746143616431746064a97483a37261728732a6327632a43242714231403163b843b882b68653a253a372637265b0b3705320b4107410321053b7607274b1b0714031b3a031707120721031b7a0b7b0a772b571a5ba75)) = box30328_26_gram50_run0 := by decide +kernel

private def box30328_26_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram50_run0.bind (run row30328Orientation.signs 13 0xa4324271746143616431746064a97483a37261728732a6327632))).map Grid.toRows)
private def box30328_26_gram50_run32 : Option (Grid 12) := box30328_26_gram50_run32Rows.map Grid.ofRows
private theorem box30328_26_gram50_run32_eq : (box30328_26_gram50_run0.bind (run row30328Orientation.signs 13 0xa4324271746143616431746064a97483a37261728732a6327632)) = box30328_26_gram50_run32 := by decide +kernel

private theorem box30328_26_gram50_run : box30328_26_gram46_right.bind (run row30328Orientation.signs 45 0xa4324271746143616431746064a97483a37261728732a6327632a43242714231403163b843b882b68653a253a372637265b0b3705320b4107410321053b7607274b1b0714031b3a031707120721031b7a0b7b0a772b571a5ba75) = box30328_26_gram50_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0xa4324271746143616431746064a97483a37261728732a6327632a43242714231403163b843b882b68653a253a372637265b0b3705320b4107410321053b7607274b1b0714031b3a031707120721031b7a0b7b0a772b571a5ba75 box30328_26_gram50_run0_eq (box30328_26_gram50_run32_eq)

def box30328_26_gram50 : Tree 12 := .close 45 0xa4324271746143616431746064a97483a37261728732a6327632a43242714231403163b843b882b68653a253a372637265b0b3705320b4107410321053b7607274b1b0714031b3a031707120721031b7a0b7b0a772b571a5ba75
private theorem box30328_26_gram50_checked : box30328_26_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram50_run (by decide +kernel)

def box30328_26_gram46 : Tree 12 := .split 2 0xb3a0a370 5 7 (-198587027290023) box30328_26_gram47 box30328_26_gram50
private theorem box30328_26_gram46_checked : box30328_26_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram44_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram46_run box30328_26_gram46_left_eq box30328_26_gram46_right_eq box30328_26_gram47_checked box30328_26_gram50_checked

def box30328_26_gram44 : Tree 12 := .split 48 0xb073b3a072b5a372a072b052b271a0513270721072b571a5b0a5a172b2717120721072b571a5b271a1207120721072b571a5a072b271a1207120721072b571a5a172a072b271712072b5b271721071a5a120a0727120312072104251a0512150 0 7 (84273847033508) box30328_26_gram45 box30328_26_gram46
private theorem box30328_26_gram44_checked : box30328_26_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram38_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram44_run box30328_26_gram44_left_eq box30328_26_gram44_right_eq box30328_26_gram45_checked box30328_26_gram46_checked

def box30328_26_gram38 : Tree 12 := .split 6 0x327071a572b5a1b5b2a5ba75 0 5 (106910469005980) box30328_26_gram39 box30328_26_gram44
private theorem box30328_26_gram38_checked : box30328_26_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram38_run box30328_26_gram38_left_eq box30328_26_gram38_right_eq box30328_26_gram39_checked box30328_26_gram44_checked

private def box30328_26_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram37_right.bind (run row30328Orientation.signs 32 0x76507620607565836372605265325320321063b853b78653637265b031705320b3107210321053b731b786b5b1a5a17565726072b07165b0b3a021707120721072b571a5a372a172a0726072b052b271b07132702170721072b571a5b271a051a1207210b0a771a5a072a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram51_run0 : Option (Grid 12) := box30328_26_gram51_run0Rows.map Grid.ofRows
private theorem box30328_26_gram51_run0_eq : (box30328_26_gram37_right.bind (run row30328Orientation.signs 32 0x76507620607565836372605265325320321063b853b78653637265b031705320b3107210321053b731b786b5b1a5a17565726072b07165b0b3a021707120721072b571a5a372a172a0726072b052b271b07132702170721072b571a5b271a051a1207210b0a771a5a072a0517120721072b5a1b5b2a571a5ba75)) = box30328_26_gram51_run0 := by decide +kernel

private def box30328_26_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram51_run0.bind (run row30328Orientation.signs 29 0x76507620607565836372605265325320321063b853b78653637265b031705320b3107210321053b731b786b5b1a5a17565726072b07165b0b3a0))).map Grid.toRows)
private def box30328_26_gram51_run32 : Option (Grid 12) := box30328_26_gram51_run32Rows.map Grid.ofRows
private theorem box30328_26_gram51_run32_eq : (box30328_26_gram51_run0.bind (run row30328Orientation.signs 29 0x76507620607565836372605265325320321063b853b78653637265b031705320b3107210321053b731b786b5b1a5a17565726072b07165b0b3a0)) = box30328_26_gram51_run32 := by decide +kernel

private theorem box30328_26_gram51_run : box30328_26_gram37_right.bind (run row30328Orientation.signs 61 0x76507620607565836372605265325320321063b853b78653637265b031705320b3107210321053b731b786b5b1a5a17565726072b07165b0b3a021707120721072b571a5a372a172a0726072b052b271b07132702170721072b571a5b271a051a1207210b0a771a5a072a0517120721072b5a1b5b2a571a5ba75) = box30328_26_gram51_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x76507620607565836372605265325320321063b853b78653637265b031705320b3107210321053b731b786b5b1a5a17565726072b07165b0b3a021707120721072b571a5a372a172a0726072b052b271b07132702170721072b571a5b271a051a1207210b0a771a5a072a0517120721072b5a1b5b2a571a5ba75 box30328_26_gram51_run0_eq (box30328_26_gram51_run32_eq)

def box30328_26_gram51 : Tree 12 := .close 61 0x76507620607565836372605265325320321063b853b78653637265b031705320b3107210321053b731b786b5b1a5a17565726072b07165b0b3a021707120721072b571a5a372a172a0726072b052b271b07132702170721072b571a5b271a051a1207210b0a771a5a072a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_26_gram51_checked : box30328_26_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram37_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram51_run (by decide +kernel)

def box30328_26_gram37 : Tree 12 := .split 0 0x0 5 7 (-188398786697939) box30328_26_gram38 box30328_26_gram51
theorem box30328_26_gram37_checked : box30328_26_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram36_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram37_run box30328_26_gram37_left_eq box30328_26_gram37_right_eq box30328_26_gram38_checked box30328_26_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
