module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram87_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_23_gram88_run0 : Option (Grid 12) := box30328_23_gram88_run0Rows.map Grid.ofRows
private theorem box30328_23_gram88_run0_eq : (box30328_23_gram87_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_23_gram88_run0 := by decide +kernel

private theorem box30328_23_gram88_run : box30328_23_gram87_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_23_gram88_run0 :=
  box30328_23_gram88_run0_eq

private def box30328_23_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram88_run0 0 0 0 5 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram88_left : Option (Grid 12) := box30328_23_gram88_leftRows.map Grid.ofRows
private theorem box30328_23_gram88_left_eq : splitChild? row30328Orientation.signs box30328_23_gram88_run0 0 0 0 5 (94359057447178) false = box30328_23_gram88_left := by decide +kernel

private def box30328_23_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram88_run0 0 0 0 5 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram88_right : Option (Grid 12) := box30328_23_gram88_rightRows.map Grid.ofRows
private theorem box30328_23_gram88_right_eq : splitChild? row30328Orientation.signs box30328_23_gram88_run0 0 0 0 5 (94359057447178) true = box30328_23_gram88_right := by decide +kernel

private def box30328_23_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram88_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_23_gram89_run0 : Option (Grid 12) := box30328_23_gram89_run0Rows.map Grid.ofRows
private theorem box30328_23_gram89_run0_eq : (box30328_23_gram88_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_23_gram89_run0 := by decide +kernel

private theorem box30328_23_gram89_run : box30328_23_gram88_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_23_gram89_run0 :=
  box30328_23_gram89_run0_eq

private def box30328_23_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram89_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram89_left : Option (Grid 12) := box30328_23_gram89_leftRows.map Grid.ofRows
private theorem box30328_23_gram89_left_eq : splitChild? row30328Orientation.signs box30328_23_gram89_run0 0 0 0 7 (139903880076989) false = box30328_23_gram89_left := by decide +kernel

private def box30328_23_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram89_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram89_right : Option (Grid 12) := box30328_23_gram89_rightRows.map Grid.ofRows
private theorem box30328_23_gram89_right_eq : splitChild? row30328Orientation.signs box30328_23_gram89_run0 0 0 0 7 (139903880076989) true = box30328_23_gram89_right := by decide +kernel

private theorem box30328_23_gram90_run : box30328_23_gram89_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram89_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram89_left

private def box30328_23_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram89_left 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram90_left : Option (Grid 12) := box30328_23_gram90_leftRows.map Grid.ofRows
private theorem box30328_23_gram90_left_eq : splitChild? row30328Orientation.signs box30328_23_gram89_left 0 0 5 7 (-187456383755066) false = box30328_23_gram90_left := by decide +kernel

private def box30328_23_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram89_left 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram90_right : Option (Grid 12) := box30328_23_gram90_rightRows.map Grid.ofRows
private theorem box30328_23_gram90_right_eq : splitChild? row30328Orientation.signs box30328_23_gram89_left 0 0 5 7 (-187456383755066) true = box30328_23_gram90_right := by decide +kernel

private def box30328_23_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram90_left.bind (run row30328Orientation.signs 32 0x706360727062726076306320607363b886b0b3a0637086508053b052605265b05320b21053b7b0736372b3a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram91_run0 : Option (Grid 12) := box30328_23_gram91_run0Rows.map Grid.ofRows
private theorem box30328_23_gram91_run0_eq : (box30328_23_gram90_left.bind (run row30328Orientation.signs 32 0x706360727062726076306320607363b886b0b3a0637086508053b052605265b05320b21053b7b0736372b3a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75)) = box30328_23_gram91_run0 := by decide +kernel

private def box30328_23_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram91_run0.bind (run row30328Orientation.signs 1 0x7063))).map Grid.toRows)
private def box30328_23_gram91_run32 : Option (Grid 12) := box30328_23_gram91_run32Rows.map Grid.ofRows
private theorem box30328_23_gram91_run32_eq : (box30328_23_gram91_run0.bind (run row30328Orientation.signs 1 0x7063)) = box30328_23_gram91_run32 := by decide +kernel

private theorem box30328_23_gram91_run : box30328_23_gram90_left.bind (run row30328Orientation.signs 33 0x706360727062726076306320607363b886b0b3a0637086508053b052605265b05320b21053b7b0736372b3a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75) = box30328_23_gram91_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x706360727062726076306320607363b886b0b3a0637086508053b052605265b05320b21053b7b0736372b3a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75 box30328_23_gram91_run0_eq (box30328_23_gram91_run32_eq)

def box30328_23_gram91 : Tree 12 := .close 33 0x706360727062726076306320607363b886b0b3a0637086508053b052605265b05320b21053b7b0736372b3a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75
private theorem box30328_23_gram91_checked : box30328_23_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram91_run (by decide +kernel)

private def box30328_23_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram90_right.bind (run row30328Orientation.signs 8 0xb3a7a372a0726072327072b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram92_run0 : Option (Grid 12) := box30328_23_gram92_run0Rows.map Grid.ofRows
private theorem box30328_23_gram92_run0_eq : (box30328_23_gram90_right.bind (run row30328Orientation.signs 8 0xb3a7a372a0726072327072b5b2a5ba75)) = box30328_23_gram92_run0 := by decide +kernel

private theorem box30328_23_gram92_run : box30328_23_gram90_right.bind (run row30328Orientation.signs 8 0xb3a7a372a0726072327072b5b2a5ba75) = box30328_23_gram92_run0 :=
  box30328_23_gram92_run0_eq

private def box30328_23_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram92_run0 0 0 0 5 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram92_left : Option (Grid 12) := box30328_23_gram92_leftRows.map Grid.ofRows
private theorem box30328_23_gram92_left_eq : splitChild? row30328Orientation.signs box30328_23_gram92_run0 0 0 0 5 (82972851789725) false = box30328_23_gram92_left := by decide +kernel

private def box30328_23_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram92_run0 0 0 0 5 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram92_right : Option (Grid 12) := box30328_23_gram92_rightRows.map Grid.ofRows
private theorem box30328_23_gram92_right_eq : splitChild? row30328Orientation.signs box30328_23_gram92_run0 0 0 0 5 (82972851789725) true = box30328_23_gram92_right := by decide +kernel

private def box30328_23_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram92_left.bind (run row30328Orientation.signs 6 0x805353b7b3a0b073b0525320))).map Grid.toRows)
private def box30328_23_gram93_run0 : Option (Grid 12) := box30328_23_gram93_run0Rows.map Grid.ofRows
private theorem box30328_23_gram93_run0_eq : (box30328_23_gram92_left.bind (run row30328Orientation.signs 6 0x805353b7b3a0b073b0525320)) = box30328_23_gram93_run0 := by decide +kernel

private theorem box30328_23_gram93_run : box30328_23_gram92_left.bind (run row30328Orientation.signs 6 0x805353b7b3a0b073b0525320) = box30328_23_gram93_run0 :=
  box30328_23_gram93_run0_eq

private def box30328_23_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram93_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram93_left : Option (Grid 12) := box30328_23_gram93_leftRows.map Grid.ofRows
private theorem box30328_23_gram93_left_eq : splitChild? row30328Orientation.signs box30328_23_gram93_run0 0 0 0 7 (128517674419536) false = box30328_23_gram93_left := by decide +kernel

private def box30328_23_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram93_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram93_right : Option (Grid 12) := box30328_23_gram93_rightRows.map Grid.ofRows
private theorem box30328_23_gram93_right_eq : splitChild? row30328Orientation.signs box30328_23_gram93_run0 0 0 0 7 (128517674419536) true = box30328_23_gram93_right := by decide +kernel

private def box30328_23_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram93_left.bind (run row30328Orientation.signs 10 0x50b770b5b0a5a075b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_23_gram94_run0 : Option (Grid 12) := box30328_23_gram94_run0Rows.map Grid.ofRows
private theorem box30328_23_gram94_run0_eq : (box30328_23_gram93_left.bind (run row30328Orientation.signs 10 0x50b770b5b0a5a075b073b3a2a372a07232707250)) = box30328_23_gram94_run0 := by decide +kernel

private theorem box30328_23_gram94_run : box30328_23_gram93_left.bind (run row30328Orientation.signs 10 0x50b770b5b0a5a075b073b3a2a372a07232707250) = box30328_23_gram94_run0 :=
  box30328_23_gram94_run0_eq

def box30328_23_gram94 : Tree 12 := .close 10 0x50b770b5b0a5a075b073b3a2a372a07232707250
private theorem box30328_23_gram94_checked : box30328_23_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram93_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram94_run (by decide +kernel)

private def box30328_23_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram93_right.bind (run row30328Orientation.signs 32 0x765076306530652063b860b853b780b6b0a5b073865380536572a0726072605265b0b3a072a06370532063b853b7b0a5b073a073b3a2a3726372a07260723270865072507230))).map Grid.toRows)
private def box30328_23_gram95_run0 : Option (Grid 12) := box30328_23_gram95_run0Rows.map Grid.ofRows
private theorem box30328_23_gram95_run0_eq : (box30328_23_gram93_right.bind (run row30328Orientation.signs 32 0x765076306530652063b860b853b780b6b0a5b073865380536572a0726072605265b0b3a072a06370532063b853b7b0a5b073a073b3a2a3726372a07260723270865072507230)) = box30328_23_gram95_run0 := by decide +kernel

private def box30328_23_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram95_run0.bind (run row30328Orientation.signs 3 0x765076306530))).map Grid.toRows)
private def box30328_23_gram95_run32 : Option (Grid 12) := box30328_23_gram95_run32Rows.map Grid.ofRows
private theorem box30328_23_gram95_run32_eq : (box30328_23_gram95_run0.bind (run row30328Orientation.signs 3 0x765076306530)) = box30328_23_gram95_run32 := by decide +kernel

private theorem box30328_23_gram95_run : box30328_23_gram93_right.bind (run row30328Orientation.signs 35 0x765076306530652063b860b853b780b6b0a5b073865380536572a0726072605265b0b3a072a06370532063b853b7b0a5b073a073b3a2a3726372a07260723270865072507230) = box30328_23_gram95_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x765076306530652063b860b853b780b6b0a5b073865380536572a0726072605265b0b3a072a06370532063b853b7b0a5b073a073b3a2a3726372a07260723270865072507230 box30328_23_gram95_run0_eq (box30328_23_gram95_run32_eq)

def box30328_23_gram95 : Tree 12 := .close 35 0x765076306530652063b860b853b780b6b0a5b073865380536572a0726072605265b0b3a072a06370532063b853b7b0a5b073a073b3a2a3726372a07260723270865072507230
private theorem box30328_23_gram95_checked : box30328_23_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram95_run (by decide +kernel)

def box30328_23_gram93 : Tree 12 := .split 6 0x805353b7b3a0b073b0525320 0 7 (128517674419536) box30328_23_gram94 box30328_23_gram95
private theorem box30328_23_gram93_checked : box30328_23_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram92_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram93_run box30328_23_gram93_left_eq box30328_23_gram93_right_eq box30328_23_gram94_checked box30328_23_gram95_checked

private def box30328_23_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram92_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_23_gram96_run0 : Option (Grid 12) := box30328_23_gram96_run0Rows.map Grid.ofRows
private theorem box30328_23_gram96_run0_eq : (box30328_23_gram92_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_23_gram96_run0 := by decide +kernel

private theorem box30328_23_gram96_run : box30328_23_gram92_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_23_gram96_run0 :=
  box30328_23_gram96_run0_eq

private def box30328_23_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram96_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram96_left : Option (Grid 12) := box30328_23_gram96_leftRows.map Grid.ofRows
private theorem box30328_23_gram96_left_eq : splitChild? row30328Orientation.signs box30328_23_gram96_run0 0 0 0 7 (128517674419536) false = box30328_23_gram96_left := by decide +kernel

private def box30328_23_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram96_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram96_right : Option (Grid 12) := box30328_23_gram96_rightRows.map Grid.ofRows
private theorem box30328_23_gram96_right_eq : splitChild? row30328Orientation.signs box30328_23_gram96_run0 0 0 0 7 (128517674419536) true = box30328_23_gram96_right := by decide +kernel

private def box30328_23_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram96_left.bind (run row30328Orientation.signs 32 0x7632725075305320321063b853b786536372b35265b0315053203120b2107210321063b853b731b771a5b073b3a08650a12071203120b073b3a26572a372a072607272a032707250))).map Grid.toRows)
private def box30328_23_gram97_run0 : Option (Grid 12) := box30328_23_gram97_run0Rows.map Grid.ofRows
private theorem box30328_23_gram97_run0_eq : (box30328_23_gram96_left.bind (run row30328Orientation.signs 32 0x7632725075305320321063b853b786536372b35265b0315053203120b2107210321063b853b731b771a5b073b3a08650a12071203120b073b3a26572a372a072607272a032707250)) = box30328_23_gram97_run0 := by decide +kernel

private def box30328_23_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram97_run0.bind (run row30328Orientation.signs 4 0x7632725075305320))).map Grid.toRows)
private def box30328_23_gram97_run32 : Option (Grid 12) := box30328_23_gram97_run32Rows.map Grid.ofRows
private theorem box30328_23_gram97_run32_eq : (box30328_23_gram97_run0.bind (run row30328Orientation.signs 4 0x7632725075305320)) = box30328_23_gram97_run32 := by decide +kernel

private theorem box30328_23_gram97_run : box30328_23_gram96_left.bind (run row30328Orientation.signs 36 0x7632725075305320321063b853b786536372b35265b0315053203120b2107210321063b853b731b771a5b073b3a08650a12071203120b073b3a26572a372a072607272a032707250) = box30328_23_gram97_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x7632725075305320321063b853b786536372b35265b0315053203120b2107210321063b853b731b771a5b073b3a08650a12071203120b073b3a26572a372a072607272a032707250 box30328_23_gram97_run0_eq (box30328_23_gram97_run32_eq)

def box30328_23_gram97 : Tree 12 := .close 36 0x7632725075305320321063b853b786536372b35265b0315053203120b2107210321063b853b731b771a5b073b3a08650a12071203120b073b3a26572a372a072607272a032707250
private theorem box30328_23_gram97_checked : box30328_23_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram96_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram97_run (by decide +kernel)

private def box30328_23_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram96_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658385638653637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b052b3a072a08650a12071203120b210b073a0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_23_gram98_run0 : Option (Grid 12) := box30328_23_gram98_run0Rows.map Grid.ofRows
private theorem box30328_23_gram98_run0_eq : (box30328_23_gram96_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658385638653637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b052b3a072a08650a12071203120b210b073a0738073b3a26572a372a0726072327072507230)) = box30328_23_gram98_run0 := by decide +kernel

private def box30328_23_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram98_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b265658385638653637276b165b0))).map Grid.toRows)
private def box30328_23_gram98_run32 : Option (Grid 12) := box30328_23_gram98_run32Rows.map Grid.ofRows
private theorem box30328_23_gram98_run32_eq : (box30328_23_gram98_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b265658385638653637276b165b0)) = box30328_23_gram98_run32 := by decide +kernel

private theorem box30328_23_gram98_run : box30328_23_gram96_right.bind (run row30328Orientation.signs 43 0x327676b572b56385b265658385638653637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b052b3a072a08650a12071203120b210b073a0738073b3a26572a372a0726072327072507230) = box30328_23_gram98_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x327676b572b56385b265658385638653637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b052b3a072a08650a12071203120b210b073a0738073b3a26572a372a0726072327072507230 box30328_23_gram98_run0_eq (box30328_23_gram98_run32_eq)

def box30328_23_gram98 : Tree 12 := .close 43 0x327676b572b56385b265658385638653637276b165b061b072a05320321063b853b731b771a5b0736172a07260726152b052b3a072a08650a12071203120b210b073a0738073b3a26572a372a0726072327072507230
private theorem box30328_23_gram98_checked : box30328_23_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram96_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram98_run (by decide +kernel)

def box30328_23_gram96 : Tree 12 := .split 2 0xb0522150 0 7 (128517674419536) box30328_23_gram97 box30328_23_gram98
private theorem box30328_23_gram96_checked : box30328_23_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram92_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram96_run box30328_23_gram96_left_eq box30328_23_gram96_right_eq box30328_23_gram97_checked box30328_23_gram98_checked

def box30328_23_gram92 : Tree 12 := .split 8 0xb3a7a372a0726072327072b5b2a5ba75 0 5 (82972851789725) box30328_23_gram93 box30328_23_gram96
private theorem box30328_23_gram92_checked : box30328_23_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram90_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram92_run box30328_23_gram92_left_eq box30328_23_gram92_right_eq box30328_23_gram93_checked box30328_23_gram96_checked

def box30328_23_gram90 : Tree 12 := .split 0 0x0 5 7 (-187456383755066) box30328_23_gram91 box30328_23_gram92
private theorem box30328_23_gram90_checked : box30328_23_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram89_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram90_run box30328_23_gram90_left_eq box30328_23_gram90_right_eq box30328_23_gram91_checked box30328_23_gram92_checked

private def box30328_23_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram89_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_23_gram99_run0 : Option (Grid 12) := box30328_23_gram99_run0Rows.map Grid.ofRows
private theorem box30328_23_gram99_run0_eq : (box30328_23_gram89_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230)) = box30328_23_gram99_run0 := by decide +kernel

private theorem box30328_23_gram99_run : box30328_23_gram89_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230) = box30328_23_gram99_run0 :=
  box30328_23_gram99_run0_eq

def box30328_23_gram99 : Tree 12 := .close 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230
private theorem box30328_23_gram99_checked : box30328_23_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram89_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram99_run (by decide +kernel)

def box30328_23_gram89 : Tree 12 := .split 1 0x2150 0 7 (139903880076989) box30328_23_gram90 box30328_23_gram99
private theorem box30328_23_gram89_checked : box30328_23_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram88_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram89_run box30328_23_gram89_left_eq box30328_23_gram89_right_eq box30328_23_gram90_checked box30328_23_gram99_checked

private def box30328_23_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram88_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_23_gram100_run0 : Option (Grid 12) := box30328_23_gram100_run0Rows.map Grid.ofRows
private theorem box30328_23_gram100_run0_eq : (box30328_23_gram88_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_23_gram100_run0 := by decide +kernel

private theorem box30328_23_gram100_run : box30328_23_gram88_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_23_gram100_run0 :=
  box30328_23_gram100_run0_eq

private def box30328_23_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram100_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram100_left : Option (Grid 12) := box30328_23_gram100_leftRows.map Grid.ofRows
private theorem box30328_23_gram100_left_eq : splitChild? row30328Orientation.signs box30328_23_gram100_run0 0 0 0 7 (139903880076989) false = box30328_23_gram100_left := by decide +kernel

private def box30328_23_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram100_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram100_right : Option (Grid 12) := box30328_23_gram100_rightRows.map Grid.ofRows
private theorem box30328_23_gram100_right_eq : splitChild? row30328Orientation.signs box30328_23_gram100_run0 0 0 0 7 (139903880076989) true = box30328_23_gram100_right := by decide +kernel

private def box30328_23_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram100_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_23_gram101_run0 : Option (Grid 12) := box30328_23_gram101_run0Rows.map Grid.ofRows
private theorem box30328_23_gram101_run0_eq : (box30328_23_gram100_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_23_gram101_run0 := by decide +kernel

private theorem box30328_23_gram101_run : box30328_23_gram100_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_23_gram101_run0 :=
  box30328_23_gram101_run0_eq

private def box30328_23_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram101_run0 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram101_left : Option (Grid 12) := box30328_23_gram101_leftRows.map Grid.ofRows
private theorem box30328_23_gram101_left_eq : splitChild? row30328Orientation.signs box30328_23_gram101_run0 0 0 5 7 (-187456383755066) false = box30328_23_gram101_left := by decide +kernel

private def box30328_23_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram101_run0 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram101_right : Option (Grid 12) := box30328_23_gram101_rightRows.map Grid.ofRows
private theorem box30328_23_gram101_right_eq : splitChild? row30328Orientation.signs box30328_23_gram101_run0 0 0 5 7 (-187456383755066) true = box30328_23_gram101_right := by decide +kernel

private def box30328_23_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram101_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b86073706386535372637076306520321063b831a560738653a3725372321063b831a58653a3725372a1b0b3a063708650321063b831a5a3725372a072605265b0a1b0327053b772b5b073b052b3a08650b210b073a3726052b3a032a06572a372a072b0523270b2a772b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_23_gram102_run0 : Option (Grid 12) := box30328_23_gram102_run0Rows.map Grid.ofRows
private theorem box30328_23_gram102_run0_eq : (box30328_23_gram101_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b86073706386535372637076306520321063b831a560738653a3725372321063b831a58653a3725372a1b0b3a063708650321063b831a5a3725372a072605265b0a1b0327053b772b5b073b052b3a08650b210b073a3726052b3a032a06572a372a072b0523270b2a772b5b2a5b0a5ba75)) = box30328_23_gram102_run0 := by decide +kernel

private def box30328_23_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram102_run0.bind (run row30328Orientation.signs 30 0x7063706263707260763063b86073706386535372637076306520321063b831a560738653a3725372321063b831a58653a3725372a1b0b3a063708650))).map Grid.toRows)
private def box30328_23_gram102_run32 : Option (Grid 12) := box30328_23_gram102_run32Rows.map Grid.ofRows
private theorem box30328_23_gram102_run32_eq : (box30328_23_gram102_run0.bind (run row30328Orientation.signs 30 0x7063706263707260763063b86073706386535372637076306520321063b831a560738653a3725372321063b831a58653a3725372a1b0b3a063708650)) = box30328_23_gram102_run32 := by decide +kernel

private theorem box30328_23_gram102_run : box30328_23_gram101_left.bind (run row30328Orientation.signs 62 0x7063706263707260763063b86073706386535372637076306520321063b831a560738653a3725372321063b831a58653a3725372a1b0b3a063708650321063b831a5a3725372a072605265b0a1b0327053b772b5b073b052b3a08650b210b073a3726052b3a032a06572a372a072b0523270b2a772b5b2a5b0a5ba75) = box30328_23_gram102_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x7063706263707260763063b86073706386535372637076306520321063b831a560738653a3725372321063b831a58653a3725372a1b0b3a063708650321063b831a5a3725372a072605265b0a1b0327053b772b5b073b052b3a08650b210b073a3726052b3a032a06572a372a072b0523270b2a772b5b2a5b0a5ba75 box30328_23_gram102_run0_eq (box30328_23_gram102_run32_eq)

def box30328_23_gram102 : Tree 12 := .close 62 0x7063706263707260763063b86073706386535372637076306520321063b831a560738653a3725372321063b831a58653a3725372a1b0b3a063708650321063b831a5a3725372a072605265b0a1b0327053b772b5b073b052b3a08650b210b073a3726052b3a032a06572a372a072b0523270b2a772b5b2a5b0a5ba75
private theorem box30328_23_gram102_checked : box30328_23_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram102_run (by decide +kernel)

private def box30328_23_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram101_right.bind (run row30328Orientation.signs 15 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram103_run0 : Option (Grid 12) := box30328_23_gram103_run0Rows.map Grid.ofRows
private theorem box30328_23_gram103_run0_eq : (box30328_23_gram101_right.bind (run row30328Orientation.signs 15 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5b2a5ba75)) = box30328_23_gram103_run0 := by decide +kernel

private theorem box30328_23_gram103_run : box30328_23_gram101_right.bind (run row30328Orientation.signs 15 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5b2a5ba75) = box30328_23_gram103_run0 :=
  box30328_23_gram103_run0_eq

private def box30328_23_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram103_run0 0 0 0 5 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram103_left : Option (Grid 12) := box30328_23_gram103_leftRows.map Grid.ofRows
private theorem box30328_23_gram103_left_eq : splitChild? row30328Orientation.signs box30328_23_gram103_run0 0 0 0 5 (105745263104631) false = box30328_23_gram103_left := by decide +kernel

private def box30328_23_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram103_run0 0 0 0 5 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram103_right : Option (Grid 12) := box30328_23_gram103_rightRows.map Grid.ofRows
private theorem box30328_23_gram103_right_eq : splitChild? row30328Orientation.signs box30328_23_gram103_run0 0 0 0 5 (105745263104631) true = box30328_23_gram103_right := by decide +kernel

private def box30328_23_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram103_left.bind (run row30328Orientation.signs 32 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b250b21072b571a5b073a372a072b052b3a0a12071203120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150))).map Grid.toRows)
private def box30328_23_gram104_run0 : Option (Grid 12) := box30328_23_gram104_run0Rows.map Grid.ofRows
private theorem box30328_23_gram104_run0_eq : (box30328_23_gram103_left.bind (run row30328Orientation.signs 32 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b250b21072b571a5b073a372a072b052b3a0a12071203120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150)) = box30328_23_gram104_run0 := by decide +kernel

private def box30328_23_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram104_run0.bind (run row30328Orientation.signs 32 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b250b21072b571a5b073a372a072b052b3a0a12071203120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5))).map Grid.toRows)
private def box30328_23_gram104_run32 : Option (Grid 12) := box30328_23_gram104_run32Rows.map Grid.ofRows
private theorem box30328_23_gram104_run32_eq : (box30328_23_gram104_run0.bind (run row30328Orientation.signs 32 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b250b21072b571a5b073a372a072b052b3a0a12071203120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5)) = box30328_23_gram104_run32 := by decide +kernel

private def box30328_23_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram104_run32.bind (run row30328Orientation.signs 32 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052))).map Grid.toRows)
private def box30328_23_gram104_run64 : Option (Grid 12) := box30328_23_gram104_run64Rows.map Grid.ofRows
private theorem box30328_23_gram104_run64_eq : (box30328_23_gram104_run32.bind (run row30328Orientation.signs 32 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052)) = box30328_23_gram104_run64 := by decide +kernel

private def box30328_23_gram104_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram104_run64.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_23_gram104_run96 : Option (Grid 12) := box30328_23_gram104_run96Rows.map Grid.ofRows
private theorem box30328_23_gram104_run96_eq : (box30328_23_gram104_run64.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_23_gram104_run96 := by decide +kernel

private theorem box30328_23_gram104_run : box30328_23_gram103_left.bind (run row30328Orientation.signs 97 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b250b21072b571a5b073a372a072b052b3a0a12071203120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150) = box30328_23_gram104_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b250b21072b571a5b073a372a072b052b3a0a12071203120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150 box30328_23_gram104_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b250b21072b571a5b073a372a072b052b3a0a12071203120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5 box30328_23_gram104_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052 box30328_23_gram104_run64_eq (box30328_23_gram104_run96_eq)))

private def box30328_23_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram104_run96 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram104_left : Option (Grid 12) := box30328_23_gram104_leftRows.map Grid.ofRows
private theorem box30328_23_gram104_left_eq : splitChild? row30328Orientation.signs box30328_23_gram104_run96 0 0 0 7 (128517674419536) false = box30328_23_gram104_left := by decide +kernel

private def box30328_23_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram104_run96 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram104_right : Option (Grid 12) := box30328_23_gram104_rightRows.map Grid.ofRows
private theorem box30328_23_gram104_right_eq : splitChild? row30328Orientation.signs box30328_23_gram104_run96 0 0 0 7 (128517674419536) true = box30328_23_gram104_right := by decide +kernel

private def box30328_23_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram104_left.bind (run row30328Orientation.signs 15 0x86536372763265325320321063b853b7865365b0b3706370315053203210))).map Grid.toRows)
private def box30328_23_gram105_run0 : Option (Grid 12) := box30328_23_gram105_run0Rows.map Grid.ofRows
private theorem box30328_23_gram105_run0_eq : (box30328_23_gram104_left.bind (run row30328Orientation.signs 15 0x86536372763265325320321063b853b7865365b0b3706370315053203210)) = box30328_23_gram105_run0 := by decide +kernel

private theorem box30328_23_gram105_run : box30328_23_gram104_left.bind (run row30328Orientation.signs 15 0x86536372763265325320321063b853b7865365b0b3706370315053203210) = box30328_23_gram105_run0 :=
  box30328_23_gram105_run0_eq

def box30328_23_gram105 : Tree 12 := .close 15 0x86536372763265325320321063b853b7865365b0b3706370315053203210
private theorem box30328_23_gram105_checked : box30328_23_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram104_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram105_run (by decide +kernel)

private def box30328_23_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram104_right.bind (run row30328Orientation.signs 19 0x763063b860b880b660b5b0656583b0738653805365726372607265b0b37072305320b3103210))).map Grid.toRows)
private def box30328_23_gram106_run0 : Option (Grid 12) := box30328_23_gram106_run0Rows.map Grid.ofRows
private theorem box30328_23_gram106_run0_eq : (box30328_23_gram104_right.bind (run row30328Orientation.signs 19 0x763063b860b880b660b5b0656583b0738653805365726372607265b0b37072305320b3103210)) = box30328_23_gram106_run0 := by decide +kernel

private theorem box30328_23_gram106_run : box30328_23_gram104_right.bind (run row30328Orientation.signs 19 0x763063b860b880b660b5b0656583b0738653805365726372607265b0b37072305320b3103210) = box30328_23_gram106_run0 :=
  box30328_23_gram106_run0_eq

def box30328_23_gram106 : Tree 12 := .close 19 0x763063b860b880b660b5b0656583b0738653805365726372607265b0b37072305320b3103210
private theorem box30328_23_gram106_checked : box30328_23_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram104_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram106_run (by decide +kernel)

def box30328_23_gram104 : Tree 12 := .split 97 0x63b853b772b531a5b073a372a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052b3a03270b250b21072b571a5b073a372a072b052b3a0a12071203120b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b0522150 0 7 (128517674419536) box30328_23_gram105 box30328_23_gram106
private theorem box30328_23_gram104_checked : box30328_23_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram103_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram104_run box30328_23_gram104_left_eq box30328_23_gram104_right_eq box30328_23_gram105_checked box30328_23_gram106_checked

private def box30328_23_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram103_right.bind (run row30328Orientation.signs 32 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a03120a372a072b052327072502150))).map Grid.toRows)
private def box30328_23_gram107_run0 : Option (Grid 12) := box30328_23_gram107_run0Rows.map Grid.ofRows
private theorem box30328_23_gram107_run0_eq : (box30328_23_gram103_right.bind (run row30328Orientation.signs 32 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a03120a372a072b052327072502150)) = box30328_23_gram107_run0 := by decide +kernel

private def box30328_23_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram107_run0.bind (run row30328Orientation.signs 32 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5))).map Grid.toRows)
private def box30328_23_gram107_run32 : Option (Grid 12) := box30328_23_gram107_run32Rows.map Grid.ofRows
private theorem box30328_23_gram107_run32_eq : (box30328_23_gram107_run0.bind (run row30328Orientation.signs 32 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5)) = box30328_23_gram107_run32 := by decide +kernel

private def box30328_23_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram107_run32.bind (run row30328Orientation.signs 18 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b210))).map Grid.toRows)
private def box30328_23_gram107_run64 : Option (Grid 12) := box30328_23_gram107_run64Rows.map Grid.ofRows
private theorem box30328_23_gram107_run64_eq : (box30328_23_gram107_run32.bind (run row30328Orientation.signs 18 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b210)) = box30328_23_gram107_run64 := by decide +kernel

private theorem box30328_23_gram107_run : box30328_23_gram103_right.bind (run row30328Orientation.signs 82 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a03120a372a072b052327072502150) = box30328_23_gram107_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a03120a372a072b052327072502150 box30328_23_gram107_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5 box30328_23_gram107_run32_eq (box30328_23_gram107_run64_eq))

private def box30328_23_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram107_run64 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram107_left : Option (Grid 12) := box30328_23_gram107_leftRows.map Grid.ofRows
private theorem box30328_23_gram107_left_eq : splitChild? row30328Orientation.signs box30328_23_gram107_run64 0 0 0 7 (128517674419536) false = box30328_23_gram107_left := by decide +kernel

private def box30328_23_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram107_run64 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram107_right : Option (Grid 12) := box30328_23_gram107_rightRows.map Grid.ofRows
private theorem box30328_23_gram107_right_eq : splitChild? row30328Orientation.signs box30328_23_gram107_run64 0 0 0 7 (128517674419536) true = box30328_23_gram107_right := by decide +kernel

private def box30328_23_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram107_left.bind (run row30328Orientation.signs 32 0x8653637253627632853265325320321063b882b672b565838653637265b08650b25031505320321063b853b731b772b5b0736072b370b310b21031b772b571a5b073a172b3a08650b2507120))).map Grid.toRows)
private def box30328_23_gram108_run0 : Option (Grid 12) := box30328_23_gram108_run0Rows.map Grid.ofRows
private theorem box30328_23_gram108_run0_eq : (box30328_23_gram107_left.bind (run row30328Orientation.signs 32 0x8653637253627632853265325320321063b882b672b565838653637265b08650b25031505320321063b853b731b772b5b0736072b370b310b21031b772b571a5b073a172b3a08650b2507120)) = box30328_23_gram108_run0 := by decide +kernel

private def box30328_23_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram108_run0.bind (run row30328Orientation.signs 6 0x865363725362763285326532))).map Grid.toRows)
private def box30328_23_gram108_run32 : Option (Grid 12) := box30328_23_gram108_run32Rows.map Grid.ofRows
private theorem box30328_23_gram108_run32_eq : (box30328_23_gram108_run0.bind (run row30328Orientation.signs 6 0x865363725362763285326532)) = box30328_23_gram108_run32 := by decide +kernel

private theorem box30328_23_gram108_run : box30328_23_gram107_left.bind (run row30328Orientation.signs 38 0x8653637253627632853265325320321063b882b672b565838653637265b08650b25031505320321063b853b731b772b5b0736072b370b310b21031b772b571a5b073a172b3a08650b2507120) = box30328_23_gram108_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x8653637253627632853265325320321063b882b672b565838653637265b08650b25031505320321063b853b731b772b5b0736072b370b310b21031b772b571a5b073a172b3a08650b2507120 box30328_23_gram108_run0_eq (box30328_23_gram108_run32_eq)

def box30328_23_gram108 : Tree 12 := .close 38 0x8653637253627632853265325320321063b882b672b565838653637265b08650b25031505320321063b853b731b772b5b0736072b370b310b21031b772b571a5b073a172b3a08650b2507120
private theorem box30328_23_gram108_checked : box30328_23_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram107_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram108_run (by decide +kernel)

private def box30328_23_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram107_right.bind (run row30328Orientation.signs 28 0x706363726052763263b886536572637265b0b3a032a08650532063b853b772b5b073a07380736572a372a0726072b3a032708650b2507230))).map Grid.toRows)
private def box30328_23_gram109_run0 : Option (Grid 12) := box30328_23_gram109_run0Rows.map Grid.ofRows
private theorem box30328_23_gram109_run0_eq : (box30328_23_gram107_right.bind (run row30328Orientation.signs 28 0x706363726052763263b886536572637265b0b3a032a08650532063b853b772b5b073a07380736572a372a0726072b3a032708650b2507230)) = box30328_23_gram109_run0 := by decide +kernel

private theorem box30328_23_gram109_run : box30328_23_gram107_right.bind (run row30328Orientation.signs 28 0x706363726052763263b886536572637265b0b3a032a08650532063b853b772b5b073a07380736572a372a0726072b3a032708650b2507230) = box30328_23_gram109_run0 :=
  box30328_23_gram109_run0_eq

def box30328_23_gram109 : Tree 12 := .close 28 0x706363726052763263b886536572637265b0b3a032a08650532063b853b772b5b073a07380736572a372a0726072b3a032708650b2507230
private theorem box30328_23_gram109_checked : box30328_23_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram107_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram109_run (by decide +kernel)

def box30328_23_gram107 : Tree 12 := .split 82 0x72b5b0736572a372a0726052b3a03270b250b21072b5b0736572a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b052b3a0b210b073b3a03120a372a072b052327072502150 0 7 (128517674419536) box30328_23_gram108 box30328_23_gram109
private theorem box30328_23_gram107_checked : box30328_23_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram103_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram107_run box30328_23_gram107_left_eq box30328_23_gram107_right_eq box30328_23_gram108_checked box30328_23_gram109_checked

def box30328_23_gram103 : Tree 12 := .split 15 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5b2a5ba75 0 5 (105745263104631) box30328_23_gram104 box30328_23_gram107
private theorem box30328_23_gram103_checked : box30328_23_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram103_run box30328_23_gram103_left_eq box30328_23_gram103_right_eq box30328_23_gram104_checked box30328_23_gram107_checked

def box30328_23_gram101 : Tree 12 := .split 2 0x63723270 5 7 (-187456383755066) box30328_23_gram102 box30328_23_gram103
private theorem box30328_23_gram101_checked : box30328_23_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram100_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram101_run box30328_23_gram101_left_eq box30328_23_gram101_right_eq box30328_23_gram102_checked box30328_23_gram103_checked

private def box30328_23_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram100_right.bind (run row30328Orientation.signs 32 0x80b6b08686758765b065b0838073607365727562506287b08730652063b880b672b56073b0528650b21063b880b6b07365a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_23_gram110_run0 : Option (Grid 12) := box30328_23_gram110_run0Rows.map Grid.ofRows
private theorem box30328_23_gram110_run0_eq : (box30328_23_gram100_right.bind (run row30328Orientation.signs 32 0x80b6b08686758765b065b0838073607365727562506287b08730652063b880b672b56073b0528650b21063b880b6b07365a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230)) = box30328_23_gram110_run0 := by decide +kernel

private def box30328_23_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram110_run0.bind (run row30328Orientation.signs 10 0x80b6b08686758765b065b0838073607365727562))).map Grid.toRows)
private def box30328_23_gram110_run32 : Option (Grid 12) := box30328_23_gram110_run32Rows.map Grid.ofRows
private theorem box30328_23_gram110_run32_eq : (box30328_23_gram110_run0.bind (run row30328Orientation.signs 10 0x80b6b08686758765b065b0838073607365727562)) = box30328_23_gram110_run32 := by decide +kernel

private theorem box30328_23_gram110_run : box30328_23_gram100_right.bind (run row30328Orientation.signs 42 0x80b6b08686758765b065b0838073607365727562506287b08730652063b880b672b56073b0528650b21063b880b6b07365a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230) = box30328_23_gram110_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x80b6b08686758765b065b0838073607365727562506287b08730652063b880b672b56073b0528650b21063b880b6b07365a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230 box30328_23_gram110_run0_eq (box30328_23_gram110_run32_eq)

def box30328_23_gram110 : Tree 12 := .close 42 0x80b6b08686758765b065b0838073607365727562506287b08730652063b880b672b56073b0528650b21063b880b6b07365a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230
private theorem box30328_23_gram110_checked : box30328_23_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram100_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram110_run (by decide +kernel)

def box30328_23_gram100 : Tree 12 := .split 2 0x31202150 0 7 (139903880076989) box30328_23_gram101 box30328_23_gram110
private theorem box30328_23_gram100_checked : box30328_23_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram100_run box30328_23_gram100_left_eq box30328_23_gram100_right_eq box30328_23_gram101_checked box30328_23_gram110_checked

def box30328_23_gram88 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (94359057447178) box30328_23_gram89 box30328_23_gram100
theorem box30328_23_gram88_checked : box30328_23_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram87_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram88_run box30328_23_gram88_left_eq box30328_23_gram88_right_eq box30328_23_gram89_checked box30328_23_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
