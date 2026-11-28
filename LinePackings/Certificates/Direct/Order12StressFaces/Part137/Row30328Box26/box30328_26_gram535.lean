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
private def box30328_26_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram175_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7))).map Grid.toRows)
private def box30328_26_gram535_run0 : Option (Grid 12) := box30328_26_gram535_run0Rows.map Grid.ofRows
private theorem box30328_26_gram535_run0_eq : (box30328_26_gram175_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7)) = box30328_26_gram535_run0 := by decide +kernel

private theorem box30328_26_gram535_run : box30328_26_gram175_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7) = box30328_26_gram535_run0 :=
  box30328_26_gram535_run0_eq

private def box30328_26_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram535_run0 0 0 0 5 (163502023937161) false).map Grid.toRows)
private def box30328_26_gram535_left : Option (Grid 12) := box30328_26_gram535_leftRows.map Grid.ofRows
private theorem box30328_26_gram535_left_eq : splitChild? row30328Orientation.signs box30328_26_gram535_run0 0 0 0 5 (163502023937161) false = box30328_26_gram535_left := by decide +kernel

private def box30328_26_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram535_run0 0 0 0 5 (163502023937161) true).map Grid.toRows)
private def box30328_26_gram535_right : Option (Grid 12) := box30328_26_gram535_rightRows.map Grid.ofRows
private theorem box30328_26_gram535_right_eq : splitChild? row30328Orientation.signs box30328_26_gram535_run0 0 0 0 5 (163502023937161) true = box30328_26_gram535_right := by decide +kernel

private def box30328_26_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram535_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_26_gram536_run0 : Option (Grid 12) := box30328_26_gram536_run0Rows.map Grid.ofRows
private theorem box30328_26_gram536_run0_eq : (box30328_26_gram535_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_26_gram536_run0 := by decide +kernel

private theorem box30328_26_gram536_run : box30328_26_gram535_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_26_gram536_run0 :=
  box30328_26_gram536_run0_eq

private def box30328_26_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram536_run0 0 0 0 7 (72955536047272) false).map Grid.toRows)
private def box30328_26_gram536_left : Option (Grid 12) := box30328_26_gram536_leftRows.map Grid.ofRows
private theorem box30328_26_gram536_left_eq : splitChild? row30328Orientation.signs box30328_26_gram536_run0 0 0 0 7 (72955536047272) false = box30328_26_gram536_left := by decide +kernel

private def box30328_26_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram536_run0 0 0 0 7 (72955536047272) true).map Grid.toRows)
private def box30328_26_gram536_right : Option (Grid 12) := box30328_26_gram536_rightRows.map Grid.ofRows
private theorem box30328_26_gram536_right_eq : splitChild? row30328Orientation.signs box30328_26_gram536_run0 0 0 0 7 (72955536047272) true = box30328_26_gram536_right := by decide +kernel

private def box30328_26_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram536_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_26_gram537_run0 : Option (Grid 12) := box30328_26_gram537_run0Rows.map Grid.ofRows
private theorem box30328_26_gram537_run0_eq : (box30328_26_gram536_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_26_gram537_run0 := by decide +kernel

private theorem box30328_26_gram537_run : box30328_26_gram536_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_26_gram537_run0 :=
  box30328_26_gram537_run0_eq

def box30328_26_gram537 : Tree 12 := .close 2 0x60756570
private theorem box30328_26_gram537_checked : box30328_26_gram537.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram536_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram537_run (by decide +kernel)

private def box30328_26_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram536_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_26_gram538_run0 : Option (Grid 12) := box30328_26_gram538_run0Rows.map Grid.ofRows
private theorem box30328_26_gram538_run0_eq : (box30328_26_gram536_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_26_gram538_run0 := by decide +kernel

private theorem box30328_26_gram538_run : box30328_26_gram536_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_26_gram538_run0 :=
  box30328_26_gram538_run0_eq

private def box30328_26_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram538_run0 0 0 5 7 (-89617450408747) false).map Grid.toRows)
private def box30328_26_gram538_left : Option (Grid 12) := box30328_26_gram538_leftRows.map Grid.ofRows
private theorem box30328_26_gram538_left_eq : splitChild? row30328Orientation.signs box30328_26_gram538_run0 0 0 5 7 (-89617450408747) false = box30328_26_gram538_left := by decide +kernel

private def box30328_26_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram538_run0 0 0 5 7 (-89617450408747) true).map Grid.toRows)
private def box30328_26_gram538_right : Option (Grid 12) := box30328_26_gram538_rightRows.map Grid.ofRows
private theorem box30328_26_gram538_right_eq : splitChild? row30328Orientation.signs box30328_26_gram538_run0 0 0 5 7 (-89617450408747) true = box30328_26_gram538_right := by decide +kernel

private def box30328_26_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram538_left.bind (run row30328Orientation.signs 9 0xa07272b5b052b2a672a68765a6b765b7ba75))).map Grid.toRows)
private def box30328_26_gram539_run0 : Option (Grid 12) := box30328_26_gram539_run0Rows.map Grid.ofRows
private theorem box30328_26_gram539_run0_eq : (box30328_26_gram538_left.bind (run row30328Orientation.signs 9 0xa07272b5b052b2a672a68765a6b765b7ba75)) = box30328_26_gram539_run0 := by decide +kernel

private theorem box30328_26_gram539_run : box30328_26_gram538_left.bind (run row30328Orientation.signs 9 0xa07272b5b052b2a672a68765a6b765b7ba75) = box30328_26_gram539_run0 :=
  box30328_26_gram539_run0_eq

private def box30328_26_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram539_run0 0 0 0 7 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram539_left : Option (Grid 12) := box30328_26_gram539_leftRows.map Grid.ofRows
private theorem box30328_26_gram539_left_eq : splitChild? row30328Orientation.signs box30328_26_gram539_run0 0 0 0 7 (95592158019744) false = box30328_26_gram539_left := by decide +kernel

private def box30328_26_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram539_run0 0 0 0 7 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram539_right : Option (Grid 12) := box30328_26_gram539_rightRows.map Grid.ofRows
private theorem box30328_26_gram539_right_eq : splitChild? row30328Orientation.signs box30328_26_gram539_run0 0 0 0 7 (95592158019744) true = box30328_26_gram539_right := by decide +kernel

private def box30328_26_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram539_left.bind (run row30328Orientation.signs 10 0xa76076505076a6b56075a0516570a120a0b76072))).map Grid.toRows)
private def box30328_26_gram540_run0 : Option (Grid 12) := box30328_26_gram540_run0Rows.map Grid.ofRows
private theorem box30328_26_gram540_run0_eq : (box30328_26_gram539_left.bind (run row30328Orientation.signs 10 0xa76076505076a6b56075a0516570a120a0b76072)) = box30328_26_gram540_run0 := by decide +kernel

private theorem box30328_26_gram540_run : box30328_26_gram539_left.bind (run row30328Orientation.signs 10 0xa76076505076a6b56075a0516570a120a0b76072) = box30328_26_gram540_run0 :=
  box30328_26_gram540_run0_eq

def box30328_26_gram540 : Tree 12 := .close 10 0xa76076505076a6b56075a0516570a120a0b76072
private theorem box30328_26_gram540_checked : box30328_26_gram540.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram539_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram540_run (by decide +kernel)

private def box30328_26_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram539_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_26_gram541_run0 : Option (Grid 12) := box30328_26_gram541_run0Rows.map Grid.ofRows
private theorem box30328_26_gram541_run0_eq : (box30328_26_gram539_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_26_gram541_run0 := by decide +kernel

private theorem box30328_26_gram541_run : box30328_26_gram539_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_26_gram541_run0 :=
  box30328_26_gram541_run0_eq

private def box30328_26_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram541_run0 0 0 0 5 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram541_left : Option (Grid 12) := box30328_26_gram541_leftRows.map Grid.ofRows
private theorem box30328_26_gram541_left_eq : splitChild? row30328Orientation.signs box30328_26_gram541_run0 0 0 0 5 (140865401964689) false = box30328_26_gram541_left := by decide +kernel

private def box30328_26_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram541_run0 0 0 0 5 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram541_right : Option (Grid 12) := box30328_26_gram541_rightRows.map Grid.ofRows
private theorem box30328_26_gram541_right_eq : splitChild? row30328Orientation.signs box30328_26_gram541_run0 0 0 0 5 (140865401964689) true = box30328_26_gram541_right := by decide +kernel

private def box30328_26_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram541_left.bind (run row30328Orientation.signs 8 0x75a0a0b7b0a5a051a120a0b7b0522150))).map Grid.toRows)
private def box30328_26_gram542_run0 : Option (Grid 12) := box30328_26_gram542_run0Rows.map Grid.ofRows
private theorem box30328_26_gram542_run0_eq : (box30328_26_gram541_left.bind (run row30328Orientation.signs 8 0x75a0a0b7b0a5a051a120a0b7b0522150)) = box30328_26_gram542_run0 := by decide +kernel

private theorem box30328_26_gram542_run : box30328_26_gram541_left.bind (run row30328Orientation.signs 8 0x75a0a0b7b0a5a051a120a0b7b0522150) = box30328_26_gram542_run0 :=
  box30328_26_gram542_run0_eq

def box30328_26_gram542 : Tree 12 := .close 8 0x75a0a0b7b0a5a051a120a0b7b0522150
private theorem box30328_26_gram542_checked : box30328_26_gram542.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram541_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram542_run (by decide +kernel)

private def box30328_26_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram541_right.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_26_gram543_run0 : Option (Grid 12) := box30328_26_gram543_run0Rows.map Grid.ofRows
private theorem box30328_26_gram543_run0_eq : (box30328_26_gram541_right.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_26_gram543_run0 := by decide +kernel

private theorem box30328_26_gram543_run : box30328_26_gram541_right.bind (run row30328Orientation.signs 2 0x60522150) = box30328_26_gram543_run0 :=
  box30328_26_gram543_run0_eq

private def box30328_26_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram543_run0 0 0 5 7 (-108443396777092) false).map Grid.toRows)
private def box30328_26_gram543_left : Option (Grid 12) := box30328_26_gram543_leftRows.map Grid.ofRows
private theorem box30328_26_gram543_left_eq : splitChild? row30328Orientation.signs box30328_26_gram543_run0 0 0 5 7 (-108443396777092) false = box30328_26_gram543_left := by decide +kernel

private def box30328_26_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram543_run0 0 0 5 7 (-108443396777092) true).map Grid.toRows)
private def box30328_26_gram543_right : Option (Grid 12) := box30328_26_gram543_rightRows.map Grid.ofRows
private theorem box30328_26_gram543_right_eq : splitChild? row30328Orientation.signs box30328_26_gram543_run0 0 0 5 7 (-108443396777092) true = box30328_26_gram543_right := by decide +kernel

private def box30328_26_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram543_left.bind (run row30328Orientation.signs 32 0x76535362635232a06570763063b8a3b76587b3878675876560a26572a6b072a087305320a0b753a7a2b58073a372b0528052a05182a032708230a120a8b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270))).map Grid.toRows)
private def box30328_26_gram544_run0 : Option (Grid 12) := box30328_26_gram544_run0Rows.map Grid.ofRows
private theorem box30328_26_gram544_run0_eq : (box30328_26_gram543_left.bind (run row30328Orientation.signs 32 0x76535362635232a06570763063b8a3b76587b3878675876560a26572a6b072a087305320a0b753a7a2b58073a372b0528052a05182a032708230a120a8b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270)) = box30328_26_gram544_run0 := by decide +kernel

private def box30328_26_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram544_run0.bind (run row30328Orientation.signs 10 0x76535362635232a06570763063b8a3b76587b387))).map Grid.toRows)
private def box30328_26_gram544_run32 : Option (Grid 12) := box30328_26_gram544_run32Rows.map Grid.ofRows
private theorem box30328_26_gram544_run32_eq : (box30328_26_gram544_run0.bind (run row30328Orientation.signs 10 0x76535362635232a06570763063b8a3b76587b387)) = box30328_26_gram544_run32 := by decide +kernel

private theorem box30328_26_gram544_run : box30328_26_gram543_left.bind (run row30328Orientation.signs 42 0x76535362635232a06570763063b8a3b76587b3878675876560a26572a6b072a087305320a0b753a7a2b58073a372b0528052a05182a032708230a120a8b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270) = box30328_26_gram544_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x76535362635232a06570763063b8a3b76587b3878675876560a26572a6b072a087305320a0b753a7a2b58073a372b0528052a05182a032708230a120a8b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270 box30328_26_gram544_run0_eq (box30328_26_gram544_run32_eq)

def box30328_26_gram544 : Tree 12 := .close 42 0x76535362635232a06570763063b8a3b76587b3878675876560a26572a6b072a087305320a0b753a7a2b58073a372b0528052a05182a032708230a120a8b7a0b7b3a782b6b2a6a2b572b5ba7586758765b0523270
private theorem box30328_26_gram544_checked : box30328_26_gram544.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram543_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram544_run (by decide +kernel)

private def box30328_26_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram543_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570))).map Grid.toRows)
private def box30328_26_gram545_run0 : Option (Grid 12) := box30328_26_gram545_run0Rows.map Grid.ofRows
private theorem box30328_26_gram545_run0_eq : (box30328_26_gram543_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570)) = box30328_26_gram545_run0 := by decide +kernel

private theorem box30328_26_gram545_run : box30328_26_gram543_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570) = box30328_26_gram545_run0 :=
  box30328_26_gram545_run0_eq

def box30328_26_gram545 : Tree 12 := .close 3 0xb5a6ba756570
private theorem box30328_26_gram545_checked : box30328_26_gram545.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram543_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram545_run (by decide +kernel)

def box30328_26_gram543 : Tree 12 := .split 2 0x60522150 5 7 (-108443396777092) box30328_26_gram544 box30328_26_gram545
private theorem box30328_26_gram543_checked : box30328_26_gram543.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram541_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram543_run box30328_26_gram543_left_eq box30328_26_gram543_right_eq box30328_26_gram544_checked box30328_26_gram545_checked

def box30328_26_gram541 : Tree 12 := .split 1 0x8073 0 5 (140865401964689) box30328_26_gram542 box30328_26_gram543
private theorem box30328_26_gram541_checked : box30328_26_gram541.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram539_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram541_run box30328_26_gram541_left_eq box30328_26_gram541_right_eq box30328_26_gram542_checked box30328_26_gram543_checked

def box30328_26_gram539 : Tree 12 := .split 9 0xa07272b5b052b2a672a68765a6b765b7ba75 0 7 (95592158019744) box30328_26_gram540 box30328_26_gram541
private theorem box30328_26_gram539_checked : box30328_26_gram539.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram538_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram539_run box30328_26_gram539_left_eq box30328_26_gram539_right_eq box30328_26_gram540_checked box30328_26_gram541_checked

private def box30328_26_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram538_right.bind (run row30328Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box30328_26_gram546_run0 : Option (Grid 12) := box30328_26_gram546_run0Rows.map Grid.ofRows
private theorem box30328_26_gram546_run0_eq : (box30328_26_gram538_right.bind (run row30328Orientation.signs 3 0x607560526570)) = box30328_26_gram546_run0 := by decide +kernel

private theorem box30328_26_gram546_run : box30328_26_gram538_right.bind (run row30328Orientation.signs 3 0x607560526570) = box30328_26_gram546_run0 :=
  box30328_26_gram546_run0_eq

def box30328_26_gram546 : Tree 12 := .close 3 0x607560526570
private theorem box30328_26_gram546_checked : box30328_26_gram546.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram538_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram546_run (by decide +kernel)

def box30328_26_gram538 : Tree 12 := .split 1 0xa073 5 7 (-89617450408747) box30328_26_gram539 box30328_26_gram546
private theorem box30328_26_gram538_checked : box30328_26_gram538.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram536_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram538_run box30328_26_gram538_left_eq box30328_26_gram538_right_eq box30328_26_gram539_checked box30328_26_gram546_checked

def box30328_26_gram536 : Tree 12 := .split 2 0x60522150 0 7 (72955536047272) box30328_26_gram537 box30328_26_gram538
private theorem box30328_26_gram536_checked : box30328_26_gram536.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram535_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram536_run box30328_26_gram536_left_eq box30328_26_gram536_right_eq box30328_26_gram537_checked box30328_26_gram538_checked

private def box30328_26_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram535_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_26_gram547_run0 : Option (Grid 12) := box30328_26_gram547_run0Rows.map Grid.ofRows
private theorem box30328_26_gram547_run0_eq : (box30328_26_gram535_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_26_gram547_run0 := by decide +kernel

private theorem box30328_26_gram547_run : box30328_26_gram535_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_26_gram547_run0 :=
  box30328_26_gram547_run0_eq

private def box30328_26_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram547_run0 0 0 0 7 (72955536047272) false).map Grid.toRows)
private def box30328_26_gram547_left : Option (Grid 12) := box30328_26_gram547_leftRows.map Grid.ofRows
private theorem box30328_26_gram547_left_eq : splitChild? row30328Orientation.signs box30328_26_gram547_run0 0 0 0 7 (72955536047272) false = box30328_26_gram547_left := by decide +kernel

private def box30328_26_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram547_run0 0 0 0 7 (72955536047272) true).map Grid.toRows)
private def box30328_26_gram547_right : Option (Grid 12) := box30328_26_gram547_rightRows.map Grid.ofRows
private theorem box30328_26_gram547_right_eq : splitChild? row30328Orientation.signs box30328_26_gram547_run0 0 0 0 7 (72955536047272) true = box30328_26_gram547_right := by decide +kernel

private theorem box30328_26_gram548_run : box30328_26_gram547_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram547_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram547_left

private def box30328_26_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram547_left 0 0 5 7 (-89617450408747) false).map Grid.toRows)
private def box30328_26_gram548_left : Option (Grid 12) := box30328_26_gram548_leftRows.map Grid.ofRows
private theorem box30328_26_gram548_left_eq : splitChild? row30328Orientation.signs box30328_26_gram547_left 0 0 5 7 (-89617450408747) false = box30328_26_gram548_left := by decide +kernel

private def box30328_26_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram547_left 0 0 5 7 (-89617450408747) true).map Grid.toRows)
private def box30328_26_gram548_right : Option (Grid 12) := box30328_26_gram548_rightRows.map Grid.ofRows
private theorem box30328_26_gram548_right_eq : splitChild? row30328Orientation.signs box30328_26_gram547_left 0 0 5 7 (-89617450408747) true = box30328_26_gram548_right := by decide +kernel

private def box30328_26_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram548_left.bind (run row30328Orientation.signs 6 0x72b5605265b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_26_gram549_run0 : Option (Grid 12) := box30328_26_gram549_run0Rows.map Grid.ofRows
private theorem box30328_26_gram549_run0_eq : (box30328_26_gram548_left.bind (run row30328Orientation.signs 6 0x72b5605265b7b2a6a6b5ba75)) = box30328_26_gram549_run0 := by decide +kernel

private theorem box30328_26_gram549_run : box30328_26_gram548_left.bind (run row30328Orientation.signs 6 0x72b5605265b7b2a6a6b5ba75) = box30328_26_gram549_run0 :=
  box30328_26_gram549_run0_eq

private def box30328_26_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram549_run0 0 0 0 5 (186138645909633) false).map Grid.toRows)
private def box30328_26_gram549_left : Option (Grid 12) := box30328_26_gram549_leftRows.map Grid.ofRows
private theorem box30328_26_gram549_left_eq : splitChild? row30328Orientation.signs box30328_26_gram549_run0 0 0 0 5 (186138645909633) false = box30328_26_gram549_left := by decide +kernel

private def box30328_26_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram549_run0 0 0 0 5 (186138645909633) true).map Grid.toRows)
private def box30328_26_gram549_right : Option (Grid 12) := box30328_26_gram549_rightRows.map Grid.ofRows
private theorem box30328_26_gram549_right_eq : splitChild? row30328Orientation.signs box30328_26_gram549_run0 0 0 0 5 (186138645909633) true = box30328_26_gram549_right := by decide +kernel

private def box30328_26_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram549_left.bind (run row30328Orientation.signs 12 0xa1656570617075607650652071a5a1656152605265702150))).map Grid.toRows)
private def box30328_26_gram550_run0 : Option (Grid 12) := box30328_26_gram550_run0Rows.map Grid.ofRows
private theorem box30328_26_gram550_run0_eq : (box30328_26_gram549_left.bind (run row30328Orientation.signs 12 0xa1656570617075607650652071a5a1656152605265702150)) = box30328_26_gram550_run0 := by decide +kernel

private theorem box30328_26_gram550_run : box30328_26_gram549_left.bind (run row30328Orientation.signs 12 0xa1656570617075607650652071a5a1656152605265702150) = box30328_26_gram550_run0 :=
  box30328_26_gram550_run0_eq

def box30328_26_gram550 : Tree 12 := .close 12 0xa1656570617075607650652071a5a1656152605265702150
private theorem box30328_26_gram550_checked : box30328_26_gram550.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram549_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram550_run (by decide +kernel)

private def box30328_26_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram549_right.bind (run row30328Orientation.signs 4 0x612071a5a1522150))).map Grid.toRows)
private def box30328_26_gram551_run0 : Option (Grid 12) := box30328_26_gram551_run0Rows.map Grid.ofRows
private theorem box30328_26_gram551_run0_eq : (box30328_26_gram549_right.bind (run row30328Orientation.signs 4 0x612071a5a1522150)) = box30328_26_gram551_run0 := by decide +kernel

private theorem box30328_26_gram551_run : box30328_26_gram549_right.bind (run row30328Orientation.signs 4 0x612071a5a1522150) = box30328_26_gram551_run0 :=
  box30328_26_gram551_run0_eq

private def box30328_26_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram551_run0 0 0 0 7 (50318914074800) false).map Grid.toRows)
private def box30328_26_gram551_left : Option (Grid 12) := box30328_26_gram551_leftRows.map Grid.ofRows
private theorem box30328_26_gram551_left_eq : splitChild? row30328Orientation.signs box30328_26_gram551_run0 0 0 0 7 (50318914074800) false = box30328_26_gram551_left := by decide +kernel

private def box30328_26_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram551_run0 0 0 0 7 (50318914074800) true).map Grid.toRows)
private def box30328_26_gram551_right : Option (Grid 12) := box30328_26_gram551_rightRows.map Grid.ofRows
private theorem box30328_26_gram551_right_eq : splitChild? row30328Orientation.signs box30328_26_gram551_run0 0 0 0 7 (50318914074800) true = box30328_26_gram551_right := by decide +kernel

private def box30328_26_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram551_left.bind (run row30328Orientation.signs 11 0x217072507150215072a671a5a1655062657061707120))).map Grid.toRows)
private def box30328_26_gram552_run0 : Option (Grid 12) := box30328_26_gram552_run0Rows.map Grid.ofRows
private theorem box30328_26_gram552_run0_eq : (box30328_26_gram551_left.bind (run row30328Orientation.signs 11 0x217072507150215072a671a5a1655062657061707120)) = box30328_26_gram552_run0 := by decide +kernel

private theorem box30328_26_gram552_run : box30328_26_gram551_left.bind (run row30328Orientation.signs 11 0x217072507150215072a671a5a1655062657061707120) = box30328_26_gram552_run0 :=
  box30328_26_gram552_run0_eq

def box30328_26_gram552 : Tree 12 := .close 11 0x217072507150215072a671a5a1655062657061707120
private theorem box30328_26_gram552_checked : box30328_26_gram552.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram551_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram552_run (by decide +kernel)

private theorem box30328_26_gram553_run : box30328_26_gram551_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram551_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram551_right

private def box30328_26_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram551_right 0 0 5 7 (-108443396777092) false).map Grid.toRows)
private def box30328_26_gram553_left : Option (Grid 12) := box30328_26_gram553_leftRows.map Grid.ofRows
private theorem box30328_26_gram553_left_eq : splitChild? row30328Orientation.signs box30328_26_gram551_right 0 0 5 7 (-108443396777092) false = box30328_26_gram553_left := by decide +kernel

private def box30328_26_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram551_right 0 0 5 7 (-108443396777092) true).map Grid.toRows)
private def box30328_26_gram553_right : Option (Grid 12) := box30328_26_gram553_rightRows.map Grid.ofRows
private theorem box30328_26_gram553_right_eq : splitChild? row30328Orientation.signs box30328_26_gram551_right 0 0 5 7 (-108443396777092) true = box30328_26_gram553_right := by decide +kernel

private def box30328_26_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram553_left.bind (run row30328Orientation.signs 10 0xb1a571a5a15272a6a2b572b565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_26_gram554_run0 : Option (Grid 12) := box30328_26_gram554_run0Rows.map Grid.ofRows
private theorem box30328_26_gram554_run0_eq : (box30328_26_gram553_left.bind (run row30328Orientation.signs 10 0xb1a571a5a15272a6a2b572b565b7b3a7b2a6ba75)) = box30328_26_gram554_run0 := by decide +kernel

private theorem box30328_26_gram554_run : box30328_26_gram553_left.bind (run row30328Orientation.signs 10 0xb1a571a5a15272a6a2b572b565b7b3a7b2a6ba75) = box30328_26_gram554_run0 :=
  box30328_26_gram554_run0_eq

private def box30328_26_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram554_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
private def box30328_26_gram554_left : Option (Grid 12) := box30328_26_gram554_leftRows.map Grid.ofRows
private theorem box30328_26_gram554_left_eq : splitChild? row30328Orientation.signs box30328_26_gram554_run0 0 0 0 5 (197456956895869) false = box30328_26_gram554_left := by decide +kernel

private def box30328_26_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram554_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
private def box30328_26_gram554_right : Option (Grid 12) := box30328_26_gram554_rightRows.map Grid.ofRows
private theorem box30328_26_gram554_right_eq : splitChild? row30328Orientation.signs box30328_26_gram554_run0 0 0 0 5 (197456956895869) true = box30328_26_gram554_right := by decide +kernel

private def box30328_26_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram554_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_26_gram555_run0 : Option (Grid 12) := box30328_26_gram555_run0Rows.map Grid.ofRows
private theorem box30328_26_gram555_run0_eq : (box30328_26_gram554_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_26_gram555_run0 := by decide +kernel

private theorem box30328_26_gram555_run : box30328_26_gram554_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_26_gram555_run0 :=
  box30328_26_gram555_run0_eq

def box30328_26_gram555 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_26_gram555_checked : box30328_26_gram555.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram554_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram555_run (by decide +kernel)

private def box30328_26_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram554_right.bind (run row30328Orientation.signs 32 0xa8b782b68675b275a1758765807365726372a072607271b072a0b071a051a175876571b06572a072b052b27572a0a051a175a07271b0b052b071b27572a0a051a175a072b0523270712072102150))).map Grid.toRows)
private def box30328_26_gram556_run0 : Option (Grid 12) := box30328_26_gram556_run0Rows.map Grid.ofRows
private theorem box30328_26_gram556_run0_eq : (box30328_26_gram554_right.bind (run row30328Orientation.signs 32 0xa8b782b68675b275a1758765807365726372a072607271b072a0b071a051a175876571b06572a072b052b27572a0a051a175a07271b0b052b071b27572a0a051a175a072b0523270712072102150)) = box30328_26_gram556_run0 := by decide +kernel

private def box30328_26_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram556_run0.bind (run row30328Orientation.signs 7 0xa8b782b68675b275a17587658073))).map Grid.toRows)
private def box30328_26_gram556_run32 : Option (Grid 12) := box30328_26_gram556_run32Rows.map Grid.ofRows
private theorem box30328_26_gram556_run32_eq : (box30328_26_gram556_run0.bind (run row30328Orientation.signs 7 0xa8b782b68675b275a17587658073)) = box30328_26_gram556_run32 := by decide +kernel

private theorem box30328_26_gram556_run : box30328_26_gram554_right.bind (run row30328Orientation.signs 39 0xa8b782b68675b275a1758765807365726372a072607271b072a0b071a051a175876571b06572a072b052b27572a0a051a175a07271b0b052b071b27572a0a051a175a072b0523270712072102150) = box30328_26_gram556_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xa8b782b68675b275a1758765807365726372a072607271b072a0b071a051a175876571b06572a072b052b27572a0a051a175a07271b0b052b071b27572a0a051a175a072b0523270712072102150 box30328_26_gram556_run0_eq (box30328_26_gram556_run32_eq)

private def box30328_26_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram556_run32 0 0 0 7 (61637225061036) false).map Grid.toRows)
private def box30328_26_gram556_left : Option (Grid 12) := box30328_26_gram556_leftRows.map Grid.ofRows
private theorem box30328_26_gram556_left_eq : splitChild? row30328Orientation.signs box30328_26_gram556_run32 0 0 0 7 (61637225061036) false = box30328_26_gram556_left := by decide +kernel

private def box30328_26_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram556_run32 0 0 0 7 (61637225061036) true).map Grid.toRows)
private def box30328_26_gram556_right : Option (Grid 12) := box30328_26_gram556_rightRows.map Grid.ofRows
private theorem box30328_26_gram556_right_eq : splitChild? row30328Orientation.signs box30328_26_gram556_run32 0 0 0 7 (61637225061036) true = box30328_26_gram556_right := by decide +kernel

private def box30328_26_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram556_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_26_gram557_run0 : Option (Grid 12) := box30328_26_gram557_run0Rows.map Grid.ofRows
private theorem box30328_26_gram557_run0_eq : (box30328_26_gram556_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_26_gram557_run0 := by decide +kernel

private theorem box30328_26_gram557_run : box30328_26_gram556_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_26_gram557_run0 :=
  box30328_26_gram557_run0_eq

def box30328_26_gram557 : Tree 12 := .close 3 0x217072507150
private theorem box30328_26_gram557_checked : box30328_26_gram557.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram556_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram557_run (by decide +kernel)

private def box30328_26_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram556_right.bind (run row30328Orientation.signs 32 0x9084807398a290a280a2a082a872a072408192719841a82182a072a07180a87081708760873082b67285819491848673807380a2917281728752a832a05182a072a063703270873063b8a8b798b682b6b376a17587658673807397a280a26572a072607271b082a072a06370873063b8a8b782b692a6b37687658673807380a265726072b052a051a6b082a072a0a3706370))).map Grid.toRows)
private def box30328_26_gram558_run0 : Option (Grid 12) := box30328_26_gram558_run0Rows.map Grid.ofRows
private theorem box30328_26_gram558_run0_eq : (box30328_26_gram556_right.bind (run row30328Orientation.signs 32 0x9084807398a290a280a2a082a872a072408192719841a82182a072a07180a87081708760873082b67285819491848673807380a2917281728752a832a05182a072a063703270873063b8a8b798b682b6b376a17587658673807397a280a26572a072607271b082a072a06370873063b8a8b782b692a6b37687658673807380a265726072b052a051a6b082a072a0a3706370)) = box30328_26_gram558_run0 := by decide +kernel

private def box30328_26_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram558_run0.bind (run row30328Orientation.signs 32 0x9084807398a290a280a2a082a872a072408192719841a82182a072a07180a87081708760873082b67285819491848673807380a2917281728752a832a05182a072a063703270873063b8a8b798b682b6b376))).map Grid.toRows)
private def box30328_26_gram558_run32 : Option (Grid 12) := box30328_26_gram558_run32Rows.map Grid.ofRows
private theorem box30328_26_gram558_run32_eq : (box30328_26_gram558_run0.bind (run row30328Orientation.signs 32 0x9084807398a290a280a2a082a872a072408192719841a82182a072a07180a87081708760873082b67285819491848673807380a2917281728752a832a05182a072a063703270873063b8a8b798b682b6b376)) = box30328_26_gram558_run32 := by decide +kernel

private def box30328_26_gram558_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram558_run32.bind (run row30328Orientation.signs 9 0x9084807398a290a280a2a082a872a0724081))).map Grid.toRows)
private def box30328_26_gram558_run64 : Option (Grid 12) := box30328_26_gram558_run64Rows.map Grid.ofRows
private theorem box30328_26_gram558_run64_eq : (box30328_26_gram558_run32.bind (run row30328Orientation.signs 9 0x9084807398a290a280a2a082a872a0724081)) = box30328_26_gram558_run64 := by decide +kernel

private theorem box30328_26_gram558_run : box30328_26_gram556_right.bind (run row30328Orientation.signs 73 0x9084807398a290a280a2a082a872a072408192719841a82182a072a07180a87081708760873082b67285819491848673807380a2917281728752a832a05182a072a063703270873063b8a8b798b682b6b376a17587658673807397a280a26572a072607271b082a072a06370873063b8a8b782b692a6b37687658673807380a265726072b052a051a6b082a072a0a3706370) = box30328_26_gram558_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x9084807398a290a280a2a082a872a072408192719841a82182a072a07180a87081708760873082b67285819491848673807380a2917281728752a832a05182a072a063703270873063b8a8b798b682b6b376a17587658673807397a280a26572a072607271b082a072a06370873063b8a8b782b692a6b37687658673807380a265726072b052a051a6b082a072a0a3706370 box30328_26_gram558_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x9084807398a290a280a2a082a872a072408192719841a82182a072a07180a87081708760873082b67285819491848673807380a2917281728752a832a05182a072a063703270873063b8a8b798b682b6b376 box30328_26_gram558_run32_eq (box30328_26_gram558_run64_eq))

def box30328_26_gram558 : Tree 12 := .close 73 0x9084807398a290a280a2a082a872a072408192719841a82182a072a07180a87081708760873082b67285819491848673807380a2917281728752a832a05182a072a063703270873063b8a8b798b682b6b376a17587658673807397a280a26572a072607271b082a072a06370873063b8a8b782b692a6b37687658673807380a265726072b052a051a6b082a072a0a3706370
private theorem box30328_26_gram558_checked : box30328_26_gram558.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram556_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram558_run (by decide +kernel)

def box30328_26_gram556 : Tree 12 := .split 39 0xa8b782b68675b275a1758765807365726372a072607271b072a0b071a051a175876571b06572a072b052b27572a0a051a175a07271b0b052b071b27572a0a051a175a072b0523270712072102150 0 7 (61637225061036) box30328_26_gram557 box30328_26_gram558
private theorem box30328_26_gram556_checked : box30328_26_gram556.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram554_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram556_run box30328_26_gram556_left_eq box30328_26_gram556_right_eq box30328_26_gram557_checked box30328_26_gram558_checked

def box30328_26_gram554 : Tree 12 := .split 10 0xb1a571a5a15272a6a2b572b565b7b3a7b2a6ba75 0 5 (197456956895869) box30328_26_gram555 box30328_26_gram556
private theorem box30328_26_gram554_checked : box30328_26_gram554.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram553_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram554_run box30328_26_gram554_left_eq box30328_26_gram554_right_eq box30328_26_gram555_checked box30328_26_gram556_checked

private def box30328_26_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram553_right.bind (run row30328Orientation.signs 16 0x716076507150652071a56175a1655062605265706170712065b765a772b571a5))).map Grid.toRows)
private def box30328_26_gram559_run0 : Option (Grid 12) := box30328_26_gram559_run0Rows.map Grid.ofRows
private theorem box30328_26_gram559_run0_eq : (box30328_26_gram553_right.bind (run row30328Orientation.signs 16 0x716076507150652071a56175a1655062605265706170712065b765a772b571a5)) = box30328_26_gram559_run0 := by decide +kernel

private theorem box30328_26_gram559_run : box30328_26_gram553_right.bind (run row30328Orientation.signs 16 0x716076507150652071a56175a1655062605265706170712065b765a772b571a5) = box30328_26_gram559_run0 :=
  box30328_26_gram559_run0_eq

def box30328_26_gram559 : Tree 12 := .close 16 0x716076507150652071a56175a1655062605265706170712065b765a772b571a5
private theorem box30328_26_gram559_checked : box30328_26_gram559.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram553_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram559_run (by decide +kernel)

def box30328_26_gram553 : Tree 12 := .split 0 0x0 5 7 (-108443396777092) box30328_26_gram554 box30328_26_gram559
private theorem box30328_26_gram553_checked : box30328_26_gram553.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram551_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram553_run box30328_26_gram553_left_eq box30328_26_gram553_right_eq box30328_26_gram554_checked box30328_26_gram559_checked

def box30328_26_gram551 : Tree 12 := .split 4 0x612071a5a1522150 0 7 (50318914074800) box30328_26_gram552 box30328_26_gram553
private theorem box30328_26_gram551_checked : box30328_26_gram551.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram549_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram551_run box30328_26_gram551_left_eq box30328_26_gram551_right_eq box30328_26_gram552_checked box30328_26_gram553_checked

def box30328_26_gram549 : Tree 12 := .split 6 0x72b5605265b7b2a6a6b5ba75 0 5 (186138645909633) box30328_26_gram550 box30328_26_gram551
private theorem box30328_26_gram549_checked : box30328_26_gram549.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram548_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram549_run box30328_26_gram549_left_eq box30328_26_gram549_right_eq box30328_26_gram550_checked box30328_26_gram551_checked

private def box30328_26_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram548_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_26_gram560_run0 : Option (Grid 12) := box30328_26_gram560_run0Rows.map Grid.ofRows
private theorem box30328_26_gram560_run0_eq : (box30328_26_gram548_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_26_gram560_run0 := by decide +kernel

private theorem box30328_26_gram560_run : box30328_26_gram548_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_26_gram560_run0 :=
  box30328_26_gram560_run0_eq

def box30328_26_gram560 : Tree 12 := .close 3 0x607550626570
private theorem box30328_26_gram560_checked : box30328_26_gram560.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram548_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram560_run (by decide +kernel)

def box30328_26_gram548 : Tree 12 := .split 0 0x0 5 7 (-89617450408747) box30328_26_gram549 box30328_26_gram560
private theorem box30328_26_gram548_checked : box30328_26_gram548.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram547_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram548_run box30328_26_gram548_left_eq box30328_26_gram548_right_eq box30328_26_gram549_checked box30328_26_gram560_checked

private def box30328_26_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram547_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_26_gram561_run0 : Option (Grid 12) := box30328_26_gram561_run0Rows.map Grid.ofRows
private theorem box30328_26_gram561_run0_eq : (box30328_26_gram547_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_26_gram561_run0 := by decide +kernel

private theorem box30328_26_gram561_run : box30328_26_gram547_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_26_gram561_run0 :=
  box30328_26_gram561_run0_eq

private def box30328_26_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram561_run0 0 0 5 7 (-89617450408747) false).map Grid.toRows)
private def box30328_26_gram561_left : Option (Grid 12) := box30328_26_gram561_leftRows.map Grid.ofRows
private theorem box30328_26_gram561_left_eq : splitChild? row30328Orientation.signs box30328_26_gram561_run0 0 0 5 7 (-89617450408747) false = box30328_26_gram561_left := by decide +kernel

private def box30328_26_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram561_run0 0 0 5 7 (-89617450408747) true).map Grid.toRows)
private def box30328_26_gram561_right : Option (Grid 12) := box30328_26_gram561_rightRows.map Grid.ofRows
private theorem box30328_26_gram561_right_eq : splitChild? row30328Orientation.signs box30328_26_gram561_run0 0 0 5 7 (-89617450408747) true = box30328_26_gram561_right := by decide +kernel

private def box30328_26_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram561_left.bind (run row30328Orientation.signs 6 0xb2a672a68765a6b765b7ba75))).map Grid.toRows)
private def box30328_26_gram562_run0 : Option (Grid 12) := box30328_26_gram562_run0Rows.map Grid.ofRows
private theorem box30328_26_gram562_run0_eq : (box30328_26_gram561_left.bind (run row30328Orientation.signs 6 0xb2a672a68765a6b765b7ba75)) = box30328_26_gram562_run0 := by decide +kernel

private theorem box30328_26_gram562_run : box30328_26_gram561_left.bind (run row30328Orientation.signs 6 0xb2a672a68765a6b765b7ba75) = box30328_26_gram562_run0 :=
  box30328_26_gram562_run0_eq

private def box30328_26_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram562_run0 0 0 0 5 (186138645909633) false).map Grid.toRows)
private def box30328_26_gram562_left : Option (Grid 12) := box30328_26_gram562_leftRows.map Grid.ofRows
private theorem box30328_26_gram562_left_eq : splitChild? row30328Orientation.signs box30328_26_gram562_run0 0 0 0 5 (186138645909633) false = box30328_26_gram562_left := by decide +kernel

private def box30328_26_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram562_run0 0 0 0 5 (186138645909633) true).map Grid.toRows)
private def box30328_26_gram562_right : Option (Grid 12) := box30328_26_gram562_rightRows.map Grid.ofRows
private theorem box30328_26_gram562_right_eq : splitChild? row30328Orientation.signs box30328_26_gram562_run0 0 0 0 5 (186138645909633) true = box30328_26_gram562_right := by decide +kernel

private def box30328_26_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram562_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_26_gram563_run0 : Option (Grid 12) := box30328_26_gram563_run0Rows.map Grid.ofRows
private theorem box30328_26_gram563_run0_eq : (box30328_26_gram562_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_26_gram563_run0 := by decide +kernel

private theorem box30328_26_gram563_run : box30328_26_gram562_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_26_gram563_run0 :=
  box30328_26_gram563_run0_eq

private def box30328_26_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram563_run0 0 0 0 7 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram563_left : Option (Grid 12) := box30328_26_gram563_leftRows.map Grid.ofRows
private theorem box30328_26_gram563_left_eq : splitChild? row30328Orientation.signs box30328_26_gram563_run0 0 0 0 7 (95592158019744) false = box30328_26_gram563_left := by decide +kernel

private def box30328_26_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram563_run0 0 0 0 7 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram563_right : Option (Grid 12) := box30328_26_gram563_rightRows.map Grid.ofRows
private theorem box30328_26_gram563_right_eq : splitChild? row30328Orientation.signs box30328_26_gram563_run0 0 0 0 7 (95592158019744) true = box30328_26_gram563_right := by decide +kernel

private theorem box30328_26_gram564_run : box30328_26_gram563_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram563_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram563_left

private def box30328_26_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram563_left 0 0 5 7 (-108443396777092) false).map Grid.toRows)
private def box30328_26_gram564_left : Option (Grid 12) := box30328_26_gram564_leftRows.map Grid.ofRows
private theorem box30328_26_gram564_left_eq : splitChild? row30328Orientation.signs box30328_26_gram563_left 0 0 5 7 (-108443396777092) false = box30328_26_gram564_left := by decide +kernel

private def box30328_26_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram563_left 0 0 5 7 (-108443396777092) true).map Grid.toRows)
private def box30328_26_gram564_right : Option (Grid 12) := box30328_26_gram564_rightRows.map Grid.ofRows
private theorem box30328_26_gram564_right_eq : splitChild? row30328Orientation.signs box30328_26_gram563_left 0 0 5 7 (-108443396777092) true = box30328_26_gram564_right := by decide +kernel

private def box30328_26_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram564_left.bind (run row30328Orientation.signs 32 0x76808760873060b8b0a7708380736072b052805282a072a0a8b7a0b782b6b2758765867380736572b05272a0637063b8b3768675b27587656572a0726072a05172a06370a17563726072a05171b072a032707210a1b7a0b7b0a7b1a563a2b052a0517120a1b7a2b572b5b1a571a5a1527120b3a7b2a6a6b5a2b572b5ba75))).map Grid.toRows)
private def box30328_26_gram565_run0 : Option (Grid 12) := box30328_26_gram565_run0Rows.map Grid.ofRows
private theorem box30328_26_gram565_run0_eq : (box30328_26_gram564_left.bind (run row30328Orientation.signs 32 0x76808760873060b8b0a7708380736072b052805282a072a0a8b7a0b782b6b2758765867380736572b05272a0637063b8b3768675b27587656572a0726072a05172a06370a17563726072a05171b072a032707210a1b7a0b7b0a7b1a563a2b052a0517120a1b7a2b572b5b1a571a5a1527120b3a7b2a6a6b5a2b572b5ba75)) = box30328_26_gram565_run0 := by decide +kernel

private def box30328_26_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram565_run0.bind (run row30328Orientation.signs 31 0x76808760873060b8b0a7708380736072b052805282a072a0a8b7a0b782b6b2758765867380736572b05272a0637063b8b3768675b27587656572a0726072))).map Grid.toRows)
private def box30328_26_gram565_run32 : Option (Grid 12) := box30328_26_gram565_run32Rows.map Grid.ofRows
private theorem box30328_26_gram565_run32_eq : (box30328_26_gram565_run0.bind (run row30328Orientation.signs 31 0x76808760873060b8b0a7708380736072b052805282a072a0a8b7a0b782b6b2758765867380736572b05272a0637063b8b3768675b27587656572a0726072)) = box30328_26_gram565_run32 := by decide +kernel

private theorem box30328_26_gram565_run : box30328_26_gram564_left.bind (run row30328Orientation.signs 63 0x76808760873060b8b0a7708380736072b052805282a072a0a8b7a0b782b6b2758765867380736572b05272a0637063b8b3768675b27587656572a0726072a05172a06370a17563726072a05171b072a032707210a1b7a0b7b0a7b1a563a2b052a0517120a1b7a2b572b5b1a571a5a1527120b3a7b2a6a6b5a2b572b5ba75) = box30328_26_gram565_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x76808760873060b8b0a7708380736072b052805282a072a0a8b7a0b782b6b2758765867380736572b05272a0637063b8b3768675b27587656572a0726072a05172a06370a17563726072a05171b072a032707210a1b7a0b7b0a7b1a563a2b052a0517120a1b7a2b572b5b1a571a5a1527120b3a7b2a6a6b5a2b572b5ba75 box30328_26_gram565_run0_eq (box30328_26_gram565_run32_eq)

def box30328_26_gram565 : Tree 12 := .close 63 0x76808760873060b8b0a7708380736072b052805282a072a0a8b7a0b782b6b2758765867380736572b05272a0637063b8b3768675b27587656572a0726072a05172a06370a17563726072a05171b072a032707210a1b7a0b7b0a7b1a563a2b052a0517120a1b7a2b572b5b1a571a5a1527120b3a7b2a6a6b5a2b572b5ba75
private theorem box30328_26_gram565_checked : box30328_26_gram565.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram564_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram565_run (by decide +kernel)

private def box30328_26_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram564_right.bind (run row30328Orientation.signs 4 0x765065a776a56570))).map Grid.toRows)
private def box30328_26_gram566_run0 : Option (Grid 12) := box30328_26_gram566_run0Rows.map Grid.ofRows
private theorem box30328_26_gram566_run0_eq : (box30328_26_gram564_right.bind (run row30328Orientation.signs 4 0x765065a776a56570)) = box30328_26_gram566_run0 := by decide +kernel

private theorem box30328_26_gram566_run : box30328_26_gram564_right.bind (run row30328Orientation.signs 4 0x765065a776a56570) = box30328_26_gram566_run0 :=
  box30328_26_gram566_run0_eq

def box30328_26_gram566 : Tree 12 := .close 4 0x765065a776a56570
private theorem box30328_26_gram566_checked : box30328_26_gram566.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram564_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram566_run (by decide +kernel)

def box30328_26_gram564 : Tree 12 := .split 0 0x0 5 7 (-108443396777092) box30328_26_gram565 box30328_26_gram566
private theorem box30328_26_gram564_checked : box30328_26_gram564.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram563_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram564_run box30328_26_gram564_left_eq box30328_26_gram564_right_eq box30328_26_gram565_checked box30328_26_gram566_checked

private def box30328_26_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram563_right.bind (run row30328Orientation.signs 4 0x8230a07380733270))).map Grid.toRows)
private def box30328_26_gram567_run0 : Option (Grid 12) := box30328_26_gram567_run0Rows.map Grid.ofRows
private theorem box30328_26_gram567_run0_eq : (box30328_26_gram563_right.bind (run row30328Orientation.signs 4 0x8230a07380733270)) = box30328_26_gram567_run0 := by decide +kernel

private theorem box30328_26_gram567_run : box30328_26_gram563_right.bind (run row30328Orientation.signs 4 0x8230a07380733270) = box30328_26_gram567_run0 :=
  box30328_26_gram567_run0_eq

private def box30328_26_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram567_run0 0 0 5 7 (-108443396777092) false).map Grid.toRows)
private def box30328_26_gram567_left : Option (Grid 12) := box30328_26_gram567_leftRows.map Grid.ofRows
private theorem box30328_26_gram567_left_eq : splitChild? row30328Orientation.signs box30328_26_gram567_run0 0 0 5 7 (-108443396777092) false = box30328_26_gram567_left := by decide +kernel

private def box30328_26_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram567_run0 0 0 5 7 (-108443396777092) true).map Grid.toRows)
private def box30328_26_gram567_right : Option (Grid 12) := box30328_26_gram567_rightRows.map Grid.ofRows
private theorem box30328_26_gram567_right_eq : splitChild? row30328Orientation.signs box30328_26_gram567_run0 0 0 5 7 (-108443396777092) true = box30328_26_gram567_right := by decide +kernel

private def box30328_26_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram567_left.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6b3767685867587658673607363708730652063b8b376867360738052637063b882b6b3768673607382a063b8b376a875807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a6a8b572b5ba75))).map Grid.toRows)
private def box30328_26_gram568_run0 : Option (Grid 12) := box30328_26_gram568_run0Rows.map Grid.ofRows
private theorem box30328_26_gram568_run0_eq : (box30328_26_gram567_left.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6b3767685867587658673607363708730652063b8b376867360738052637063b882b6b3768673607382a063b8b376a875807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a6a8b572b5ba75)) = box30328_26_gram568_run0 := by decide +kernel

private def box30328_26_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram568_run0.bind (run row30328Orientation.signs 14 0x632032a8a8b7a3b782b6b37676858675876586736073637087306520))).map Grid.toRows)
private def box30328_26_gram568_run32 : Option (Grid 12) := box30328_26_gram568_run32Rows.map Grid.ofRows
private theorem box30328_26_gram568_run32_eq : (box30328_26_gram568_run0.bind (run row30328Orientation.signs 14 0x632032a8a8b7a3b782b6b37676858675876586736073637087306520)) = box30328_26_gram568_run32 := by decide +kernel

private theorem box30328_26_gram568_run : box30328_26_gram567_left.bind (run row30328Orientation.signs 46 0x632032a8a8b7a3b782b6b3767685867587658673607363708730652063b8b376867360738052637063b882b6b3768673607382a063b8b376a875807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a6a8b572b5ba75) = box30328_26_gram568_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x632032a8a8b7a3b782b6b3767685867587658673607363708730652063b8b376867360738052637063b882b6b3768673607382a063b8b376a875807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a6a8b572b5ba75 box30328_26_gram568_run0_eq (box30328_26_gram568_run32_eq)

def box30328_26_gram568 : Tree 12 := .close 46 0x632032a8a8b7a3b782b6b3767685867587658673607363708730652063b8b376867360738052637063b882b6b3768673607382a063b8b376a875807363a2a0526370a8b7a2b58675876563726052327065b7b3a7b2a6a8b572b5ba75
private theorem box30328_26_gram568_checked : box30328_26_gram568.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram567_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram568_run (by decide +kernel)

private def box30328_26_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram567_right.bind (run row30328Orientation.signs 13 0x76808760873080b686758073b052605265b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_26_gram569_run0 : Option (Grid 12) := box30328_26_gram569_run0Rows.map Grid.ofRows
private theorem box30328_26_gram569_run0_eq : (box30328_26_gram567_right.bind (run row30328Orientation.signs 13 0x76808760873080b686758073b052605265b765a7b2a687b5ba75)) = box30328_26_gram569_run0 := by decide +kernel

private theorem box30328_26_gram569_run : box30328_26_gram567_right.bind (run row30328Orientation.signs 13 0x76808760873080b686758073b052605265b765a7b2a687b5ba75) = box30328_26_gram569_run0 :=
  box30328_26_gram569_run0_eq

def box30328_26_gram569 : Tree 12 := .close 13 0x76808760873080b686758073b052605265b765a7b2a687b5ba75
private theorem box30328_26_gram569_checked : box30328_26_gram569.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram567_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram569_run (by decide +kernel)

def box30328_26_gram567 : Tree 12 := .split 4 0x8230a07380733270 5 7 (-108443396777092) box30328_26_gram568 box30328_26_gram569
private theorem box30328_26_gram567_checked : box30328_26_gram567.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram563_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram567_run box30328_26_gram567_left_eq box30328_26_gram567_right_eq box30328_26_gram568_checked box30328_26_gram569_checked

def box30328_26_gram563 : Tree 12 := .split 2 0x60522150 0 7 (95592158019744) box30328_26_gram564 box30328_26_gram567
private theorem box30328_26_gram563_checked : box30328_26_gram563.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram562_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram563_run box30328_26_gram563_left_eq box30328_26_gram563_right_eq box30328_26_gram564_checked box30328_26_gram567_checked

private theorem box30328_26_gram570_run : box30328_26_gram562_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram562_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram562_right

private def box30328_26_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram562_right 0 0 0 7 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram570_left : Option (Grid 12) := box30328_26_gram570_leftRows.map Grid.ofRows
private theorem box30328_26_gram570_left_eq : splitChild? row30328Orientation.signs box30328_26_gram562_right 0 0 0 7 (95592158019744) false = box30328_26_gram570_left := by decide +kernel

private def box30328_26_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram562_right 0 0 0 7 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram570_right : Option (Grid 12) := box30328_26_gram570_rightRows.map Grid.ofRows
private theorem box30328_26_gram570_right_eq : splitChild? row30328Orientation.signs box30328_26_gram562_right 0 0 0 7 (95592158019744) true = box30328_26_gram570_right := by decide +kernel

private theorem box30328_26_gram571_run : box30328_26_gram570_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram570_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram570_left

private def box30328_26_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram570_left 0 0 5 7 (-108443396777092) false).map Grid.toRows)
private def box30328_26_gram571_left : Option (Grid 12) := box30328_26_gram571_leftRows.map Grid.ofRows
private theorem box30328_26_gram571_left_eq : splitChild? row30328Orientation.signs box30328_26_gram570_left 0 0 5 7 (-108443396777092) false = box30328_26_gram571_left := by decide +kernel

private def box30328_26_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram570_left 0 0 5 7 (-108443396777092) true).map Grid.toRows)
private def box30328_26_gram571_right : Option (Grid 12) := box30328_26_gram571_rightRows.map Grid.ofRows
private theorem box30328_26_gram571_right_eq : splitChild? row30328Orientation.signs box30328_26_gram570_left 0 0 5 7 (-108443396777092) true = box30328_26_gram571_right := by decide +kernel

private def box30328_26_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram571_left.bind (run row30328Orientation.signs 6 0xa2b572b565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_26_gram572_run0 : Option (Grid 12) := box30328_26_gram572_run0Rows.map Grid.ofRows
private theorem box30328_26_gram572_run0_eq : (box30328_26_gram571_left.bind (run row30328Orientation.signs 6 0xa2b572b565b7b3a7b2a6ba75)) = box30328_26_gram572_run0 := by decide +kernel

private theorem box30328_26_gram572_run : box30328_26_gram571_left.bind (run row30328Orientation.signs 6 0xa2b572b565b7b3a7b2a6ba75) = box30328_26_gram572_run0 :=
  box30328_26_gram572_run0_eq

private def box30328_26_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram572_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
private def box30328_26_gram572_left : Option (Grid 12) := box30328_26_gram572_leftRows.map Grid.ofRows
private theorem box30328_26_gram572_left_eq : splitChild? row30328Orientation.signs box30328_26_gram572_run0 0 0 0 5 (197456956895869) false = box30328_26_gram572_left := by decide +kernel

private def box30328_26_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram572_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
private def box30328_26_gram572_right : Option (Grid 12) := box30328_26_gram572_rightRows.map Grid.ofRows
private theorem box30328_26_gram572_right_eq : splitChild? row30328Orientation.signs box30328_26_gram572_run0 0 0 0 5 (197456956895869) true = box30328_26_gram572_right := by decide +kernel

private def box30328_26_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram572_left.bind (run row30328Orientation.signs 22 0x63b8b376867363b8b37663b8a8b7b37686758765637065206372a0726072b05232707210b1a571a5a1522150))).map Grid.toRows)
private def box30328_26_gram573_run0 : Option (Grid 12) := box30328_26_gram573_run0Rows.map Grid.ofRows
private theorem box30328_26_gram573_run0_eq : (box30328_26_gram572_left.bind (run row30328Orientation.signs 22 0x63b8b376867363b8b37663b8a8b7b37686758765637065206372a0726072b05232707210b1a571a5a1522150)) = box30328_26_gram573_run0 := by decide +kernel

private theorem box30328_26_gram573_run : box30328_26_gram572_left.bind (run row30328Orientation.signs 22 0x63b8b376867363b8b37663b8a8b7b37686758765637065206372a0726072b05232707210b1a571a5a1522150) = box30328_26_gram573_run0 :=
  box30328_26_gram573_run0_eq

private def box30328_26_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram573_run0 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram573_left : Option (Grid 12) := box30328_26_gram573_leftRows.map Grid.ofRows
private theorem box30328_26_gram573_left_eq : splitChild? row30328Orientation.signs box30328_26_gram573_run0 0 0 0 7 (84273847033508) false = box30328_26_gram573_left := by decide +kernel

private def box30328_26_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram573_run0 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram573_right : Option (Grid 12) := box30328_26_gram573_rightRows.map Grid.ofRows
private theorem box30328_26_gram573_right_eq : splitChild? row30328Orientation.signs box30328_26_gram573_run0 0 0 0 7 (84273847033508) true = box30328_26_gram573_right := by decide +kernel

private def box30328_26_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram573_left.bind (run row30328Orientation.signs 32 0x87657683876387528732653282a072a0873076305310321063b882b680b686738073a05163703170b31063b8a8b7b376a175876565723172a0726072b052b271b0716370327071207210))).map Grid.toRows)
private def box30328_26_gram574_run0 : Option (Grid 12) := box30328_26_gram574_run0Rows.map Grid.ofRows
private theorem box30328_26_gram574_run0_eq : (box30328_26_gram573_left.bind (run row30328Orientation.signs 32 0x87657683876387528732653282a072a0873076305310321063b882b680b686738073a05163703170b31063b8a8b7b376a175876565723172a0726072b052b271b0716370327071207210)) = box30328_26_gram574_run0 := by decide +kernel

private def box30328_26_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram574_run0.bind (run row30328Orientation.signs 5 0x87657683876387528732))).map Grid.toRows)
private def box30328_26_gram574_run32 : Option (Grid 12) := box30328_26_gram574_run32Rows.map Grid.ofRows
private theorem box30328_26_gram574_run32_eq : (box30328_26_gram574_run0.bind (run row30328Orientation.signs 5 0x87657683876387528732)) = box30328_26_gram574_run32 := by decide +kernel

private theorem box30328_26_gram574_run : box30328_26_gram573_left.bind (run row30328Orientation.signs 37 0x87657683876387528732653282a072a0873076305310321063b882b680b686738073a05163703170b31063b8a8b7b376a175876565723172a0726072b052b271b0716370327071207210) = box30328_26_gram574_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x87657683876387528732653282a072a0873076305310321063b882b680b686738073a05163703170b31063b8a8b7b376a175876565723172a0726072b052b271b0716370327071207210 box30328_26_gram574_run0_eq (box30328_26_gram574_run32_eq)

def box30328_26_gram574 : Tree 12 := .close 37 0x87657683876387528732653282a072a0873076305310321063b882b680b686738073a05163703170b31063b8a8b7b376a175876565723172a0726072b052b271b0716370327071207210
private theorem box30328_26_gram574_checked : box30328_26_gram574.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram573_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram574_run (by decide +kernel)

private def box30328_26_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram573_right.bind (run row30328Orientation.signs 25 0x873080b686758765b0656073b06260528730652063b8b376867360736072805282a072a063b882b6b3768673a07380736370))).map Grid.toRows)
private def box30328_26_gram575_run0 : Option (Grid 12) := box30328_26_gram575_run0Rows.map Grid.ofRows
private theorem box30328_26_gram575_run0_eq : (box30328_26_gram573_right.bind (run row30328Orientation.signs 25 0x873080b686758765b0656073b06260528730652063b8b376867360736072805282a072a063b882b6b3768673a07380736370)) = box30328_26_gram575_run0 := by decide +kernel

private theorem box30328_26_gram575_run : box30328_26_gram573_right.bind (run row30328Orientation.signs 25 0x873080b686758765b0656073b06260528730652063b8b376867360736072805282a072a063b882b6b3768673a07380736370) = box30328_26_gram575_run0 :=
  box30328_26_gram575_run0_eq

def box30328_26_gram575 : Tree 12 := .close 25 0x873080b686758765b0656073b06260528730652063b8b376867360736072805282a072a063b882b6b3768673a07380736370
private theorem box30328_26_gram575_checked : box30328_26_gram575.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram573_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram575_run (by decide +kernel)

def box30328_26_gram573 : Tree 12 := .split 22 0x63b8b376867363b8b37663b8a8b7b37686758765637065206372a0726072b05232707210b1a571a5a1522150 0 7 (84273847033508) box30328_26_gram574 box30328_26_gram575
private theorem box30328_26_gram573_checked : box30328_26_gram573.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram572_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram573_run box30328_26_gram573_left_eq box30328_26_gram573_right_eq box30328_26_gram574_checked box30328_26_gram575_checked

private def box30328_26_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram572_right.bind (run row30328Orientation.signs 14 0x60526520605265206372605232706520721071a5a152a05260522150))).map Grid.toRows)
private def box30328_26_gram576_run0 : Option (Grid 12) := box30328_26_gram576_run0Rows.map Grid.ofRows
private theorem box30328_26_gram576_run0_eq : (box30328_26_gram572_right.bind (run row30328Orientation.signs 14 0x60526520605265206372605232706520721071a5a152a05260522150)) = box30328_26_gram576_run0 := by decide +kernel

private theorem box30328_26_gram576_run : box30328_26_gram572_right.bind (run row30328Orientation.signs 14 0x60526520605265206372605232706520721071a5a152a05260522150) = box30328_26_gram576_run0 :=
  box30328_26_gram576_run0_eq

private def box30328_26_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram576_run0 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram576_left : Option (Grid 12) := box30328_26_gram576_leftRows.map Grid.ofRows
private theorem box30328_26_gram576_left_eq : splitChild? row30328Orientation.signs box30328_26_gram576_run0 0 0 0 7 (84273847033508) false = box30328_26_gram576_left := by decide +kernel

private def box30328_26_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram576_run0 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram576_right : Option (Grid 12) := box30328_26_gram576_rightRows.map Grid.ofRows
private theorem box30328_26_gram576_right_eq : splitChild? row30328Orientation.signs box30328_26_gram576_run0 0 0 0 7 (84273847033508) true = box30328_26_gram576_right := by decide +kernel

private def box30328_26_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram576_left.bind (run row30328Orientation.signs 30 0xa820a8b782b6867380738765873065206073805263b882b6b376867382a063b882b6b3768673807363b8a8b7b3768675876563706520637260727210))).map Grid.toRows)
private def box30328_26_gram577_run0 : Option (Grid 12) := box30328_26_gram577_run0Rows.map Grid.ofRows
private theorem box30328_26_gram577_run0_eq : (box30328_26_gram576_left.bind (run row30328Orientation.signs 30 0xa820a8b782b6867380738765873065206073805263b882b6b376867382a063b882b6b3768673807363b8a8b7b3768675876563706520637260727210)) = box30328_26_gram577_run0 := by decide +kernel

private theorem box30328_26_gram577_run : box30328_26_gram576_left.bind (run row30328Orientation.signs 30 0xa820a8b782b6867380738765873065206073805263b882b6b376867382a063b882b6b3768673807363b8a8b7b3768675876563706520637260727210) = box30328_26_gram577_run0 :=
  box30328_26_gram577_run0_eq

def box30328_26_gram577 : Tree 12 := .close 30 0xa820a8b782b6867380738765873065206073805263b882b6b376867382a063b882b6b3768673807363b8a8b7b3768675876563706520637260727210
private theorem box30328_26_gram577_checked : box30328_26_gram577.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram576_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram577_run (by decide +kernel)

private def box30328_26_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram576_right.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6b37676b57685867587658673607363708730652063b8b37686736073805282a0637063b8a8b782b6b37686738073607272a063b8b37686758765a07363706520))).map Grid.toRows)
private def box30328_26_gram578_run0 : Option (Grid 12) := box30328_26_gram578_run0Rows.map Grid.ofRows
private theorem box30328_26_gram578_run0_eq : (box30328_26_gram576_right.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6b37676b57685867587658673607363708730652063b8b37686736073805282a0637063b8a8b782b6b37686738073607272a063b8b37686758765a07363706520)) = box30328_26_gram578_run0 := by decide +kernel

private def box30328_26_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram578_run0.bind (run row30328Orientation.signs 5 0x632032a8a8b7a3b782b6))).map Grid.toRows)
private def box30328_26_gram578_run32 : Option (Grid 12) := box30328_26_gram578_run32Rows.map Grid.ofRows
private theorem box30328_26_gram578_run32_eq : (box30328_26_gram578_run0.bind (run row30328Orientation.signs 5 0x632032a8a8b7a3b782b6)) = box30328_26_gram578_run32 := by decide +kernel

private theorem box30328_26_gram578_run : box30328_26_gram576_right.bind (run row30328Orientation.signs 37 0x632032a8a8b7a3b782b6b37676b57685867587658673607363708730652063b8b37686736073805282a0637063b8a8b782b6b37686738073607272a063b8b37686758765a07363706520) = box30328_26_gram578_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x632032a8a8b7a3b782b6b37676b57685867587658673607363708730652063b8b37686736073805282a0637063b8a8b782b6b37686738073607272a063b8b37686758765a07363706520 box30328_26_gram578_run0_eq (box30328_26_gram578_run32_eq)

def box30328_26_gram578 : Tree 12 := .close 37 0x632032a8a8b7a3b782b6b37676b57685867587658673607363708730652063b8b37686736073805282a0637063b8a8b782b6b37686738073607272a063b8b37686758765a07363706520
private theorem box30328_26_gram578_checked : box30328_26_gram578.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram576_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram578_run (by decide +kernel)

def box30328_26_gram576 : Tree 12 := .split 14 0x60526520605265206372605232706520721071a5a152a05260522150 0 7 (84273847033508) box30328_26_gram577 box30328_26_gram578
private theorem box30328_26_gram576_checked : box30328_26_gram576.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram572_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram576_run box30328_26_gram576_left_eq box30328_26_gram576_right_eq box30328_26_gram577_checked box30328_26_gram578_checked

def box30328_26_gram572 : Tree 12 := .split 6 0xa2b572b565b7b3a7b2a6ba75 0 5 (197456956895869) box30328_26_gram573 box30328_26_gram576
private theorem box30328_26_gram572_checked : box30328_26_gram572.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram571_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram572_run box30328_26_gram572_left_eq box30328_26_gram572_right_eq box30328_26_gram573_checked box30328_26_gram576_checked

private def box30328_26_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram571_right.bind (run row30328Orientation.signs 32 0x60b880b6b08686738073607387608730763063b8b3768073805282a086706370876063b7b3a780736372b052a3703270a8b782b6b2a6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75))).map Grid.toRows)
private def box30328_26_gram579_run0 : Option (Grid 12) := box30328_26_gram579_run0Rows.map Grid.ofRows
private theorem box30328_26_gram579_run0_eq : (box30328_26_gram571_right.bind (run row30328Orientation.signs 32 0x60b880b6b08686738073607387608730763063b8b3768073805282a086706370876063b7b3a780736372b052a3703270a8b782b6b2a6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75)) = box30328_26_gram579_run0 := by decide +kernel

private def box30328_26_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram579_run0.bind (run row30328Orientation.signs 7 0x60b880b6b0868673807360738760))).map Grid.toRows)
private def box30328_26_gram579_run32 : Option (Grid 12) := box30328_26_gram579_run32Rows.map Grid.ofRows
private theorem box30328_26_gram579_run32_eq : (box30328_26_gram579_run0.bind (run row30328Orientation.signs 7 0x60b880b6b0868673807360738760)) = box30328_26_gram579_run32 := by decide +kernel

private theorem box30328_26_gram579_run : box30328_26_gram571_right.bind (run row30328Orientation.signs 39 0x60b880b6b08686738073607387608730763063b8b3768073805282a086706370876063b7b3a780736372b052a3703270a8b782b6b2a6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75) = box30328_26_gram579_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x60b880b6b08686738073607387608730763063b8b3768073805282a086706370876063b7b3a780736372b052a3703270a8b782b6b2a6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75 box30328_26_gram579_run0_eq (box30328_26_gram579_run32_eq)

def box30328_26_gram579 : Tree 12 := .close 39 0x60b880b6b08686738073607387608730763063b8b3768073805282a086706370876063b7b3a780736372b052a3703270a8b782b6b2a6a076a6b5a2b572b586758765a052605265b765a7b2a6ba75
private theorem box30328_26_gram579_checked : box30328_26_gram579.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram571_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram579_run (by decide +kernel)

def box30328_26_gram571 : Tree 12 := .split 0 0x0 5 7 (-108443396777092) box30328_26_gram572 box30328_26_gram579
private theorem box30328_26_gram571_checked : box30328_26_gram571.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram570_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram571_run box30328_26_gram571_left_eq box30328_26_gram571_right_eq box30328_26_gram572_checked box30328_26_gram579_checked

private def box30328_26_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram570_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_26_gram580_run0 : Option (Grid 12) := box30328_26_gram580_run0Rows.map Grid.ofRows
private theorem box30328_26_gram580_run0_eq : (box30328_26_gram570_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_26_gram580_run0 := by decide +kernel

private theorem box30328_26_gram580_run : box30328_26_gram570_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_26_gram580_run0 :=
  box30328_26_gram580_run0_eq

private def box30328_26_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram580_run0 0 0 5 7 (-108443396777092) false).map Grid.toRows)
private def box30328_26_gram580_left : Option (Grid 12) := box30328_26_gram580_leftRows.map Grid.ofRows
private theorem box30328_26_gram580_left_eq : splitChild? row30328Orientation.signs box30328_26_gram580_run0 0 0 5 7 (-108443396777092) false = box30328_26_gram580_left := by decide +kernel

private def box30328_26_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram580_run0 0 0 5 7 (-108443396777092) true).map Grid.toRows)
private def box30328_26_gram580_right : Option (Grid 12) := box30328_26_gram580_rightRows.map Grid.ofRows
private theorem box30328_26_gram580_right_eq : splitChild? row30328Orientation.signs box30328_26_gram580_run0 0 0 5 7 (-108443396777092) true = box30328_26_gram580_right := by decide +kernel

private def box30328_26_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram580_left.bind (run row30328Orientation.signs 32 0x807380a2a8b782b68765867363706520876560736052652063b8b3768673607363b8b376867363b8b3766370a2b58675876563a26372a052605272a0327065b7b3a7b2a6a2b572b5a0b5ba75))).map Grid.toRows)
private def box30328_26_gram581_run0 : Option (Grid 12) := box30328_26_gram581_run0Rows.map Grid.ofRows
private theorem box30328_26_gram581_run0_eq : (box30328_26_gram580_left.bind (run row30328Orientation.signs 32 0x807380a2a8b782b68765867363706520876560736052652063b8b3768673607363b8b376867363b8b3766370a2b58675876563a26372a052605272a0327065b7b3a7b2a6a2b572b5a0b5ba75)) = box30328_26_gram581_run0 := by decide +kernel

private def box30328_26_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram581_run0.bind (run row30328Orientation.signs 6 0x807380a2a8b782b687658673))).map Grid.toRows)
private def box30328_26_gram581_run32 : Option (Grid 12) := box30328_26_gram581_run32Rows.map Grid.ofRows
private theorem box30328_26_gram581_run32_eq : (box30328_26_gram581_run0.bind (run row30328Orientation.signs 6 0x807380a2a8b782b687658673)) = box30328_26_gram581_run32 := by decide +kernel

private theorem box30328_26_gram581_run : box30328_26_gram580_left.bind (run row30328Orientation.signs 38 0x807380a2a8b782b68765867363706520876560736052652063b8b3768673607363b8b376867363b8b3766370a2b58675876563a26372a052605272a0327065b7b3a7b2a6a2b572b5a0b5ba75) = box30328_26_gram581_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x807380a2a8b782b68765867363706520876560736052652063b8b3768673607363b8b376867363b8b3766370a2b58675876563a26372a052605272a0327065b7b3a7b2a6a2b572b5a0b5ba75 box30328_26_gram581_run0_eq (box30328_26_gram581_run32_eq)

def box30328_26_gram581 : Tree 12 := .close 38 0x807380a2a8b782b68765867363706520876560736052652063b8b3768673607363b8b376867363b8b3766370a2b58675876563a26372a052605272a0327065b7b3a7b2a6a2b572b5a0b5ba75
private theorem box30328_26_gram581_checked : box30328_26_gram581.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram580_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram581_run (by decide +kernel)

private def box30328_26_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram580_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675))).map Grid.toRows)
private def box30328_26_gram582_run0 : Option (Grid 12) := box30328_26_gram582_run0Rows.map Grid.ofRows
private theorem box30328_26_gram582_run0_eq : (box30328_26_gram580_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675)) = box30328_26_gram582_run0 := by decide +kernel

private theorem box30328_26_gram582_run : box30328_26_gram580_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675) = box30328_26_gram582_run0 :=
  box30328_26_gram582_run0_eq

def box30328_26_gram582 : Tree 12 := .close 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675
private theorem box30328_26_gram582_checked : box30328_26_gram582.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram580_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram582_run (by decide +kernel)

def box30328_26_gram580 : Tree 12 := .split 1 0xa073 5 7 (-108443396777092) box30328_26_gram581 box30328_26_gram582
private theorem box30328_26_gram580_checked : box30328_26_gram580.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram570_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram580_run box30328_26_gram580_left_eq box30328_26_gram580_right_eq box30328_26_gram581_checked box30328_26_gram582_checked

def box30328_26_gram570 : Tree 12 := .split 0 0x0 0 7 (95592158019744) box30328_26_gram571 box30328_26_gram580
private theorem box30328_26_gram570_checked : box30328_26_gram570.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram562_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram570_run box30328_26_gram570_left_eq box30328_26_gram570_right_eq box30328_26_gram571_checked box30328_26_gram580_checked

def box30328_26_gram562 : Tree 12 := .split 6 0xb2a672a68765a6b765b7ba75 0 5 (186138645909633) box30328_26_gram563 box30328_26_gram570
private theorem box30328_26_gram562_checked : box30328_26_gram562.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram561_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram562_run box30328_26_gram562_left_eq box30328_26_gram562_right_eq box30328_26_gram563_checked box30328_26_gram570_checked

private def box30328_26_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram561_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_26_gram583_run0 : Option (Grid 12) := box30328_26_gram583_run0Rows.map Grid.ofRows
private theorem box30328_26_gram583_run0_eq : (box30328_26_gram561_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_26_gram583_run0 := by decide +kernel

private theorem box30328_26_gram583_run : box30328_26_gram561_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_26_gram583_run0 :=
  box30328_26_gram583_run0_eq

def box30328_26_gram583 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_26_gram583_checked : box30328_26_gram583.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram561_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram583_run (by decide +kernel)

def box30328_26_gram561 : Tree 12 := .split 1 0xa073 5 7 (-89617450408747) box30328_26_gram562 box30328_26_gram583
private theorem box30328_26_gram561_checked : box30328_26_gram561.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram547_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram561_run box30328_26_gram561_left_eq box30328_26_gram561_right_eq box30328_26_gram562_checked box30328_26_gram583_checked

def box30328_26_gram547 : Tree 12 := .split 1 0x6052 0 7 (72955536047272) box30328_26_gram548 box30328_26_gram561
private theorem box30328_26_gram547_checked : box30328_26_gram547.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram535_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram547_run box30328_26_gram547_left_eq box30328_26_gram547_right_eq box30328_26_gram548_checked box30328_26_gram561_checked

def box30328_26_gram535 : Tree 12 := .split 4 0x65b775a665b765a7 0 5 (163502023937161) box30328_26_gram536 box30328_26_gram547
theorem box30328_26_gram535_checked : box30328_26_gram535.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram175_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram535_run box30328_26_gram535_left_eq box30328_26_gram535_right_eq box30328_26_gram536_checked box30328_26_gram547_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
