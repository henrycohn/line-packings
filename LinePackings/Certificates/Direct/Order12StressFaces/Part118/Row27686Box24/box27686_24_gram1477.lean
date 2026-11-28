module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1476_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_24_gram1477_run0 : Option (Grid 12) := box27686_24_gram1477_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1477_run0_eq : (box27686_24_gram1476_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_24_gram1477_run0 := by decide +kernel

private theorem box27686_24_gram1477_run : box27686_24_gram1476_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_24_gram1477_run0 :=
  box27686_24_gram1477_run0_eq

private def box27686_24_gram1477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1477_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram1477_left : Option (Grid 12) := box27686_24_gram1477_leftRows.map Grid.ofRows
private theorem box27686_24_gram1477_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1477_run0 0 0 3 7 (31084252076401) false = box27686_24_gram1477_left := by decide +kernel

private def box27686_24_gram1477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1477_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram1477_right : Option (Grid 12) := box27686_24_gram1477_rightRows.map Grid.ofRows
private theorem box27686_24_gram1477_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1477_run0 0 0 3 7 (31084252076401) true = box27686_24_gram1477_right := by decide +kernel

private def box27686_24_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1477_left.bind (run row27686Orientation.signs 3 0x974140319173))).map Grid.toRows)
private def box27686_24_gram1478_run0 : Option (Grid 12) := box27686_24_gram1478_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1478_run0_eq : (box27686_24_gram1477_left.bind (run row27686Orientation.signs 3 0x974140319173)) = box27686_24_gram1478_run0 := by decide +kernel

private theorem box27686_24_gram1478_run : box27686_24_gram1477_left.bind (run row27686Orientation.signs 3 0x974140319173) = box27686_24_gram1478_run0 :=
  box27686_24_gram1478_run0_eq

private def box27686_24_gram1478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1478_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1478_left : Option (Grid 12) := box27686_24_gram1478_leftRows.map Grid.ofRows
private theorem box27686_24_gram1478_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1478_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1478_left := by decide +kernel

private def box27686_24_gram1478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1478_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1478_right : Option (Grid 12) := box27686_24_gram1478_rightRows.map Grid.ofRows
private theorem box27686_24_gram1478_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1478_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1478_right := by decide +kernel

private def box27686_24_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1478_left.bind (run row27686Orientation.signs 32 0xa094a0848493a98390738073a49073a8a38787a38793a983a341a4909840974084a797a387a380a387938493a983a07390739871a3414031a940974087a391739143a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1479_run0 : Option (Grid 12) := box27686_24_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1479_run0_eq : (box27686_24_gram1478_left.bind (run row27686Orientation.signs 32 0xa094a0848493a98390738073a49073a8a38787a38793a983a341a4909840974084a797a387a380a387938493a983a07390739871a3414031a940974087a391739143a471a37143717031)) = box27686_24_gram1479_run0 := by decide +kernel

private def box27686_24_gram1479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1479_run0.bind (run row27686Orientation.signs 5 0xa094a0848493a9839073))).map Grid.toRows)
private def box27686_24_gram1479_run32 : Option (Grid 12) := box27686_24_gram1479_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1479_run32_eq : (box27686_24_gram1479_run0.bind (run row27686Orientation.signs 5 0xa094a0848493a9839073)) = box27686_24_gram1479_run32 := by decide +kernel

private theorem box27686_24_gram1479_run : box27686_24_gram1478_left.bind (run row27686Orientation.signs 37 0xa094a0848493a98390738073a49073a8a38787a38793a983a341a4909840974084a797a387a380a387938493a983a07390739871a3414031a940974087a391739143a471a37143717031) = box27686_24_gram1479_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa094a0848493a98390738073a49073a8a38787a38793a983a341a4909840974084a797a387a380a387938493a983a07390739871a3414031a940974087a391739143a471a37143717031 box27686_24_gram1479_run0_eq (box27686_24_gram1479_run32_eq)

def box27686_24_gram1479 : Tree 12 := .close 37 0xa094a0848493a98390738073a49073a8a38787a38793a983a341a4909840974084a797a387a380a387938493a983a07390739871a3414031a940974087a391739143a471a37143717031
private theorem box27686_24_gram1479_checked : box27686_24_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1478_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1479_run (by decide +kernel)

private def box27686_24_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1478_right.bind (run row27686Orientation.signs 17 0xa940984084a787938493907380739871974087a3a073a34140319143a47143717031))).map Grid.toRows)
private def box27686_24_gram1480_run0 : Option (Grid 12) := box27686_24_gram1480_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1480_run0_eq : (box27686_24_gram1478_right.bind (run row27686Orientation.signs 17 0xa940984084a787938493907380739871974087a3a073a34140319143a47143717031)) = box27686_24_gram1480_run0 := by decide +kernel

private theorem box27686_24_gram1480_run : box27686_24_gram1478_right.bind (run row27686Orientation.signs 17 0xa940984084a787938493907380739871974087a3a073a34140319143a47143717031) = box27686_24_gram1480_run0 :=
  box27686_24_gram1480_run0_eq

private def box27686_24_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1480_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1480_left : Option (Grid 12) := box27686_24_gram1480_leftRows.map Grid.ofRows
private theorem box27686_24_gram1480_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1480_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1480_left := by decide +kernel

private def box27686_24_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1480_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1480_right : Option (Grid 12) := box27686_24_gram1480_rightRows.map Grid.ofRows
private theorem box27686_24_gram1480_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1480_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1480_right := by decide +kernel

private def box27686_24_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1480_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341))).map Grid.toRows)
private def box27686_24_gram1481_run0 : Option (Grid 12) := box27686_24_gram1481_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1481_run0_eq : (box27686_24_gram1480_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341)) = box27686_24_gram1481_run0 := by decide +kernel

private theorem box27686_24_gram1481_run : box27686_24_gram1480_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341) = box27686_24_gram1481_run0 :=
  box27686_24_gram1481_run0_eq

def box27686_24_gram1481 : Tree 12 := .close 4 0xa094a983a471a341
private theorem box27686_24_gram1481_checked : box27686_24_gram1481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1480_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1481_run (by decide +kernel)

private def box27686_24_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1480_right.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a341a490a94087a390a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_24_gram1482_run0 : Option (Grid 12) := box27686_24_gram1482_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1482_run0_eq : (box27686_24_gram1480_right.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a341a490a94087a390a3a983a073a471a051a341)) = box27686_24_gram1482_run0 := by decide +kernel

private theorem box27686_24_gram1482_run : box27686_24_gram1480_right.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a341a490a94087a390a3a983a073a471a051a341) = box27686_24_gram1482_run0 :=
  box27686_24_gram1482_run0_eq

def box27686_24_gram1482 : Tree 12 := .close 14 0x93a898a3a9839873a341a490a94087a390a3a983a073a471a051a341
private theorem box27686_24_gram1482_checked : box27686_24_gram1482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1480_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1482_run (by decide +kernel)

def box27686_24_gram1480 : Tree 12 := .split 17 0xa940984084a787938493907380739871974087a3a073a34140319143a47143717031 1 10 (128860601135484) box27686_24_gram1481 box27686_24_gram1482
private theorem box27686_24_gram1480_checked : box27686_24_gram1480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1478_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1480_run box27686_24_gram1480_left_eq box27686_24_gram1480_right_eq box27686_24_gram1481_checked box27686_24_gram1482_checked

def box27686_24_gram1478 : Tree 12 := .split 3 0x974140319173 1 7 (-106133392324147) box27686_24_gram1479 box27686_24_gram1480
private theorem box27686_24_gram1478_checked : box27686_24_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1477_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1478_run box27686_24_gram1478_left_eq box27686_24_gram1478_right_eq box27686_24_gram1479_checked box27686_24_gram1480_checked

private theorem box27686_24_gram1483_run : box27686_24_gram1477_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1477_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1477_right

private def box27686_24_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1477_right 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1483_left : Option (Grid 12) := box27686_24_gram1483_leftRows.map Grid.ofRows
private theorem box27686_24_gram1483_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1477_right 0 0 1 7 (-106133392324147) false = box27686_24_gram1483_left := by decide +kernel

private def box27686_24_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1477_right 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1483_right : Option (Grid 12) := box27686_24_gram1483_rightRows.map Grid.ofRows
private theorem box27686_24_gram1483_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1477_right 0 0 1 7 (-106133392324147) true = box27686_24_gram1483_right := by decide +kernel

private def box27686_24_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1483_left.bind (run row27686Orientation.signs 19 0xa0949074a98397839873a0739840974084a797a387a380a38493a3414031a940a47143717031))).map Grid.toRows)
private def box27686_24_gram1484_run0 : Option (Grid 12) := box27686_24_gram1484_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1484_run0_eq : (box27686_24_gram1483_left.bind (run row27686Orientation.signs 19 0xa0949074a98397839873a0739840974084a797a387a380a38493a3414031a940a47143717031)) = box27686_24_gram1484_run0 := by decide +kernel

private theorem box27686_24_gram1484_run : box27686_24_gram1483_left.bind (run row27686Orientation.signs 19 0xa0949074a98397839873a0739840974084a797a387a380a38493a3414031a940a47143717031) = box27686_24_gram1484_run0 :=
  box27686_24_gram1484_run0_eq

def box27686_24_gram1484 : Tree 12 := .close 19 0xa0949074a98397839873a0739840974084a797a387a380a38493a3414031a940a47143717031
private theorem box27686_24_gram1484_checked : box27686_24_gram1484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1483_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1484_run (by decide +kernel)

private def box27686_24_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1483_right.bind (run row27686Orientation.signs 19 0xa940974081939873907397409140981097a387a380a3a073a3414031a9409143a47143717031))).map Grid.toRows)
private def box27686_24_gram1485_run0 : Option (Grid 12) := box27686_24_gram1485_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1485_run0_eq : (box27686_24_gram1483_right.bind (run row27686Orientation.signs 19 0xa940974081939873907397409140981097a387a380a3a073a3414031a9409143a47143717031)) = box27686_24_gram1485_run0 := by decide +kernel

private theorem box27686_24_gram1485_run : box27686_24_gram1483_right.bind (run row27686Orientation.signs 19 0xa940974081939873907397409140981097a387a380a3a073a3414031a9409143a47143717031) = box27686_24_gram1485_run0 :=
  box27686_24_gram1485_run0_eq

private def box27686_24_gram1485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1485_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1485_left : Option (Grid 12) := box27686_24_gram1485_leftRows.map Grid.ofRows
private theorem box27686_24_gram1485_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1485_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1485_left := by decide +kernel

private def box27686_24_gram1485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1485_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1485_right : Option (Grid 12) := box27686_24_gram1485_rightRows.map Grid.ofRows
private theorem box27686_24_gram1485_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1485_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1485_right := by decide +kernel

private def box27686_24_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1485_left.bind (run row27686Orientation.signs 7 0xa974a493a983978387a1a471a341))).map Grid.toRows)
private def box27686_24_gram1486_run0 : Option (Grid 12) := box27686_24_gram1486_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1486_run0_eq : (box27686_24_gram1485_left.bind (run row27686Orientation.signs 7 0xa974a493a983978387a1a471a341)) = box27686_24_gram1486_run0 := by decide +kernel

private theorem box27686_24_gram1486_run : box27686_24_gram1485_left.bind (run row27686Orientation.signs 7 0xa974a493a983978387a1a471a341) = box27686_24_gram1486_run0 :=
  box27686_24_gram1486_run0_eq

def box27686_24_gram1486 : Tree 12 := .close 7 0xa974a493a983978387a1a471a341
private theorem box27686_24_gram1486_checked : box27686_24_gram1486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1485_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1486_run (by decide +kernel)

private def box27686_24_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1485_right.bind (run row27686Orientation.signs 6 0xa09490a3a983a471a051a341))).map Grid.toRows)
private def box27686_24_gram1487_run0 : Option (Grid 12) := box27686_24_gram1487_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1487_run0_eq : (box27686_24_gram1485_right.bind (run row27686Orientation.signs 6 0xa09490a3a983a471a051a341)) = box27686_24_gram1487_run0 := by decide +kernel

private theorem box27686_24_gram1487_run : box27686_24_gram1485_right.bind (run row27686Orientation.signs 6 0xa09490a3a983a471a051a341) = box27686_24_gram1487_run0 :=
  box27686_24_gram1487_run0_eq

def box27686_24_gram1487 : Tree 12 := .close 6 0xa09490a3a983a471a051a341
private theorem box27686_24_gram1487_checked : box27686_24_gram1487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1485_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1487_run (by decide +kernel)

def box27686_24_gram1485 : Tree 12 := .split 19 0xa940974081939873907397409140981097a387a380a3a073a3414031a9409143a47143717031 1 10 (128860601135484) box27686_24_gram1486 box27686_24_gram1487
private theorem box27686_24_gram1485_checked : box27686_24_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1483_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1485_run box27686_24_gram1485_left_eq box27686_24_gram1485_right_eq box27686_24_gram1486_checked box27686_24_gram1487_checked

def box27686_24_gram1483 : Tree 12 := .split 0 0x0 1 7 (-106133392324147) box27686_24_gram1484 box27686_24_gram1485
private theorem box27686_24_gram1483_checked : box27686_24_gram1483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1477_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1483_run box27686_24_gram1483_left_eq box27686_24_gram1483_right_eq box27686_24_gram1484_checked box27686_24_gram1485_checked

def box27686_24_gram1477 : Tree 12 := .split 3 0xa051507375a1 3 7 (31084252076401) box27686_24_gram1478 box27686_24_gram1483
theorem box27686_24_gram1477_checked : box27686_24_gram1477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1476_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1477_run box27686_24_gram1477_left_eq box27686_24_gram1477_right_eq box27686_24_gram1478_checked box27686_24_gram1483_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
