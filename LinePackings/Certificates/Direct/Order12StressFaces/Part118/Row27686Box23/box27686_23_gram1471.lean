module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1470_left.bind (run row27686Orientation.signs 11 0x4351a941954132105073a47154716371327197317031))).map Grid.toRows)
private def box27686_23_gram1471_run0 : Option (Grid 12) := box27686_23_gram1471_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1471_run0_eq : (box27686_23_gram1470_left.bind (run row27686Orientation.signs 11 0x4351a941954132105073a47154716371327197317031)) = box27686_23_gram1471_run0 := by decide +kernel

private theorem box27686_23_gram1471_run : box27686_23_gram1470_left.bind (run row27686Orientation.signs 11 0x4351a941954132105073a47154716371327197317031) = box27686_23_gram1471_run0 :=
  box27686_23_gram1471_run0_eq

private def box27686_23_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1471_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
private def box27686_23_gram1471_left : Option (Grid 12) := box27686_23_gram1471_leftRows.map Grid.ofRows
private theorem box27686_23_gram1471_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1471_run0 0 0 1 10 (139903880076989) false = box27686_23_gram1471_left := by decide +kernel

private def box27686_23_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1471_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
private def box27686_23_gram1471_right : Option (Grid 12) := box27686_23_gram1471_rightRows.map Grid.ofRows
private theorem box27686_23_gram1471_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1471_run0 0 0 1 10 (139903880076989) true = box27686_23_gram1471_right := by decide +kernel

private def box27686_23_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1471_left.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_23_gram1472_run0 : Option (Grid 12) := box27686_23_gram1472_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1472_run0_eq : (box27686_23_gram1471_left.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_23_gram1472_run0 := by decide +kernel

private theorem box27686_23_gram1472_run : box27686_23_gram1471_left.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_23_gram1472_run0 :=
  box27686_23_gram1472_run0_eq

private def box27686_23_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1472_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram1472_left : Option (Grid 12) := box27686_23_gram1472_leftRows.map Grid.ofRows
private theorem box27686_23_gram1472_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1472_run0 0 0 3 7 (54350821577073) false = box27686_23_gram1472_left := by decide +kernel

private def box27686_23_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1472_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram1472_right : Option (Grid 12) := box27686_23_gram1472_rightRows.map Grid.ofRows
private theorem box27686_23_gram1472_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1472_run0 0 0 3 7 (54350821577073) true = box27686_23_gram1472_right := by decide +kernel

private theorem box27686_23_gram1473_run : box27686_23_gram1472_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1472_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1472_left

private def box27686_23_gram1473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1472_left 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1473_left : Option (Grid 12) := box27686_23_gram1473_leftRows.map Grid.ofRows
private theorem box27686_23_gram1473_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1472_left 0 0 1 7 (-105745263104633) false = box27686_23_gram1473_left := by decide +kernel

private def box27686_23_gram1473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1472_left 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1473_right : Option (Grid 12) := box27686_23_gram1473_rightRows.map Grid.ofRows
private theorem box27686_23_gram1473_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1472_left 0 0 1 7 (-105745263104633) true = box27686_23_gram1473_right := by decide +kernel

private def box27686_23_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1473_left.bind (run row27686Orientation.signs 26 0xa094a9839073a341a4909740a398a9839783987390739870a940974087a380a3a0737051a34150314031a4715371437175317031))).map Grid.toRows)
private def box27686_23_gram1474_run0 : Option (Grid 12) := box27686_23_gram1474_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1474_run0_eq : (box27686_23_gram1473_left.bind (run row27686Orientation.signs 26 0xa094a9839073a341a4909740a398a9839783987390739870a940974087a380a3a0737051a34150314031a4715371437175317031)) = box27686_23_gram1474_run0 := by decide +kernel

private theorem box27686_23_gram1474_run : box27686_23_gram1473_left.bind (run row27686Orientation.signs 26 0xa094a9839073a341a4909740a398a9839783987390739870a940974087a380a3a0737051a34150314031a4715371437175317031) = box27686_23_gram1474_run0 :=
  box27686_23_gram1474_run0_eq

def box27686_23_gram1474 : Tree 12 := .close 26 0xa094a9839073a341a4909740a398a9839783987390739870a940974087a380a3a0737051a34150314031a4715371437175317031
private theorem box27686_23_gram1474_checked : box27686_23_gram1474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1473_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1474_run (by decide +kernel)

private def box27686_23_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1473_right.bind (run row27686Orientation.signs 29 0x93a8a387987387a18741a94097408193a9839173a084917484939783987390738073987184719740914084a787a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_23_gram1475_run0 : Option (Grid 12) := box27686_23_gram1475_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1475_run0_eq : (box27686_23_gram1473_right.bind (run row27686Orientation.signs 29 0x93a8a387987387a18741a94097408193a9839173a084917484939783987390738073987184719740914084a787a3a073a3414031a47143717031)) = box27686_23_gram1475_run0 := by decide +kernel

private theorem box27686_23_gram1475_run : box27686_23_gram1473_right.bind (run row27686Orientation.signs 29 0x93a8a387987387a18741a94097408193a9839173a084917484939783987390738073987184719740914084a787a3a073a3414031a47143717031) = box27686_23_gram1475_run0 :=
  box27686_23_gram1475_run0_eq

def box27686_23_gram1475 : Tree 12 := .close 29 0x93a8a387987387a18741a94097408193a9839173a084917484939783987390738073987184719740914084a787a3a073a3414031a47143717031
private theorem box27686_23_gram1475_checked : box27686_23_gram1475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1473_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1475_run (by decide +kernel)

def box27686_23_gram1473 : Tree 12 := .split 0 0x0 1 7 (-105745263104633) box27686_23_gram1474 box27686_23_gram1475
private theorem box27686_23_gram1473_checked : box27686_23_gram1473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1472_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1473_run box27686_23_gram1473_left_eq box27686_23_gram1473_right_eq box27686_23_gram1474_checked box27686_23_gram1475_checked

private def box27686_23_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1472_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_23_gram1476_run0 : Option (Grid 12) := box27686_23_gram1476_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1476_run0_eq : (box27686_23_gram1472_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_23_gram1476_run0 := by decide +kernel

private theorem box27686_23_gram1476_run : box27686_23_gram1472_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_23_gram1476_run0 :=
  box27686_23_gram1476_run0_eq

private def box27686_23_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1476_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1476_left : Option (Grid 12) := box27686_23_gram1476_leftRows.map Grid.ofRows
private theorem box27686_23_gram1476_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1476_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram1476_left := by decide +kernel

private def box27686_23_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1476_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1476_right : Option (Grid 12) := box27686_23_gram1476_rightRows.map Grid.ofRows
private theorem box27686_23_gram1476_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1476_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram1476_right := by decide +kernel

private def box27686_23_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1476_left.bind (run row27686Orientation.signs 32 0x978397419130981090a8987590a4917497a387a380a3a983a0739073987195718571a471a451a051a3415431403187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031))).map Grid.toRows)
private def box27686_23_gram1477_run0 : Option (Grid 12) := box27686_23_gram1477_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1477_run0_eq : (box27686_23_gram1476_left.bind (run row27686Orientation.signs 32 0x978397419130981090a8987590a4917497a387a380a3a983a0739073987195718571a471a451a051a3415431403187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031)) = box27686_23_gram1477_run0 := by decide +kernel

private def box27686_23_gram1477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1477_run0.bind (run row27686Orientation.signs 8 0x978397419130981090a8987590a49174))).map Grid.toRows)
private def box27686_23_gram1477_run32 : Option (Grid 12) := box27686_23_gram1477_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1477_run32_eq : (box27686_23_gram1477_run0.bind (run row27686Orientation.signs 8 0x978397419130981090a8987590a49174)) = box27686_23_gram1477_run32 := by decide +kernel

private theorem box27686_23_gram1477_run : box27686_23_gram1476_left.bind (run row27686Orientation.signs 40 0x978397419130981090a8987590a4917497a387a380a3a983a0739073987195718571a471a451a051a3415431403187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031) = box27686_23_gram1477_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x978397419130981090a8987590a4917497a387a380a3a983a0739073987195718571a471a451a051a3415431403187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031 box27686_23_gram1477_run0_eq (box27686_23_gram1477_run32_eq)

def box27686_23_gram1477 : Tree 12 := .close 40 0x978397419130981090a8987590a4917497a387a380a3a983a0739073987195718571a471a451a051a3415431403187a0a9409740a375a1759173a0738073914375a1a471a37153714371705175317031
private theorem box27686_23_gram1477_checked : box27686_23_gram1477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1476_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1477_run (by decide +kernel)

private def box27686_23_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1476_right.bind (run row27686Orientation.signs 16 0x98a0a94098408493a9838073984084a787a38493a0738073a341a47143717031))).map Grid.toRows)
private def box27686_23_gram1478_run0 : Option (Grid 12) := box27686_23_gram1478_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1478_run0_eq : (box27686_23_gram1476_right.bind (run row27686Orientation.signs 16 0x98a0a94098408493a9838073984084a787a38493a0738073a341a47143717031)) = box27686_23_gram1478_run0 := by decide +kernel

private theorem box27686_23_gram1478_run : box27686_23_gram1476_right.bind (run row27686Orientation.signs 16 0x98a0a94098408493a9838073984084a787a38493a0738073a341a47143717031) = box27686_23_gram1478_run0 :=
  box27686_23_gram1478_run0_eq

private def box27686_23_gram1478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1478_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1478_left : Option (Grid 12) := box27686_23_gram1478_leftRows.map Grid.ofRows
private theorem box27686_23_gram1478_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1478_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1478_left := by decide +kernel

private def box27686_23_gram1478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1478_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1478_right : Option (Grid 12) := box27686_23_gram1478_rightRows.map Grid.ofRows
private theorem box27686_23_gram1478_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1478_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1478_right := by decide +kernel

private def box27686_23_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1478_left.bind (run row27686Orientation.signs 5 0xa094a983a471a051a341))).map Grid.toRows)
private def box27686_23_gram1479_run0 : Option (Grid 12) := box27686_23_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1479_run0_eq : (box27686_23_gram1478_left.bind (run row27686Orientation.signs 5 0xa094a983a471a051a341)) = box27686_23_gram1479_run0 := by decide +kernel

private theorem box27686_23_gram1479_run : box27686_23_gram1478_left.bind (run row27686Orientation.signs 5 0xa094a983a471a051a341) = box27686_23_gram1479_run0 :=
  box27686_23_gram1479_run0_eq

def box27686_23_gram1479 : Tree 12 := .close 5 0xa094a983a471a051a341
private theorem box27686_23_gram1479_checked : box27686_23_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1478_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1479_run (by decide +kernel)

private def box27686_23_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1478_right.bind (run row27686Orientation.signs 13 0x93a898a3a983a34198a0a490a94090a380a3a983a073a051a341))).map Grid.toRows)
private def box27686_23_gram1480_run0 : Option (Grid 12) := box27686_23_gram1480_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1480_run0_eq : (box27686_23_gram1478_right.bind (run row27686Orientation.signs 13 0x93a898a3a983a34198a0a490a94090a380a3a983a073a051a341)) = box27686_23_gram1480_run0 := by decide +kernel

private theorem box27686_23_gram1480_run : box27686_23_gram1478_right.bind (run row27686Orientation.signs 13 0x93a898a3a983a34198a0a490a94090a380a3a983a073a051a341) = box27686_23_gram1480_run0 :=
  box27686_23_gram1480_run0_eq

def box27686_23_gram1480 : Tree 12 := .close 13 0x93a898a3a983a34198a0a490a94090a380a3a983a073a051a341
private theorem box27686_23_gram1480_checked : box27686_23_gram1480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1478_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1480_run (by decide +kernel)

def box27686_23_gram1478 : Tree 12 := .split 16 0x98a0a94098408493a9838073984084a787a38493a0738073a341a47143717031 1 10 (128517674419536) box27686_23_gram1479 box27686_23_gram1480
private theorem box27686_23_gram1478_checked : box27686_23_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1476_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1478_run box27686_23_gram1478_left_eq box27686_23_gram1478_right_eq box27686_23_gram1479_checked box27686_23_gram1480_checked

def box27686_23_gram1476 : Tree 12 := .split 2 0x40314371 1 7 (-105745263104633) box27686_23_gram1477 box27686_23_gram1478
private theorem box27686_23_gram1476_checked : box27686_23_gram1476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1472_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1476_run box27686_23_gram1476_left_eq box27686_23_gram1476_right_eq box27686_23_gram1477_checked box27686_23_gram1478_checked

def box27686_23_gram1472 : Tree 12 := .split 2 0x75a1a051 3 7 (54350821577073) box27686_23_gram1473 box27686_23_gram1476
private theorem box27686_23_gram1472_checked : box27686_23_gram1472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1471_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1472_run box27686_23_gram1472_left_eq box27686_23_gram1472_right_eq box27686_23_gram1473_checked box27686_23_gram1476_checked

private def box27686_23_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1471_right.bind (run row27686Orientation.signs 3 0x75a1a471a051))).map Grid.toRows)
private def box27686_23_gram1481_run0 : Option (Grid 12) := box27686_23_gram1481_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1481_run0_eq : (box27686_23_gram1471_right.bind (run row27686Orientation.signs 3 0x75a1a471a051)) = box27686_23_gram1481_run0 := by decide +kernel

private theorem box27686_23_gram1481_run : box27686_23_gram1471_right.bind (run row27686Orientation.signs 3 0x75a1a471a051) = box27686_23_gram1481_run0 :=
  box27686_23_gram1481_run0_eq

private def box27686_23_gram1481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1481_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram1481_left : Option (Grid 12) := box27686_23_gram1481_leftRows.map Grid.ofRows
private theorem box27686_23_gram1481_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1481_run0 0 0 3 7 (54350821577073) false = box27686_23_gram1481_left := by decide +kernel

private def box27686_23_gram1481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1481_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram1481_right : Option (Grid 12) := box27686_23_gram1481_rightRows.map Grid.ofRows
private theorem box27686_23_gram1481_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1481_run0 0 0 3 7 (54350821577073) true = box27686_23_gram1481_right := by decide +kernel

private def box27686_23_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1481_left.bind (run row27686Orientation.signs 19 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a341403143717031))).map Grid.toRows)
private def box27686_23_gram1482_run0 : Option (Grid 12) := box27686_23_gram1482_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1482_run0_eq : (box27686_23_gram1481_left.bind (run row27686Orientation.signs 19 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a341403143717031)) = box27686_23_gram1482_run0 := by decide +kernel

private theorem box27686_23_gram1482_run : box27686_23_gram1481_left.bind (run row27686Orientation.signs 19 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a341403143717031) = box27686_23_gram1482_run0 :=
  box27686_23_gram1482_run0_eq

private def box27686_23_gram1482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1482_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1482_left : Option (Grid 12) := box27686_23_gram1482_leftRows.map Grid.ofRows
private theorem box27686_23_gram1482_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1482_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1482_left := by decide +kernel

private def box27686_23_gram1482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1482_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1482_right : Option (Grid 12) := box27686_23_gram1482_rightRows.map Grid.ofRows
private theorem box27686_23_gram1482_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1482_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1482_right := by decide +kernel

private def box27686_23_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1482_left.bind (run row27686Orientation.signs 16 0x84a787a38493a2738073a341403132a087a3a273435132a075a154a1a471a051))).map Grid.toRows)
private def box27686_23_gram1483_run0 : Option (Grid 12) := box27686_23_gram1483_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1483_run0_eq : (box27686_23_gram1482_left.bind (run row27686Orientation.signs 16 0x84a787a38493a2738073a341403132a087a3a273435132a075a154a1a471a051)) = box27686_23_gram1483_run0 := by decide +kernel

private theorem box27686_23_gram1483_run : box27686_23_gram1482_left.bind (run row27686Orientation.signs 16 0x84a787a38493a2738073a341403132a087a3a273435132a075a154a1a471a051) = box27686_23_gram1483_run0 :=
  box27686_23_gram1483_run0_eq

private def box27686_23_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1483_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1483_left : Option (Grid 12) := box27686_23_gram1483_leftRows.map Grid.ofRows
private theorem box27686_23_gram1483_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1483_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram1483_left := by decide +kernel

private def box27686_23_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1483_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1483_right : Option (Grid 12) := box27686_23_gram1483_rightRows.map Grid.ofRows
private theorem box27686_23_gram1483_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1483_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram1483_right := by decide +kernel

private def box27686_23_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1483_left.bind (run row27686Orientation.signs 16 0xa174a493a983a34198a0a9409840a375a073807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_23_gram1484_run0 : Option (Grid 12) := box27686_23_gram1484_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1484_run0_eq : (box27686_23_gram1483_left.bind (run row27686Orientation.signs 16 0xa174a493a983a34198a0a9409840a375a073807375a1a4715371437175317031)) = box27686_23_gram1484_run0 := by decide +kernel

private theorem box27686_23_gram1484_run : box27686_23_gram1483_left.bind (run row27686Orientation.signs 16 0xa174a493a983a34198a0a9409840a375a073807375a1a4715371437175317031) = box27686_23_gram1484_run0 :=
  box27686_23_gram1484_run0_eq

def box27686_23_gram1484 : Tree 12 := .close 16 0xa174a493a983a34198a0a9409840a375a073807375a1a4715371437175317031
private theorem box27686_23_gram1484_checked : box27686_23_gram1484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1483_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1484_run (by decide +kernel)

private def box27686_23_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1483_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b78132a0b7a8b398b19852b6b26598a3b2a3ba938793b193ba83b573a2735273b79292a032a0a9409740b39898a390a381939873a273917332a0a490a9409740917497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787a38493a2739273a073807375a1a471a37153714371703132a09840))).map Grid.toRows)
private def box27686_23_gram1485_run0 : Option (Grid 12) := box27686_23_gram1485_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1485_run0_eq : (box27686_23_gram1483_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b78132a0b7a8b398b19852b6b26598a3b2a3ba938793b193ba83b573a2735273b79292a032a0a9409740b39898a390a381939873a273917332a0a490a9409740917497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787a38493a2739273a073807375a1a471a37153714371703132a09840)) = box27686_23_gram1485_run0 := by decide +kernel

private def box27686_23_gram1485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1485_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b78132a0b7a8b398b19852b6b26598a3b2a3ba938793b193ba83b573a2735273b79292a032a0a9409740b39898a390a381939873a273917332a0a490))).map Grid.toRows)
private def box27686_23_gram1485_run32 : Option (Grid 12) := box27686_23_gram1485_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1485_run32_eq : (box27686_23_gram1485_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b78132a0b7a8b398b19852b6b26598a3b2a3ba938793b193ba83b573a2735273b79292a032a0a9409740b39898a390a381939873a273917332a0a490)) = box27686_23_gram1485_run32 := by decide +kernel

private def box27686_23_gram1485_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1485_run32.bind (run row27686Orientation.signs 4 0xb265b573b2735273))).map Grid.toRows)
private def box27686_23_gram1485_run64 : Option (Grid 12) := box27686_23_gram1485_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1485_run64_eq : (box27686_23_gram1485_run32.bind (run row27686Orientation.signs 4 0xb265b573b2735273)) = box27686_23_gram1485_run64 := by decide +kernel

private theorem box27686_23_gram1485_run : box27686_23_gram1483_right.bind (run row27686Orientation.signs 68 0xb265b573b2735273b753b562b78132a0b7a8b398b19852b6b26598a3b2a3ba938793b193ba83b573a2735273b79292a032a0a9409740b39898a390a381939873a273917332a0a490a9409740917497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787a38493a2739273a073807375a1a471a37153714371703132a09840) = box27686_23_gram1485_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb265b573b2735273b753b562b78132a0b7a8b398b19852b6b26598a3b2a3ba938793b193ba83b573a2735273b79292a032a0a9409740b39898a390a381939873a273917332a0a490a9409740917497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787a38493a2739273a073807375a1a471a37153714371703132a09840 box27686_23_gram1485_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb265b573b2735273b753b562b78132a0b7a8b398b19852b6b26598a3b2a3ba938793b193ba83b573a2735273b79292a032a0a9409740b39898a390a381939873a273917332a0a490 box27686_23_gram1485_run32_eq (box27686_23_gram1485_run64_eq))

def box27686_23_gram1485 : Tree 12 := .close 68 0xb265b573b2735273b753b562b78132a0b7a8b398b19852b6b26598a3b2a3ba938793b193ba83b573a2735273b79292a032a0a9409740b39898a390a381939873a273917332a0a490a9409740917497a387a390a3a983a273a07353717051a3415031403132a0a940984084a787a38493a2739273a073807375a1a471a37153714371703132a09840
private theorem box27686_23_gram1485_checked : box27686_23_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1483_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1485_run (by decide +kernel)

def box27686_23_gram1483 : Tree 12 := .split 16 0x84a787a38493a2738073a341403132a087a3a273435132a075a154a1a471a051 1 7 (-105745263104633) box27686_23_gram1484 box27686_23_gram1485
private theorem box27686_23_gram1483_checked : box27686_23_gram1483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1482_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1483_run box27686_23_gram1483_left_eq box27686_23_gram1483_right_eq box27686_23_gram1484_checked box27686_23_gram1485_checked

private def box27686_23_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1482_right.bind (run row27686Orientation.signs 32 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a940974091a561a590a39573a273217376a2a62132a061a5a2732173a62132a0a94061a5a67575a3a273217363725371a62132a0a2732173403132a043a787a390a370a3a273a34132a0a9409840974061a5a67575a38493a273a073807353714351a341403132a0984084a743a787a380a370a3a273a07375a154a1a471a051a34132a0))).map Grid.toRows)
private def box27686_23_gram1486_run0 : Option (Grid 12) := box27686_23_gram1486_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1486_run0_eq : (box27686_23_gram1482_right.bind (run row27686Orientation.signs 32 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a940974091a561a590a39573a273217376a2a62132a061a5a2732173a62132a0a94061a5a67575a3a273217363725371a62132a0a2732173403132a043a787a390a370a3a273a34132a0a9409840974061a5a67575a38493a273a073807353714351a341403132a0984084a743a787a380a370a3a273a07375a154a1a471a051a34132a0)) = box27686_23_gram1486_run0 := by decide +kernel

private def box27686_23_gram1486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1486_run0.bind (run row27686Orientation.signs 32 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a940974091a561a590a39573a273217376a2a62132a061a5a2732173a62132a0a94061a5a67575a3a273217363725371a62132a0a2732173403132a043a787a390a370a3))).map Grid.toRows)
private def box27686_23_gram1486_run32 : Option (Grid 12) := box27686_23_gram1486_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1486_run32_eq : (box27686_23_gram1486_run0.bind (run row27686Orientation.signs 32 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a940974091a561a590a39573a273217376a2a62132a061a5a2732173a62132a0a94061a5a67575a3a273217363725371a62132a0a2732173403132a043a787a390a370a3)) = box27686_23_gram1486_run32 := by decide +kernel

private def box27686_23_gram1486_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1486_run32.bind (run row27686Orientation.signs 32 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a9409740))).map Grid.toRows)
private def box27686_23_gram1486_run64 : Option (Grid 12) := box27686_23_gram1486_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1486_run64_eq : (box27686_23_gram1486_run32.bind (run row27686Orientation.signs 32 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a9409740)) = box27686_23_gram1486_run64 := by decide +kernel

private def box27686_23_gram1486_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1486_run64.bind (run row27686Orientation.signs 19 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a621862176216321))).map Grid.toRows)
private def box27686_23_gram1486_run96 : Option (Grid 12) := box27686_23_gram1486_run96Rows.map Grid.ofRows
private theorem box27686_23_gram1486_run96_eq : (box27686_23_gram1486_run64.bind (run row27686Orientation.signs 19 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a621862176216321)) = box27686_23_gram1486_run96 := by decide +kernel

private theorem box27686_23_gram1486_run : box27686_23_gram1482_right.bind (run row27686Orientation.signs 115 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a940974091a561a590a39573a273217376a2a62132a061a5a2732173a62132a0a94061a5a67575a3a273217363725371a62132a0a2732173403132a043a787a390a370a3a273a34132a0a9409840974061a5a67575a38493a273a073807353714351a341403132a0984084a743a787a380a370a3a273a07375a154a1a471a051a34132a0) = box27686_23_gram1486_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a940974091a561a590a39573a273217376a2a62132a061a5a2732173a62132a0a94061a5a67575a3a273217363725371a62132a0a2732173403132a043a787a390a370a3a273a34132a0a9409840974061a5a67575a38493a273a073807353714351a341403132a0984084a743a787a380a370a3a273a07375a154a1a471a051a34132a0 box27686_23_gram1486_run0_eq (run_from_eq row27686Orientation.signs 32 51 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a940974091a561a590a39573a273217376a2a62132a061a5a2732173a62132a0a94061a5a67575a3a273217363725371a62132a0a2732173403132a043a787a390a370a3 box27686_23_gram1486_run32_eq (run_from_eq row27686Orientation.signs 32 19 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a9409740 box27686_23_gram1486_run64_eq (box27686_23_gram1486_run96_eq)))

def box27686_23_gram1486 : Tree 12 := .close 115 0xa963a65363a996b898b6a9839673a6218621632186b996b898b661a59673a62186217621632186b996b861a5819398739673a27382732173a62186217621632132a0a940974086b961a596a390a381939873a273827321739671a6217621632132a0a940974091a561a590a39573a273217376a2a62132a061a5a2732173a62132a0a94061a5a67575a3a273217363725371a62132a0a2732173403132a043a787a390a370a3a273a34132a0a9409840974061a5a67575a38493a273a073807353714351a341403132a0984084a743a787a380a370a3a273a07375a154a1a471a051a34132a0
private theorem box27686_23_gram1486_checked : box27686_23_gram1486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1482_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1486_run (by decide +kernel)

def box27686_23_gram1482 : Tree 12 := .split 19 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a0a2739173a073a341403143717031 1 10 (151290085734442) box27686_23_gram1483 box27686_23_gram1486
private theorem box27686_23_gram1482_checked : box27686_23_gram1482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1481_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1482_run box27686_23_gram1482_left_eq box27686_23_gram1482_right_eq box27686_23_gram1483_checked box27686_23_gram1486_checked

private def box27686_23_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1481_right.bind (run row27686Orientation.signs 19 0xa273321021303210a34121303210435150312130a37591735471637153714371327175317031))).map Grid.toRows)
private def box27686_23_gram1487_run0 : Option (Grid 12) := box27686_23_gram1487_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1487_run0_eq : (box27686_23_gram1481_right.bind (run row27686Orientation.signs 19 0xa273321021303210a34121303210435150312130a37591735471637153714371327175317031)) = box27686_23_gram1487_run0 := by decide +kernel

private theorem box27686_23_gram1487_run : box27686_23_gram1481_right.bind (run row27686Orientation.signs 19 0xa273321021303210a34121303210435150312130a37591735471637153714371327175317031) = box27686_23_gram1487_run0 :=
  box27686_23_gram1487_run0_eq

private def box27686_23_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1487_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1487_left : Option (Grid 12) := box27686_23_gram1487_leftRows.map Grid.ofRows
private theorem box27686_23_gram1487_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1487_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1487_left := by decide +kernel

private def box27686_23_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1487_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1487_right : Option (Grid 12) := box27686_23_gram1487_rightRows.map Grid.ofRows
private theorem box27686_23_gram1487_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1487_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1487_right := by decide +kernel

private def box27686_23_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1487_left.bind (run row27686Orientation.signs 32 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073a653635253714031a62132a0a490a9409740213043a791a5a675a37587a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a370a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a38493a983a2739273a07353714351a34132a0a37575a154a1a471a051))).map Grid.toRows)
private def box27686_23_gram1488_run0 : Option (Grid 12) := box27686_23_gram1488_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1488_run0_eq : (box27686_23_gram1487_left.bind (run row27686Orientation.signs 32 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073a653635253714031a62132a0a490a9409740213043a791a5a675a37587a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a370a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a38493a983a2739273a07353714351a34132a0a37575a154a1a471a051)) = box27686_23_gram1488_run0 := by decide +kernel

private def box27686_23_gram1488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1488_run0.bind (run row27686Orientation.signs 32 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073a653635253714031a62132a0a490a9409740213043a791a5a675a37587a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130))).map Grid.toRows)
private def box27686_23_gram1488_run32 : Option (Grid 12) := box27686_23_gram1488_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1488_run32_eq : (box27686_23_gram1488_run0.bind (run row27686Orientation.signs 32 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073a653635253714031a62132a0a490a9409740213043a791a5a675a37587a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130)) = box27686_23_gram1488_run32 := by decide +kernel

private def box27686_23_gram1488_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1488_run32.bind (run row27686Orientation.signs 32 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073))).map Grid.toRows)
private def box27686_23_gram1488_run64 : Option (Grid 12) := box27686_23_gram1488_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1488_run64_eq : (box27686_23_gram1488_run32.bind (run row27686Orientation.signs 32 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073)) = box27686_23_gram1488_run64 := by decide +kernel

private def box27686_23_gram1488_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1488_run64.bind (run row27686Orientation.signs 25 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a3))).map Grid.toRows)
private def box27686_23_gram1488_run96 : Option (Grid 12) := box27686_23_gram1488_run96Rows.map Grid.ofRows
private theorem box27686_23_gram1488_run96_eq : (box27686_23_gram1488_run64.bind (run row27686Orientation.signs 25 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a3)) = box27686_23_gram1488_run96 := by decide +kernel

private theorem box27686_23_gram1488_run : box27686_23_gram1487_left.bind (run row27686Orientation.signs 121 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073a653635253714031a62132a0a490a9409740213043a791a5a675a37587a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a370a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a38493a983a2739273a07353714351a34132a0a37575a154a1a471a051) = box27686_23_gram1488_run96 :=
  run_from_eq row27686Orientation.signs 32 89 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073a653635253714031a62132a0a490a9409740213043a791a5a675a37587a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a370a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a38493a983a2739273a07353714351a34132a0a37575a154a1a471a051 box27686_23_gram1488_run0_eq (run_from_eq row27686Orientation.signs 32 57 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073a653635253714031a62132a0a490a9409740213043a791a5a675a37587a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130 box27686_23_gram1488_run32_eq (run_from_eq row27686Orientation.signs 32 25 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073 box27686_23_gram1488_run64_eq (box27686_23_gram1488_run96_eq)))

def box27686_23_gram1488 : Tree 12 := .close 121 0x529696a395a392a3a693a983a2735273a653a3828261632182a032a0a940213086b963a996b896a561a5a37595a375a390a38193a9839573a273807353714031a621862198a082a032a0a490a940213086b943a791a561a5a37587a396a395a375a390a38193a9839873a2738273a0738073a653635253714031a62132a0a490a9409740213043a791a5a675a37587a395a375a390a370a38793a9839573a273527363726152537132a0a490a94097402130a37575a390a370a3a983a2735273a073a341403198a032a0a940984084a7a37587a380a38493a983a2739273a07353714351a34132a0a37575a154a1a471a051
private theorem box27686_23_gram1488_checked : box27686_23_gram1488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1487_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1488_run (by decide +kernel)

private def box27686_23_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1487_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_23_gram1489_run0 : Option (Grid 12) := box27686_23_gram1489_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1489_run0_eq : (box27686_23_gram1487_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_23_gram1489_run0 := by decide +kernel

private theorem box27686_23_gram1489_run : box27686_23_gram1487_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_23_gram1489_run0 :=
  box27686_23_gram1489_run0_eq

def box27686_23_gram1489 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_23_gram1489_checked : box27686_23_gram1489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1487_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1489_run (by decide +kernel)

def box27686_23_gram1487 : Tree 12 := .split 19 0xa273321021303210a34121303210435150312130a37591735471637153714371327175317031 1 10 (151290085734442) box27686_23_gram1488 box27686_23_gram1489
private theorem box27686_23_gram1487_checked : box27686_23_gram1487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1481_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1487_run box27686_23_gram1487_left_eq box27686_23_gram1487_right_eq box27686_23_gram1488_checked box27686_23_gram1489_checked

def box27686_23_gram1481 : Tree 12 := .split 3 0x75a1a471a051 3 7 (54350821577073) box27686_23_gram1482 box27686_23_gram1487
private theorem box27686_23_gram1481_checked : box27686_23_gram1481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1471_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1481_run box27686_23_gram1481_left_eq box27686_23_gram1481_right_eq box27686_23_gram1482_checked box27686_23_gram1487_checked

def box27686_23_gram1471 : Tree 12 := .split 11 0x4351a941954132105073a47154716371327197317031 1 10 (139903880076989) box27686_23_gram1472 box27686_23_gram1481
theorem box27686_23_gram1471_checked : box27686_23_gram1471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1470_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1471_run box27686_23_gram1471_left_eq box27686_23_gram1471_right_eq box27686_23_gram1472_checked box27686_23_gram1481_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
