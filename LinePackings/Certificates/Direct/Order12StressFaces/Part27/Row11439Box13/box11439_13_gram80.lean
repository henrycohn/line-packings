module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.Bounds

/-! # Gram checks for row 11439 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_13_gram80_run : box11439_13_gram0_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram0_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram0_right

private def box11439_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram0_right 0 0 3 5 (-115222726326348) false).map Grid.toRows)
private def box11439_13_gram80_left : Option (Grid 12) := box11439_13_gram80_leftRows.map Grid.ofRows
private theorem box11439_13_gram80_left_eq : splitChild? row11439Orientation.signs box11439_13_gram0_right 0 0 3 5 (-115222726326348) false = box11439_13_gram80_left := by decide +kernel

private def box11439_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram0_right 0 0 3 5 (-115222726326348) true).map Grid.toRows)
private def box11439_13_gram80_right : Option (Grid 12) := box11439_13_gram80_rightRows.map Grid.ofRows
private theorem box11439_13_gram80_right_eq : splitChild? row11439Orientation.signs box11439_13_gram0_right 0 0 3 5 (-115222726326348) true = box11439_13_gram80_right := by decide +kernel

private def box11439_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram80_left.bind (run row11439Orientation.signs 24 0xa1838143a152a342513232412140213043204210a243324140314021213043204210324140312130321043a542532153))).map Grid.toRows)
private def box11439_13_gram81_run0 : Option (Grid 12) := box11439_13_gram81_run0Rows.map Grid.ofRows
private theorem box11439_13_gram81_run0_eq : (box11439_13_gram80_left.bind (run row11439Orientation.signs 24 0xa1838143a152a342513232412140213043204210a243324140314021213043204210324140312130321043a542532153)) = box11439_13_gram81_run0 := by decide +kernel

private theorem box11439_13_gram81_run : box11439_13_gram80_left.bind (run row11439Orientation.signs 24 0xa1838143a152a342513232412140213043204210a243324140314021213043204210324140312130321043a542532153) = box11439_13_gram81_run0 :=
  box11439_13_gram81_run0_eq

def box11439_13_gram81 : Tree 12 := .close 24 0xa1838143a152a342513232412140213043204210a243324140314021213043204210324140312130321043a542532153
private theorem box11439_13_gram81_checked : box11439_13_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram81_run (by decide +kernel)

private theorem box11439_13_gram82_run : box11439_13_gram80_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram80_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram80_right

private def box11439_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram80_right 0 0 0 5 (113807947509048) false).map Grid.toRows)
private def box11439_13_gram82_left : Option (Grid 12) := box11439_13_gram82_leftRows.map Grid.ofRows
private theorem box11439_13_gram82_left_eq : splitChild? row11439Orientation.signs box11439_13_gram80_right 0 0 0 5 (113807947509048) false = box11439_13_gram82_left := by decide +kernel

private def box11439_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram80_right 0 0 0 5 (113807947509048) true).map Grid.toRows)
private def box11439_13_gram82_right : Option (Grid 12) := box11439_13_gram82_rightRows.map Grid.ofRows
private theorem box11439_13_gram82_right_eq : splitChild? row11439Orientation.signs box11439_13_gram80_right 0 0 0 5 (113807947509048) true = box11439_13_gram82_right := by decide +kernel

private theorem box11439_13_gram83_run : box11439_13_gram82_left.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram82_left :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram82_left

private def box11439_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram82_left 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box11439_13_gram83_left : Option (Grid 12) := box11439_13_gram83_leftRows.map Grid.ofRows
private theorem box11439_13_gram83_left_eq : splitChild? row11439Orientation.signs box11439_13_gram82_left 0 0 3 10 (-73001715535640) false = box11439_13_gram83_left := by decide +kernel

private def box11439_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram82_left 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box11439_13_gram83_right : Option (Grid 12) := box11439_13_gram83_rightRows.map Grid.ofRows
private theorem box11439_13_gram83_right_eq : splitChild? row11439Orientation.signs box11439_13_gram82_left 0 0 3 10 (-73001715535640) true = box11439_13_gram83_right := by decide +kernel

private theorem box11439_13_gram84_run : box11439_13_gram83_left.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram83_left :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram83_left

private def box11439_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram83_left 0 0 3 5 (-71452509214338) false).map Grid.toRows)
private def box11439_13_gram84_left : Option (Grid 12) := box11439_13_gram84_leftRows.map Grid.ofRows
private theorem box11439_13_gram84_left_eq : splitChild? row11439Orientation.signs box11439_13_gram83_left 0 0 3 5 (-71452509214338) false = box11439_13_gram84_left := by decide +kernel

private def box11439_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram83_left 0 0 3 5 (-71452509214338) true).map Grid.toRows)
private def box11439_13_gram84_right : Option (Grid 12) := box11439_13_gram84_rightRows.map Grid.ofRows
private theorem box11439_13_gram84_right_eq : splitChild? row11439Orientation.signs box11439_13_gram83_left 0 0 3 5 (-71452509214338) true = box11439_13_gram84_right := by decide +kernel

private def box11439_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram84_left.bind (run row11439Orientation.signs 3 0xa27585a3a753))).map Grid.toRows)
private def box11439_13_gram85_run0 : Option (Grid 12) := box11439_13_gram85_run0Rows.map Grid.ofRows
private theorem box11439_13_gram85_run0_eq : (box11439_13_gram84_left.bind (run row11439Orientation.signs 3 0xa27585a3a753)) = box11439_13_gram85_run0 := by decide +kernel

private theorem box11439_13_gram85_run : box11439_13_gram84_left.bind (run row11439Orientation.signs 3 0xa27585a3a753) = box11439_13_gram85_run0 :=
  box11439_13_gram85_run0_eq

private def box11439_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram85_run0 0 0 0 5 (70745119805688) false).map Grid.toRows)
private def box11439_13_gram85_left : Option (Grid 12) := box11439_13_gram85_leftRows.map Grid.ofRows
private theorem box11439_13_gram85_left_eq : splitChild? row11439Orientation.signs box11439_13_gram85_run0 0 0 0 5 (70745119805688) false = box11439_13_gram85_left := by decide +kernel

private def box11439_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram85_run0 0 0 0 5 (70745119805688) true).map Grid.toRows)
private def box11439_13_gram85_right : Option (Grid 12) := box11439_13_gram85_rightRows.map Grid.ofRows
private theorem box11439_13_gram85_right_eq : splitChild? row11439Orientation.signs box11439_13_gram85_run0 0 0 0 5 (70745119805688) true = box11439_13_gram85_right := by decide +kernel

private def box11439_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram85_left.bind (run row11439Orientation.signs 30 0xa73272a1a751a251a721a321213051203210a183a152a23181502130512032a5a152a271213051203210a183a1528150213051203210213032102150))).map Grid.toRows)
private def box11439_13_gram86_run0 : Option (Grid 12) := box11439_13_gram86_run0Rows.map Grid.ofRows
private theorem box11439_13_gram86_run0_eq : (box11439_13_gram85_left.bind (run row11439Orientation.signs 30 0xa73272a1a751a251a721a321213051203210a183a152a23181502130512032a5a152a271213051203210a183a1528150213051203210213032102150)) = box11439_13_gram86_run0 := by decide +kernel

private theorem box11439_13_gram86_run : box11439_13_gram85_left.bind (run row11439Orientation.signs 30 0xa73272a1a751a251a721a321213051203210a183a152a23181502130512032a5a152a271213051203210a183a1528150213051203210213032102150) = box11439_13_gram86_run0 :=
  box11439_13_gram86_run0_eq

def box11439_13_gram86 : Tree 12 := .close 30 0xa73272a1a751a251a721a321213051203210a183a152a23181502130512032a5a152a271213051203210a183a1528150213051203210213032102150
private theorem box11439_13_gram86_checked : box11439_13_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram86_run (by decide +kernel)

private def box11439_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram85_right.bind (run row11439Orientation.signs 2 0x40535130))).map Grid.toRows)
private def box11439_13_gram87_run0 : Option (Grid 12) := box11439_13_gram87_run0Rows.map Grid.ofRows
private theorem box11439_13_gram87_run0_eq : (box11439_13_gram85_right.bind (run row11439Orientation.signs 2 0x40535130)) = box11439_13_gram87_run0 := by decide +kernel

private theorem box11439_13_gram87_run : box11439_13_gram85_right.bind (run row11439Orientation.signs 2 0x40535130) = box11439_13_gram87_run0 :=
  box11439_13_gram87_run0_eq

private def box11439_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram87_run0 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box11439_13_gram87_left : Option (Grid 12) := box11439_13_gram87_leftRows.map Grid.ofRows
private theorem box11439_13_gram87_left_eq : splitChild? row11439Orientation.signs box11439_13_gram87_run0 0 0 3 10 (-95661427252296) false = box11439_13_gram87_left := by decide +kernel

private def box11439_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram87_run0 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box11439_13_gram87_right : Option (Grid 12) := box11439_13_gram87_rightRows.map Grid.ofRows
private theorem box11439_13_gram87_right_eq : splitChild? row11439Orientation.signs box11439_13_gram87_run0 0 0 3 10 (-95661427252296) true = box11439_13_gram87_right := by decide +kernel

private def box11439_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram87_left.bind (run row11439Orientation.signs 10 0x2130327070a5a1837083a052815087a385a3a753))).map Grid.toRows)
private def box11439_13_gram88_run0 : Option (Grid 12) := box11439_13_gram88_run0Rows.map Grid.ofRows
private theorem box11439_13_gram88_run0_eq : (box11439_13_gram87_left.bind (run row11439Orientation.signs 10 0x2130327070a5a1837083a052815087a385a3a753)) = box11439_13_gram88_run0 := by decide +kernel

private theorem box11439_13_gram88_run : box11439_13_gram87_left.bind (run row11439Orientation.signs 10 0x2130327070a5a1837083a052815087a385a3a753) = box11439_13_gram88_run0 :=
  box11439_13_gram88_run0_eq

private def box11439_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram88_run0 0 0 3 5 (-93337617770343) false).map Grid.toRows)
private def box11439_13_gram88_left : Option (Grid 12) := box11439_13_gram88_leftRows.map Grid.ofRows
private theorem box11439_13_gram88_left_eq : splitChild? row11439Orientation.signs box11439_13_gram88_run0 0 0 3 5 (-93337617770343) false = box11439_13_gram88_left := by decide +kernel

private def box11439_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram88_run0 0 0 3 5 (-93337617770343) true).map Grid.toRows)
private def box11439_13_gram88_right : Option (Grid 12) := box11439_13_gram88_rightRows.map Grid.ofRows
private theorem box11439_13_gram88_right_eq : splitChild? row11439Orientation.signs box11439_13_gram88_run0 0 0 3 5 (-93337617770343) true = box11439_13_gram88_right := by decide +kernel

private def box11439_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram88_left.bind (run row11439Orientation.signs 12 0x10a3a172a152a052a2712130321021a7a154a073a7535130))).map Grid.toRows)
private def box11439_13_gram89_run0 : Option (Grid 12) := box11439_13_gram89_run0Rows.map Grid.ofRows
private theorem box11439_13_gram89_run0_eq : (box11439_13_gram88_left.bind (run row11439Orientation.signs 12 0x10a3a172a152a052a2712130321021a7a154a073a7535130)) = box11439_13_gram89_run0 := by decide +kernel

private theorem box11439_13_gram89_run : box11439_13_gram88_left.bind (run row11439Orientation.signs 12 0x10a3a172a152a052a2712130321021a7a154a073a7535130) = box11439_13_gram89_run0 :=
  box11439_13_gram89_run0_eq

def box11439_13_gram89 : Tree 12 := .close 12 0x10a3a172a152a052a2712130321021a7a154a073a7535130
private theorem box11439_13_gram89_checked : box11439_13_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram88_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram89_run (by decide +kernel)

private def box11439_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram88_right.bind (run row11439Orientation.signs 21 0xa180a1708170a130713070a3a1837083a07380738753a052a2718170a27585a37083a173a75387537053))).map Grid.toRows)
private def box11439_13_gram90_run0 : Option (Grid 12) := box11439_13_gram90_run0Rows.map Grid.ofRows
private theorem box11439_13_gram90_run0_eq : (box11439_13_gram88_right.bind (run row11439Orientation.signs 21 0xa180a1708170a130713070a3a1837083a07380738753a052a2718170a27585a37083a173a75387537053)) = box11439_13_gram90_run0 := by decide +kernel

private theorem box11439_13_gram90_run : box11439_13_gram88_right.bind (run row11439Orientation.signs 21 0xa180a1708170a130713070a3a1837083a07380738753a052a2718170a27585a37083a173a75387537053) = box11439_13_gram90_run0 :=
  box11439_13_gram90_run0_eq

def box11439_13_gram90 : Tree 12 := .close 21 0xa180a1708170a130713070a3a1837083a07380738753a052a2718170a27585a37083a173a75387537053
private theorem box11439_13_gram90_checked : box11439_13_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram90_run (by decide +kernel)

def box11439_13_gram88 : Tree 12 := .split 10 0x2130327070a5a1837083a052815087a385a3a753 3 5 (-93337617770343) box11439_13_gram89 box11439_13_gram90
private theorem box11439_13_gram88_checked : box11439_13_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram88_run box11439_13_gram88_left_eq box11439_13_gram88_right_eq box11439_13_gram89_checked box11439_13_gram90_checked

private def box11439_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram87_right.bind (run row11439Orientation.signs 29 0x50a880a580a3a073a052a27185a0a780a1808170873070a3a1837083a073875385a0817070a57083a043a052403143a5a27587a385a3a073a753))).map Grid.toRows)
private def box11439_13_gram91_run0 : Option (Grid 12) := box11439_13_gram91_run0Rows.map Grid.ofRows
private theorem box11439_13_gram91_run0_eq : (box11439_13_gram87_right.bind (run row11439Orientation.signs 29 0x50a880a580a3a073a052a27185a0a780a1808170873070a3a1837083a073875385a0817070a57083a043a052403143a5a27587a385a3a073a753)) = box11439_13_gram91_run0 := by decide +kernel

private theorem box11439_13_gram91_run : box11439_13_gram87_right.bind (run row11439Orientation.signs 29 0x50a880a580a3a073a052a27185a0a780a1808170873070a3a1837083a073875385a0817070a57083a043a052403143a5a27587a385a3a073a753) = box11439_13_gram91_run0 :=
  box11439_13_gram91_run0_eq

def box11439_13_gram91 : Tree 12 := .close 29 0x50a880a580a3a073a052a27185a0a780a1808170873070a3a1837083a073875385a0817070a57083a043a052403143a5a27587a385a3a073a753
private theorem box11439_13_gram91_checked : box11439_13_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram91_run (by decide +kernel)

def box11439_13_gram87 : Tree 12 := .split 2 0x40535130 3 10 (-95661427252296) box11439_13_gram88 box11439_13_gram91
private theorem box11439_13_gram87_checked : box11439_13_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram87_run box11439_13_gram87_left_eq box11439_13_gram87_right_eq box11439_13_gram88_checked box11439_13_gram91_checked

def box11439_13_gram85 : Tree 12 := .split 3 0xa27585a3a753 0 5 (70745119805688) box11439_13_gram86 box11439_13_gram87
private theorem box11439_13_gram85_checked : box11439_13_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram85_run box11439_13_gram85_left_eq box11439_13_gram85_right_eq box11439_13_gram86_checked box11439_13_gram87_checked

private theorem box11439_13_gram92_run : box11439_13_gram84_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram84_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram84_right

private def box11439_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram84_right 0 0 0 5 (70745119805688) false).map Grid.toRows)
private def box11439_13_gram92_left : Option (Grid 12) := box11439_13_gram92_leftRows.map Grid.ofRows
private theorem box11439_13_gram92_left_eq : splitChild? row11439Orientation.signs box11439_13_gram84_right 0 0 0 5 (70745119805688) false = box11439_13_gram92_left := by decide +kernel

private def box11439_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram84_right 0 0 0 5 (70745119805688) true).map Grid.toRows)
private def box11439_13_gram92_right : Option (Grid 12) := box11439_13_gram92_rightRows.map Grid.ofRows
private theorem box11439_13_gram92_right_eq : splitChild? row11439Orientation.signs box11439_13_gram84_right 0 0 0 5 (70745119805688) true = box11439_13_gram92_right := by decide +kernel

private def box11439_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram92_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_13_gram93_run0 : Option (Grid 12) := box11439_13_gram93_run0Rows.map Grid.ofRows
private theorem box11439_13_gram93_run0_eq : (box11439_13_gram92_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_13_gram93_run0 := by decide +kernel

private theorem box11439_13_gram93_run : box11439_13_gram92_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_13_gram93_run0 :=
  box11439_13_gram93_run0_eq

def box11439_13_gram93 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_13_gram93_checked : box11439_13_gram93.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram93_run (by decide +kernel)

private theorem box11439_13_gram94_run : box11439_13_gram92_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram92_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram92_right

private def box11439_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram92_right 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box11439_13_gram94_left : Option (Grid 12) := box11439_13_gram94_leftRows.map Grid.ofRows
private theorem box11439_13_gram94_left_eq : splitChild? row11439Orientation.signs box11439_13_gram92_right 0 0 3 10 (-95661427252296) false = box11439_13_gram94_left := by decide +kernel

private def box11439_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram92_right 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box11439_13_gram94_right : Option (Grid 12) := box11439_13_gram94_rightRows.map Grid.ofRows
private theorem box11439_13_gram94_right_eq : splitChild? row11439Orientation.signs box11439_13_gram92_right 0 0 3 10 (-95661427252296) true = box11439_13_gram94_right := by decide +kernel

private theorem box11439_13_gram95_run : box11439_13_gram94_left.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram94_left :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram94_left

private def box11439_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram94_left 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram95_left : Option (Grid 12) := box11439_13_gram95_leftRows.map Grid.ofRows
private theorem box11439_13_gram95_left_eq : splitChild? row11439Orientation.signs box11439_13_gram94_left 0 0 3 5 (-49567400658333) false = box11439_13_gram95_left := by decide +kernel

private def box11439_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram94_left 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram95_right : Option (Grid 12) := box11439_13_gram95_rightRows.map Grid.ofRows
private theorem box11439_13_gram95_right_eq : splitChild? row11439Orientation.signs box11439_13_gram94_left 0 0 3 5 (-49567400658333) true = box11439_13_gram95_right := by decide +kernel

private def box11439_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram95_left.bind (run row11439Orientation.signs 6 0xa0737083875385a3a7537053))).map Grid.toRows)
private def box11439_13_gram96_run0 : Option (Grid 12) := box11439_13_gram96_run0Rows.map Grid.ofRows
private theorem box11439_13_gram96_run0_eq : (box11439_13_gram95_left.bind (run row11439Orientation.signs 6 0xa0737083875385a3a7537053)) = box11439_13_gram96_run0 := by decide +kernel

private theorem box11439_13_gram96_run : box11439_13_gram95_left.bind (run row11439Orientation.signs 6 0xa0737083875385a3a7537053) = box11439_13_gram96_run0 :=
  box11439_13_gram96_run0_eq

private def box11439_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram96_run0 0 0 0 5 (92276533657368) false).map Grid.toRows)
private def box11439_13_gram96_left : Option (Grid 12) := box11439_13_gram96_leftRows.map Grid.ofRows
private theorem box11439_13_gram96_left_eq : splitChild? row11439Orientation.signs box11439_13_gram96_run0 0 0 0 5 (92276533657368) false = box11439_13_gram96_left := by decide +kernel

private def box11439_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram96_run0 0 0 0 5 (92276533657368) true).map Grid.toRows)
private def box11439_13_gram96_right : Option (Grid 12) := box11439_13_gram96_rightRows.map Grid.ofRows
private theorem box11439_13_gram96_right_eq : splitChild? row11439Orientation.signs box11439_13_gram96_run0 0 0 0 5 (92276533657368) true = box11439_13_gram96_right := by decide +kernel

private def box11439_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram96_left.bind (run row11439Orientation.signs 8 0xa052a271a150a183a053a05281505130))).map Grid.toRows)
private def box11439_13_gram97_run0 : Option (Grid 12) := box11439_13_gram97_run0Rows.map Grid.ofRows
private theorem box11439_13_gram97_run0_eq : (box11439_13_gram96_left.bind (run row11439Orientation.signs 8 0xa052a271a150a183a053a05281505130)) = box11439_13_gram97_run0 := by decide +kernel

private theorem box11439_13_gram97_run : box11439_13_gram96_left.bind (run row11439Orientation.signs 8 0xa052a271a150a183a053a05281505130) = box11439_13_gram97_run0 :=
  box11439_13_gram97_run0_eq

def box11439_13_gram97 : Tree 12 := .close 8 0xa052a271a150a183a053a05281505130
private theorem box11439_13_gram97_checked : box11439_13_gram97.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram97_run (by decide +kernel)

private def box11439_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram96_right.bind (run row11439Orientation.signs 11 0xa053a352a052a271325021303210a183815021505130))).map Grid.toRows)
private def box11439_13_gram98_run0 : Option (Grid 12) := box11439_13_gram98_run0Rows.map Grid.ofRows
private theorem box11439_13_gram98_run0_eq : (box11439_13_gram96_right.bind (run row11439Orientation.signs 11 0xa053a352a052a271325021303210a183815021505130)) = box11439_13_gram98_run0 := by decide +kernel

private theorem box11439_13_gram98_run : box11439_13_gram96_right.bind (run row11439Orientation.signs 11 0xa053a352a052a271325021303210a183815021505130) = box11439_13_gram98_run0 :=
  box11439_13_gram98_run0_eq

def box11439_13_gram98 : Tree 12 := .close 11 0xa053a352a052a271325021303210a183815021505130
private theorem box11439_13_gram98_checked : box11439_13_gram98.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram98_run (by decide +kernel)

def box11439_13_gram96 : Tree 12 := .split 6 0xa0737083875385a3a7537053 0 5 (92276533657368) box11439_13_gram97 box11439_13_gram98
private theorem box11439_13_gram96_checked : box11439_13_gram96.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram96_run box11439_13_gram96_left_eq box11439_13_gram96_right_eq box11439_13_gram97_checked box11439_13_gram98_checked

private def box11439_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram95_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130))).map Grid.toRows)
private def box11439_13_gram99_run0 : Option (Grid 12) := box11439_13_gram99_run0Rows.map Grid.ofRows
private theorem box11439_13_gram99_run0_eq : (box11439_13_gram95_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130)) = box11439_13_gram99_run0 := by decide +kernel

private theorem box11439_13_gram99_run : box11439_13_gram95_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130) = box11439_13_gram99_run0 :=
  box11439_13_gram99_run0_eq

def box11439_13_gram99 : Tree 12 := .close 7 0x312032a5a27676a5a75321505130
private theorem box11439_13_gram99_checked : box11439_13_gram99.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram99_run (by decide +kernel)

def box11439_13_gram95 : Tree 12 := .split 0 0x0 3 5 (-49567400658333) box11439_13_gram96 box11439_13_gram99
private theorem box11439_13_gram95_checked : box11439_13_gram95.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram95_run box11439_13_gram95_left_eq box11439_13_gram95_right_eq box11439_13_gram96_checked box11439_13_gram99_checked

private theorem box11439_13_gram100_run : box11439_13_gram94_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram94_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram94_right

private def box11439_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram94_right 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram100_left : Option (Grid 12) := box11439_13_gram100_leftRows.map Grid.ofRows
private theorem box11439_13_gram100_left_eq : splitChild? row11439Orientation.signs box11439_13_gram94_right 0 0 3 5 (-49567400658333) false = box11439_13_gram100_left := by decide +kernel

private def box11439_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram94_right 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram100_right : Option (Grid 12) := box11439_13_gram100_rightRows.map Grid.ofRows
private theorem box11439_13_gram100_right_eq : splitChild? row11439Orientation.signs box11439_13_gram94_right 0 0 3 5 (-49567400658333) true = box11439_13_gram100_right := by decide +kernel

private def box11439_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram100_left.bind (run row11439Orientation.signs 8 0xa07370a570838753a052a27585a3a753))).map Grid.toRows)
private def box11439_13_gram101_run0 : Option (Grid 12) := box11439_13_gram101_run0Rows.map Grid.ofRows
private theorem box11439_13_gram101_run0_eq : (box11439_13_gram100_left.bind (run row11439Orientation.signs 8 0xa07370a570838753a052a27585a3a753)) = box11439_13_gram101_run0 := by decide +kernel

private theorem box11439_13_gram101_run : box11439_13_gram100_left.bind (run row11439Orientation.signs 8 0xa07370a570838753a052a27585a3a753) = box11439_13_gram101_run0 :=
  box11439_13_gram101_run0_eq

private def box11439_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram101_run0 0 0 0 5 (92276533657368) false).map Grid.toRows)
private def box11439_13_gram101_left : Option (Grid 12) := box11439_13_gram101_leftRows.map Grid.ofRows
private theorem box11439_13_gram101_left_eq : splitChild? row11439Orientation.signs box11439_13_gram101_run0 0 0 0 5 (92276533657368) false = box11439_13_gram101_left := by decide +kernel

private def box11439_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram101_run0 0 0 0 5 (92276533657368) true).map Grid.toRows)
private def box11439_13_gram101_right : Option (Grid 12) := box11439_13_gram101_rightRows.map Grid.ofRows
private theorem box11439_13_gram101_right_eq : splitChild? row11439Orientation.signs box11439_13_gram101_run0 0 0 0 5 (92276533657368) true = box11439_13_gram101_right := by decide +kernel

private def box11439_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram101_left.bind (run row11439Orientation.signs 3 0x50a3a053a052))).map Grid.toRows)
private def box11439_13_gram102_run0 : Option (Grid 12) := box11439_13_gram102_run0Rows.map Grid.ofRows
private theorem box11439_13_gram102_run0_eq : (box11439_13_gram101_left.bind (run row11439Orientation.signs 3 0x50a3a053a052)) = box11439_13_gram102_run0 := by decide +kernel

private theorem box11439_13_gram102_run : box11439_13_gram101_left.bind (run row11439Orientation.signs 3 0x50a3a053a052) = box11439_13_gram102_run0 :=
  box11439_13_gram102_run0_eq

def box11439_13_gram102 : Tree 12 := .close 3 0x50a3a053a052
private theorem box11439_13_gram102_checked : box11439_13_gram102.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram102_run (by decide +kernel)

private def box11439_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram101_right.bind (run row11439Orientation.signs 15 0xa081a071803181a0a180a1708170a13070a3a183a0737053a05281505130))).map Grid.toRows)
private def box11439_13_gram103_run0 : Option (Grid 12) := box11439_13_gram103_run0Rows.map Grid.ofRows
private theorem box11439_13_gram103_run0_eq : (box11439_13_gram101_right.bind (run row11439Orientation.signs 15 0xa081a071803181a0a180a1708170a13070a3a183a0737053a05281505130)) = box11439_13_gram103_run0 := by decide +kernel

private theorem box11439_13_gram103_run : box11439_13_gram101_right.bind (run row11439Orientation.signs 15 0xa081a071803181a0a180a1708170a13070a3a183a0737053a05281505130) = box11439_13_gram103_run0 :=
  box11439_13_gram103_run0_eq

def box11439_13_gram103 : Tree 12 := .close 15 0xa081a071803181a0a180a1708170a13070a3a183a0737053a05281505130
private theorem box11439_13_gram103_checked : box11439_13_gram103.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram103_run (by decide +kernel)

def box11439_13_gram101 : Tree 12 := .split 8 0xa07370a570838753a052a27585a3a753 0 5 (92276533657368) box11439_13_gram102 box11439_13_gram103
private theorem box11439_13_gram101_checked : box11439_13_gram101.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram101_run box11439_13_gram101_left_eq box11439_13_gram101_right_eq box11439_13_gram102_checked box11439_13_gram103_checked

private def box11439_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram100_right.bind (run row11439Orientation.signs 8 0x32a5a2533210a27676a5a75321505130))).map Grid.toRows)
private def box11439_13_gram104_run0 : Option (Grid 12) := box11439_13_gram104_run0Rows.map Grid.ofRows
private theorem box11439_13_gram104_run0_eq : (box11439_13_gram100_right.bind (run row11439Orientation.signs 8 0x32a5a2533210a27676a5a75321505130)) = box11439_13_gram104_run0 := by decide +kernel

private theorem box11439_13_gram104_run : box11439_13_gram100_right.bind (run row11439Orientation.signs 8 0x32a5a2533210a27676a5a75321505130) = box11439_13_gram104_run0 :=
  box11439_13_gram104_run0_eq

def box11439_13_gram104 : Tree 12 := .close 8 0x32a5a2533210a27676a5a75321505130
private theorem box11439_13_gram104_checked : box11439_13_gram104.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram104_run (by decide +kernel)

def box11439_13_gram100 : Tree 12 := .split 0 0x0 3 5 (-49567400658333) box11439_13_gram101 box11439_13_gram104
private theorem box11439_13_gram100_checked : box11439_13_gram100.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram94_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram100_run box11439_13_gram100_left_eq box11439_13_gram100_right_eq box11439_13_gram101_checked box11439_13_gram104_checked

def box11439_13_gram94 : Tree 12 := .split 0 0x0 3 10 (-95661427252296) box11439_13_gram95 box11439_13_gram100
private theorem box11439_13_gram94_checked : box11439_13_gram94.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram94_run box11439_13_gram94_left_eq box11439_13_gram94_right_eq box11439_13_gram95_checked box11439_13_gram100_checked

def box11439_13_gram92 : Tree 12 := .split 0 0x0 0 5 (70745119805688) box11439_13_gram93 box11439_13_gram94
private theorem box11439_13_gram92_checked : box11439_13_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram92_run box11439_13_gram92_left_eq box11439_13_gram92_right_eq box11439_13_gram93_checked box11439_13_gram94_checked

def box11439_13_gram84 : Tree 12 := .split 0 0x0 3 5 (-71452509214338) box11439_13_gram85 box11439_13_gram92
private theorem box11439_13_gram84_checked : box11439_13_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram84_run box11439_13_gram84_left_eq box11439_13_gram84_right_eq box11439_13_gram85_checked box11439_13_gram92_checked

private def box11439_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram83_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_13_gram105_run0 : Option (Grid 12) := box11439_13_gram105_run0Rows.map Grid.ofRows
private theorem box11439_13_gram105_run0_eq : (box11439_13_gram83_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_13_gram105_run0 := by decide +kernel

private theorem box11439_13_gram105_run : box11439_13_gram83_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_13_gram105_run0 :=
  box11439_13_gram105_run0_eq

private def box11439_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram105_run0 0 0 3 5 (-71452509214338) false).map Grid.toRows)
private def box11439_13_gram105_left : Option (Grid 12) := box11439_13_gram105_leftRows.map Grid.ofRows
private theorem box11439_13_gram105_left_eq : splitChild? row11439Orientation.signs box11439_13_gram105_run0 0 0 3 5 (-71452509214338) false = box11439_13_gram105_left := by decide +kernel

private def box11439_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram105_run0 0 0 3 5 (-71452509214338) true).map Grid.toRows)
private def box11439_13_gram105_right : Option (Grid 12) := box11439_13_gram105_rightRows.map Grid.ofRows
private theorem box11439_13_gram105_right_eq : splitChild? row11439Orientation.signs box11439_13_gram105_run0 0 0 3 5 (-71452509214338) true = box11439_13_gram105_right := by decide +kernel

private def box11439_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram105_left.bind (run row11439Orientation.signs 4 0x403143a5a275a753))).map Grid.toRows)
private def box11439_13_gram106_run0 : Option (Grid 12) := box11439_13_gram106_run0Rows.map Grid.ofRows
private theorem box11439_13_gram106_run0_eq : (box11439_13_gram105_left.bind (run row11439Orientation.signs 4 0x403143a5a275a753)) = box11439_13_gram106_run0 := by decide +kernel

private theorem box11439_13_gram106_run : box11439_13_gram105_left.bind (run row11439Orientation.signs 4 0x403143a5a275a753) = box11439_13_gram106_run0 :=
  box11439_13_gram106_run0_eq

private def box11439_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram106_run0 0 0 0 5 (70745119805688) false).map Grid.toRows)
private def box11439_13_gram106_left : Option (Grid 12) := box11439_13_gram106_leftRows.map Grid.ofRows
private theorem box11439_13_gram106_left_eq : splitChild? row11439Orientation.signs box11439_13_gram106_run0 0 0 0 5 (70745119805688) false = box11439_13_gram106_left := by decide +kernel

private def box11439_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram106_run0 0 0 0 5 (70745119805688) true).map Grid.toRows)
private def box11439_13_gram106_right : Option (Grid 12) := box11439_13_gram106_rightRows.map Grid.ofRows
private theorem box11439_13_gram106_right_eq : splitChild? row11439Orientation.signs box11439_13_gram106_run0 0 0 0 5 (70745119805688) true = box11439_13_gram106_right := by decide +kernel

private def box11439_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram106_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150))).map Grid.toRows)
private def box11439_13_gram107_run0 : Option (Grid 12) := box11439_13_gram107_run0Rows.map Grid.ofRows
private theorem box11439_13_gram107_run0_eq : (box11439_13_gram106_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150)) = box11439_13_gram107_run0 := by decide +kernel

private theorem box11439_13_gram107_run : box11439_13_gram106_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150) = box11439_13_gram107_run0 :=
  box11439_13_gram107_run0_eq

def box11439_13_gram107 : Tree 12 := .close 5 0x312032a5a24332102150
private theorem box11439_13_gram107_checked : box11439_13_gram107.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram106_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram107_run (by decide +kernel)

private def box11439_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram106_right.bind (run row11439Orientation.signs 3 0xa43040a3a052))).map Grid.toRows)
private def box11439_13_gram108_run0 : Option (Grid 12) := box11439_13_gram108_run0Rows.map Grid.ofRows
private theorem box11439_13_gram108_run0_eq : (box11439_13_gram106_right.bind (run row11439Orientation.signs 3 0xa43040a3a052)) = box11439_13_gram108_run0 := by decide +kernel

private theorem box11439_13_gram108_run : box11439_13_gram106_right.bind (run row11439Orientation.signs 3 0xa43040a3a052) = box11439_13_gram108_run0 :=
  box11439_13_gram108_run0_eq

def box11439_13_gram108 : Tree 12 := .close 3 0xa43040a3a052
private theorem box11439_13_gram108_checked : box11439_13_gram108.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram106_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram108_run (by decide +kernel)

def box11439_13_gram106 : Tree 12 := .split 4 0x403143a5a275a753 0 5 (70745119805688) box11439_13_gram107 box11439_13_gram108
private theorem box11439_13_gram106_checked : box11439_13_gram106.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram106_run box11439_13_gram106_left_eq box11439_13_gram106_right_eq box11439_13_gram107_checked box11439_13_gram108_checked

private theorem box11439_13_gram109_run : box11439_13_gram105_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram105_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram105_right

private def box11439_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram105_right 0 0 0 5 (70745119805688) false).map Grid.toRows)
private def box11439_13_gram109_left : Option (Grid 12) := box11439_13_gram109_leftRows.map Grid.ofRows
private theorem box11439_13_gram109_left_eq : splitChild? row11439Orientation.signs box11439_13_gram105_right 0 0 0 5 (70745119805688) false = box11439_13_gram109_left := by decide +kernel

private def box11439_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram105_right 0 0 0 5 (70745119805688) true).map Grid.toRows)
private def box11439_13_gram109_right : Option (Grid 12) := box11439_13_gram109_rightRows.map Grid.ofRows
private theorem box11439_13_gram109_right_eq : splitChild? row11439Orientation.signs box11439_13_gram105_right 0 0 0 5 (70745119805688) true = box11439_13_gram109_right := by decide +kernel

private def box11439_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram109_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_13_gram110_run0 : Option (Grid 12) := box11439_13_gram110_run0Rows.map Grid.ofRows
private theorem box11439_13_gram110_run0_eq : (box11439_13_gram109_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_13_gram110_run0 := by decide +kernel

private theorem box11439_13_gram110_run : box11439_13_gram109_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_13_gram110_run0 :=
  box11439_13_gram110_run0_eq

def box11439_13_gram110 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_13_gram110_checked : box11439_13_gram110.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram109_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram110_run (by decide +kernel)

private def box11439_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram109_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_13_gram111_run0 : Option (Grid 12) := box11439_13_gram111_run0Rows.map Grid.ofRows
private theorem box11439_13_gram111_run0_eq : (box11439_13_gram109_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_13_gram111_run0 := by decide +kernel

private theorem box11439_13_gram111_run : box11439_13_gram109_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_13_gram111_run0 :=
  box11439_13_gram111_run0_eq

private def box11439_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram111_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box11439_13_gram111_left : Option (Grid 12) := box11439_13_gram111_leftRows.map Grid.ofRows
private theorem box11439_13_gram111_left_eq : splitChild? row11439Orientation.signs box11439_13_gram111_run0 0 0 3 10 (-50342003818984) false = box11439_13_gram111_left := by decide +kernel

private def box11439_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram111_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box11439_13_gram111_right : Option (Grid 12) := box11439_13_gram111_rightRows.map Grid.ofRows
private theorem box11439_13_gram111_right_eq : splitChild? row11439Orientation.signs box11439_13_gram111_run0 0 0 3 10 (-50342003818984) true = box11439_13_gram111_right := by decide +kernel

private theorem box11439_13_gram112_run : box11439_13_gram111_left.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram111_left :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram111_left

private def box11439_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram111_left 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram112_left : Option (Grid 12) := box11439_13_gram112_leftRows.map Grid.ofRows
private theorem box11439_13_gram112_left_eq : splitChild? row11439Orientation.signs box11439_13_gram111_left 0 0 3 5 (-49567400658333) false = box11439_13_gram112_left := by decide +kernel

private def box11439_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram111_left 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram112_right : Option (Grid 12) := box11439_13_gram112_rightRows.map Grid.ofRows
private theorem box11439_13_gram112_right_eq : splitChild? row11439Orientation.signs box11439_13_gram111_left 0 0 3 5 (-49567400658333) true = box11439_13_gram112_right := by decide +kernel

private def box11439_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram112_left.bind (run row11439Orientation.signs 8 0x50323241213043a532a5a275a7534253))).map Grid.toRows)
private def box11439_13_gram113_run0 : Option (Grid 12) := box11439_13_gram113_run0Rows.map Grid.ofRows
private theorem box11439_13_gram113_run0_eq : (box11439_13_gram112_left.bind (run row11439Orientation.signs 8 0x50323241213043a532a5a275a7534253)) = box11439_13_gram113_run0 := by decide +kernel

private theorem box11439_13_gram113_run : box11439_13_gram112_left.bind (run row11439Orientation.signs 8 0x50323241213043a532a5a275a7534253) = box11439_13_gram113_run0 :=
  box11439_13_gram113_run0_eq

def box11439_13_gram113 : Tree 12 := .close 8 0x50323241213043a532a5a275a7534253
private theorem box11439_13_gram113_checked : box11439_13_gram113.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram112_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram113_run (by decide +kernel)

private def box11439_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram112_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130))).map Grid.toRows)
private def box11439_13_gram114_run0 : Option (Grid 12) := box11439_13_gram114_run0Rows.map Grid.ofRows
private theorem box11439_13_gram114_run0_eq : (box11439_13_gram112_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130)) = box11439_13_gram114_run0 := by decide +kernel

private theorem box11439_13_gram114_run : box11439_13_gram112_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130) = box11439_13_gram114_run0 :=
  box11439_13_gram114_run0_eq

def box11439_13_gram114 : Tree 12 := .close 6 0xa273a2533210a75321505130
private theorem box11439_13_gram114_checked : box11439_13_gram114.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram112_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram114_run (by decide +kernel)

def box11439_13_gram112 : Tree 12 := .split 0 0x0 3 5 (-49567400658333) box11439_13_gram113 box11439_13_gram114
private theorem box11439_13_gram112_checked : box11439_13_gram112.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram111_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram112_run box11439_13_gram112_left_eq box11439_13_gram112_right_eq box11439_13_gram113_checked box11439_13_gram114_checked

private def box11439_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram111_right.bind (run row11439Orientation.signs 1 0x43a5))).map Grid.toRows)
private def box11439_13_gram115_run0 : Option (Grid 12) := box11439_13_gram115_run0Rows.map Grid.ofRows
private theorem box11439_13_gram115_run0_eq : (box11439_13_gram111_right.bind (run row11439Orientation.signs 1 0x43a5)) = box11439_13_gram115_run0 := by decide +kernel

private theorem box11439_13_gram115_run : box11439_13_gram111_right.bind (run row11439Orientation.signs 1 0x43a5) = box11439_13_gram115_run0 :=
  box11439_13_gram115_run0_eq

private def box11439_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram115_run0 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram115_left : Option (Grid 12) := box11439_13_gram115_leftRows.map Grid.ofRows
private theorem box11439_13_gram115_left_eq : splitChild? row11439Orientation.signs box11439_13_gram115_run0 0 0 3 5 (-49567400658333) false = box11439_13_gram115_left := by decide +kernel

private def box11439_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram115_run0 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram115_right : Option (Grid 12) := box11439_13_gram115_rightRows.map Grid.ofRows
private theorem box11439_13_gram115_right_eq : splitChild? row11439Orientation.signs box11439_13_gram115_run0 0 0 3 5 (-49567400658333) true = box11439_13_gram115_right := by decide +kernel

private def box11439_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram115_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753))).map Grid.toRows)
private def box11439_13_gram116_run0 : Option (Grid 12) := box11439_13_gram116_run0Rows.map Grid.ofRows
private theorem box11439_13_gram116_run0_eq : (box11439_13_gram115_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753)) = box11439_13_gram116_run0 := by decide +kernel

private theorem box11439_13_gram116_run : box11439_13_gram115_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753) = box11439_13_gram116_run0 :=
  box11439_13_gram116_run0_eq

def box11439_13_gram116 : Tree 12 := .close 5 0x3241213032a5a275a753
private theorem box11439_13_gram116_checked : box11439_13_gram116.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram116_run (by decide +kernel)

private def box11439_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram115_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130))).map Grid.toRows)
private def box11439_13_gram117_run0 : Option (Grid 12) := box11439_13_gram117_run0Rows.map Grid.ofRows
private theorem box11439_13_gram117_run0_eq : (box11439_13_gram115_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130)) = box11439_13_gram117_run0 := by decide +kernel

private theorem box11439_13_gram117_run : box11439_13_gram115_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130) = box11439_13_gram117_run0 :=
  box11439_13_gram117_run0_eq

def box11439_13_gram117 : Tree 12 := .close 5 0xa253a243321021505130
private theorem box11439_13_gram117_checked : box11439_13_gram117.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram117_run (by decide +kernel)

def box11439_13_gram115 : Tree 12 := .split 1 0x43a5 3 5 (-49567400658333) box11439_13_gram116 box11439_13_gram117
private theorem box11439_13_gram115_checked : box11439_13_gram115.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram111_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram115_run box11439_13_gram115_left_eq box11439_13_gram115_right_eq box11439_13_gram116_checked box11439_13_gram117_checked

def box11439_13_gram111 : Tree 12 := .split 2 0x32707053 3 10 (-50342003818984) box11439_13_gram112 box11439_13_gram115
private theorem box11439_13_gram111_checked : box11439_13_gram111.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram109_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram111_run box11439_13_gram111_left_eq box11439_13_gram111_right_eq box11439_13_gram112_checked box11439_13_gram115_checked

def box11439_13_gram109 : Tree 12 := .split 0 0x0 0 5 (70745119805688) box11439_13_gram110 box11439_13_gram111
private theorem box11439_13_gram109_checked : box11439_13_gram109.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram109_run box11439_13_gram109_left_eq box11439_13_gram109_right_eq box11439_13_gram110_checked box11439_13_gram111_checked

def box11439_13_gram105 : Tree 12 := .split 1 0xa083 3 5 (-71452509214338) box11439_13_gram106 box11439_13_gram109
private theorem box11439_13_gram105_checked : box11439_13_gram105.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram105_run box11439_13_gram105_left_eq box11439_13_gram105_right_eq box11439_13_gram106_checked box11439_13_gram109_checked

def box11439_13_gram83 : Tree 12 := .split 0 0x0 3 10 (-73001715535640) box11439_13_gram84 box11439_13_gram105
private theorem box11439_13_gram83_checked : box11439_13_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram83_run box11439_13_gram83_left_eq box11439_13_gram83_right_eq box11439_13_gram84_checked box11439_13_gram105_checked

private def box11439_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram82_right.bind (run row11439Orientation.signs 5 0x40314310403143104053))).map Grid.toRows)
private def box11439_13_gram118_run0 : Option (Grid 12) := box11439_13_gram118_run0Rows.map Grid.ofRows
private theorem box11439_13_gram118_run0_eq : (box11439_13_gram82_right.bind (run row11439Orientation.signs 5 0x40314310403143104053)) = box11439_13_gram118_run0 := by decide +kernel

private theorem box11439_13_gram118_run : box11439_13_gram82_right.bind (run row11439Orientation.signs 5 0x40314310403143104053) = box11439_13_gram118_run0 :=
  box11439_13_gram118_run0_eq

private def box11439_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram118_run0 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box11439_13_gram118_left : Option (Grid 12) := box11439_13_gram118_leftRows.map Grid.ofRows
private theorem box11439_13_gram118_left_eq : splitChild? row11439Orientation.signs box11439_13_gram118_run0 0 0 3 10 (-73001715535640) false = box11439_13_gram118_left := by decide +kernel

private def box11439_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram118_run0 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box11439_13_gram118_right : Option (Grid 12) := box11439_13_gram118_rightRows.map Grid.ofRows
private theorem box11439_13_gram118_right_eq : splitChild? row11439Orientation.signs box11439_13_gram118_run0 0 0 3 10 (-73001715535640) true = box11439_13_gram118_right := by decide +kernel

private def box11439_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram118_left.bind (run row11439Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box11439_13_gram119_run0 : Option (Grid 12) := box11439_13_gram119_run0Rows.map Grid.ofRows
private theorem box11439_13_gram119_run0_eq : (box11439_13_gram118_left.bind (run row11439Orientation.signs 2 0x40314310)) = box11439_13_gram119_run0 := by decide +kernel

private theorem box11439_13_gram119_run : box11439_13_gram118_left.bind (run row11439Orientation.signs 2 0x40314310) = box11439_13_gram119_run0 :=
  box11439_13_gram119_run0_eq

private def box11439_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram119_run0 0 0 3 5 (-71452509214338) false).map Grid.toRows)
private def box11439_13_gram119_left : Option (Grid 12) := box11439_13_gram119_leftRows.map Grid.ofRows
private theorem box11439_13_gram119_left_eq : splitChild? row11439Orientation.signs box11439_13_gram119_run0 0 0 3 5 (-71452509214338) false = box11439_13_gram119_left := by decide +kernel

private def box11439_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram119_run0 0 0 3 5 (-71452509214338) true).map Grid.toRows)
private def box11439_13_gram119_right : Option (Grid 12) := box11439_13_gram119_rightRows.map Grid.ofRows
private theorem box11439_13_gram119_right_eq : splitChild? row11439Orientation.signs box11439_13_gram119_run0 0 0 3 5 (-71452509214338) true = box11439_13_gram119_right := by decide +kernel

private def box11439_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram119_left.bind (run row11439Orientation.signs 5 0x40314310405340314350))).map Grid.toRows)
private def box11439_13_gram120_run0 : Option (Grid 12) := box11439_13_gram120_run0Rows.map Grid.ofRows
private theorem box11439_13_gram120_run0_eq : (box11439_13_gram119_left.bind (run row11439Orientation.signs 5 0x40314310405340314350)) = box11439_13_gram120_run0 := by decide +kernel

private theorem box11439_13_gram120_run : box11439_13_gram119_left.bind (run row11439Orientation.signs 5 0x40314310405340314350) = box11439_13_gram120_run0 :=
  box11439_13_gram120_run0_eq

def box11439_13_gram120 : Tree 12 := .close 5 0x40314310405340314350
private theorem box11439_13_gram120_checked : box11439_13_gram120.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram119_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram120_run (by decide +kernel)

private theorem box11439_13_gram121_run : box11439_13_gram119_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram119_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram119_right

private def box11439_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram119_right 0 0 0 5 (156870775212408) false).map Grid.toRows)
private def box11439_13_gram121_left : Option (Grid 12) := box11439_13_gram121_leftRows.map Grid.ofRows
private theorem box11439_13_gram121_left_eq : splitChild? row11439Orientation.signs box11439_13_gram119_right 0 0 0 5 (156870775212408) false = box11439_13_gram121_left := by decide +kernel

private def box11439_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram119_right 0 0 0 5 (156870775212408) true).map Grid.toRows)
private def box11439_13_gram121_right : Option (Grid 12) := box11439_13_gram121_rightRows.map Grid.ofRows
private theorem box11439_13_gram121_right_eq : splitChild? row11439Orientation.signs box11439_13_gram119_right 0 0 0 5 (156870775212408) true = box11439_13_gram121_right := by decide +kernel

private theorem box11439_13_gram122_run : box11439_13_gram121_left.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram121_left :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram121_left

private def box11439_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram121_left 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box11439_13_gram122_left : Option (Grid 12) := box11439_13_gram122_leftRows.map Grid.ofRows
private theorem box11439_13_gram122_left_eq : splitChild? row11439Orientation.signs box11439_13_gram121_left 0 0 3 10 (-95661427252296) false = box11439_13_gram122_left := by decide +kernel

private def box11439_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram121_left 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box11439_13_gram122_right : Option (Grid 12) := box11439_13_gram122_rightRows.map Grid.ofRows
private theorem box11439_13_gram122_right_eq : splitChild? row11439Orientation.signs box11439_13_gram121_left 0 0 3 10 (-95661427252296) true = box11439_13_gram122_right := by decide +kernel

private def box11439_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram122_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_13_gram123_run0 : Option (Grid 12) := box11439_13_gram123_run0Rows.map Grid.ofRows
private theorem box11439_13_gram123_run0_eq : (box11439_13_gram122_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_13_gram123_run0 := by decide +kernel

private theorem box11439_13_gram123_run : box11439_13_gram122_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_13_gram123_run0 :=
  box11439_13_gram123_run0_eq

private def box11439_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram123_run0 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram123_left : Option (Grid 12) := box11439_13_gram123_leftRows.map Grid.ofRows
private theorem box11439_13_gram123_left_eq : splitChild? row11439Orientation.signs box11439_13_gram123_run0 0 0 3 5 (-49567400658333) false = box11439_13_gram123_left := by decide +kernel

private def box11439_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram123_run0 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram123_right : Option (Grid 12) := box11439_13_gram123_rightRows.map Grid.ofRows
private theorem box11439_13_gram123_right_eq : splitChild? row11439Orientation.signs box11439_13_gram123_run0 0 0 3 5 (-49567400658333) true = box11439_13_gram123_right := by decide +kernel

private def box11439_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram123_left.bind (run row11439Orientation.signs 15 0x4230432032a5a24340313270425043107083875342537053405340314350))).map Grid.toRows)
private def box11439_13_gram124_run0 : Option (Grid 12) := box11439_13_gram124_run0Rows.map Grid.ofRows
private theorem box11439_13_gram124_run0_eq : (box11439_13_gram123_left.bind (run row11439Orientation.signs 15 0x4230432032a5a24340313270425043107083875342537053405340314350)) = box11439_13_gram124_run0 := by decide +kernel

private theorem box11439_13_gram124_run : box11439_13_gram123_left.bind (run row11439Orientation.signs 15 0x4230432032a5a24340313270425043107083875342537053405340314350) = box11439_13_gram124_run0 :=
  box11439_13_gram124_run0_eq

def box11439_13_gram124 : Tree 12 := .close 15 0x4230432032a5a24340313270425043107083875342537053405340314350
private theorem box11439_13_gram124_checked : box11439_13_gram124.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram123_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram124_run (by decide +kernel)

private def box11439_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram123_right.bind (run row11439Orientation.signs 6 0x3241213032a5a27676a5a753))).map Grid.toRows)
private def box11439_13_gram125_run0 : Option (Grid 12) := box11439_13_gram125_run0Rows.map Grid.ofRows
private theorem box11439_13_gram125_run0_eq : (box11439_13_gram123_right.bind (run row11439Orientation.signs 6 0x3241213032a5a27676a5a753)) = box11439_13_gram125_run0 := by decide +kernel

private theorem box11439_13_gram125_run : box11439_13_gram123_right.bind (run row11439Orientation.signs 6 0x3241213032a5a27676a5a753) = box11439_13_gram125_run0 :=
  box11439_13_gram125_run0_eq

def box11439_13_gram125 : Tree 12 := .close 6 0x3241213032a5a27676a5a753
private theorem box11439_13_gram125_checked : box11439_13_gram125.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram123_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram125_run (by decide +kernel)

def box11439_13_gram123 : Tree 12 := .split 1 0x85a3 3 5 (-49567400658333) box11439_13_gram124 box11439_13_gram125
private theorem box11439_13_gram123_checked : box11439_13_gram123.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram123_run box11439_13_gram123_left_eq box11439_13_gram123_right_eq box11439_13_gram124_checked box11439_13_gram125_checked

private theorem box11439_13_gram126_run : box11439_13_gram122_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram122_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram122_right

private def box11439_13_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram122_right 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram126_left : Option (Grid 12) := box11439_13_gram126_leftRows.map Grid.ofRows
private theorem box11439_13_gram126_left_eq : splitChild? row11439Orientation.signs box11439_13_gram122_right 0 0 3 5 (-49567400658333) false = box11439_13_gram126_left := by decide +kernel

private def box11439_13_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram122_right 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram126_right : Option (Grid 12) := box11439_13_gram126_rightRows.map Grid.ofRows
private theorem box11439_13_gram126_right_eq : splitChild? row11439Orientation.signs box11439_13_gram122_right 0 0 3 5 (-49567400658333) true = box11439_13_gram126_right := by decide +kernel

private def box11439_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram126_left.bind (run row11439Orientation.signs 10 0x432032a5a2434031425043104253405340314350))).map Grid.toRows)
private def box11439_13_gram127_run0 : Option (Grid 12) := box11439_13_gram127_run0Rows.map Grid.ofRows
private theorem box11439_13_gram127_run0_eq : (box11439_13_gram126_left.bind (run row11439Orientation.signs 10 0x432032a5a2434031425043104253405340314350)) = box11439_13_gram127_run0 := by decide +kernel

private theorem box11439_13_gram127_run : box11439_13_gram126_left.bind (run row11439Orientation.signs 10 0x432032a5a2434031425043104253405340314350) = box11439_13_gram127_run0 :=
  box11439_13_gram127_run0_eq

def box11439_13_gram127 : Tree 12 := .close 10 0x432032a5a2434031425043104253405340314350
private theorem box11439_13_gram127_checked : box11439_13_gram127.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram126_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram127_run (by decide +kernel)

private def box11439_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram126_right.bind (run row11439Orientation.signs 8 0x3241213032a53270a27676a5a7537053))).map Grid.toRows)
private def box11439_13_gram128_run0 : Option (Grid 12) := box11439_13_gram128_run0Rows.map Grid.ofRows
private theorem box11439_13_gram128_run0_eq : (box11439_13_gram126_right.bind (run row11439Orientation.signs 8 0x3241213032a53270a27676a5a7537053)) = box11439_13_gram128_run0 := by decide +kernel

private theorem box11439_13_gram128_run : box11439_13_gram126_right.bind (run row11439Orientation.signs 8 0x3241213032a53270a27676a5a7537053) = box11439_13_gram128_run0 :=
  box11439_13_gram128_run0_eq

def box11439_13_gram128 : Tree 12 := .close 8 0x3241213032a53270a27676a5a7537053
private theorem box11439_13_gram128_checked : box11439_13_gram128.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram126_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram128_run (by decide +kernel)

def box11439_13_gram126 : Tree 12 := .split 0 0x0 3 5 (-49567400658333) box11439_13_gram127 box11439_13_gram128
private theorem box11439_13_gram126_checked : box11439_13_gram126.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram122_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram126_run box11439_13_gram126_left_eq box11439_13_gram126_right_eq box11439_13_gram127_checked box11439_13_gram128_checked

def box11439_13_gram122 : Tree 12 := .split 0 0x0 3 10 (-95661427252296) box11439_13_gram123 box11439_13_gram126
private theorem box11439_13_gram122_checked : box11439_13_gram122.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram121_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram122_run box11439_13_gram122_left_eq box11439_13_gram122_right_eq box11439_13_gram123_checked box11439_13_gram126_checked

private def box11439_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram121_right.bind (run row11439Orientation.signs 5 0x40314310405340314350))).map Grid.toRows)
private def box11439_13_gram129_run0 : Option (Grid 12) := box11439_13_gram129_run0Rows.map Grid.ofRows
private theorem box11439_13_gram129_run0_eq : (box11439_13_gram121_right.bind (run row11439Orientation.signs 5 0x40314310405340314350)) = box11439_13_gram129_run0 := by decide +kernel

private theorem box11439_13_gram129_run : box11439_13_gram121_right.bind (run row11439Orientation.signs 5 0x40314310405340314350) = box11439_13_gram129_run0 :=
  box11439_13_gram129_run0_eq

def box11439_13_gram129 : Tree 12 := .close 5 0x40314310405340314350
private theorem box11439_13_gram129_checked : box11439_13_gram129.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram121_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram129_run (by decide +kernel)

def box11439_13_gram121 : Tree 12 := .split 0 0x0 0 5 (156870775212408) box11439_13_gram122 box11439_13_gram129
private theorem box11439_13_gram121_checked : box11439_13_gram121.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram119_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram121_run box11439_13_gram121_left_eq box11439_13_gram121_right_eq box11439_13_gram122_checked box11439_13_gram129_checked

def box11439_13_gram119 : Tree 12 := .split 2 0x40314310 3 5 (-71452509214338) box11439_13_gram120 box11439_13_gram121
private theorem box11439_13_gram119_checked : box11439_13_gram119.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram118_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram119_run box11439_13_gram119_left_eq box11439_13_gram119_right_eq box11439_13_gram120_checked box11439_13_gram121_checked

private def box11439_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram118_right.bind (run row11439Orientation.signs 7 0x4310403143104031431040314310))).map Grid.toRows)
private def box11439_13_gram130_run0 : Option (Grid 12) := box11439_13_gram130_run0Rows.map Grid.ofRows
private theorem box11439_13_gram130_run0_eq : (box11439_13_gram118_right.bind (run row11439Orientation.signs 7 0x4310403143104031431040314310)) = box11439_13_gram130_run0 := by decide +kernel

private theorem box11439_13_gram130_run : box11439_13_gram118_right.bind (run row11439Orientation.signs 7 0x4310403143104031431040314310) = box11439_13_gram130_run0 :=
  box11439_13_gram130_run0_eq

private def box11439_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram130_run0 0 0 3 5 (-71452509214338) false).map Grid.toRows)
private def box11439_13_gram130_left : Option (Grid 12) := box11439_13_gram130_leftRows.map Grid.ofRows
private theorem box11439_13_gram130_left_eq : splitChild? row11439Orientation.signs box11439_13_gram130_run0 0 0 3 5 (-71452509214338) false = box11439_13_gram130_left := by decide +kernel

private def box11439_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram130_run0 0 0 3 5 (-71452509214338) true).map Grid.toRows)
private def box11439_13_gram130_right : Option (Grid 12) := box11439_13_gram130_rightRows.map Grid.ofRows
private theorem box11439_13_gram130_right_eq : splitChild? row11439Orientation.signs box11439_13_gram130_run0 0 0 3 5 (-71452509214338) true = box11439_13_gram130_right := by decide +kernel

private def box11439_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram130_left.bind (run row11439Orientation.signs 5 0x40314310405340314350))).map Grid.toRows)
private def box11439_13_gram131_run0 : Option (Grid 12) := box11439_13_gram131_run0Rows.map Grid.ofRows
private theorem box11439_13_gram131_run0_eq : (box11439_13_gram130_left.bind (run row11439Orientation.signs 5 0x40314310405340314350)) = box11439_13_gram131_run0 := by decide +kernel

private theorem box11439_13_gram131_run : box11439_13_gram130_left.bind (run row11439Orientation.signs 5 0x40314310405340314350) = box11439_13_gram131_run0 :=
  box11439_13_gram131_run0_eq

def box11439_13_gram131 : Tree 12 := .close 5 0x40314310405340314350
private theorem box11439_13_gram131_checked : box11439_13_gram131.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram130_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram131_run (by decide +kernel)

private def box11439_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram130_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_13_gram132_run0 : Option (Grid 12) := box11439_13_gram132_run0Rows.map Grid.ofRows
private theorem box11439_13_gram132_run0_eq : (box11439_13_gram130_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_13_gram132_run0 := by decide +kernel

private theorem box11439_13_gram132_run : box11439_13_gram130_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_13_gram132_run0 :=
  box11439_13_gram132_run0_eq

private def box11439_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram132_run0 0 0 0 5 (156870775212408) false).map Grid.toRows)
private def box11439_13_gram132_left : Option (Grid 12) := box11439_13_gram132_leftRows.map Grid.ofRows
private theorem box11439_13_gram132_left_eq : splitChild? row11439Orientation.signs box11439_13_gram132_run0 0 0 0 5 (156870775212408) false = box11439_13_gram132_left := by decide +kernel

private def box11439_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram132_run0 0 0 0 5 (156870775212408) true).map Grid.toRows)
private def box11439_13_gram132_right : Option (Grid 12) := box11439_13_gram132_rightRows.map Grid.ofRows
private theorem box11439_13_gram132_right_eq : splitChild? row11439Orientation.signs box11439_13_gram132_run0 0 0 0 5 (156870775212408) true = box11439_13_gram132_right := by decide +kernel

private def box11439_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram132_left.bind (run row11439Orientation.signs 2 0xa2434250))).map Grid.toRows)
private def box11439_13_gram133_run0 : Option (Grid 12) := box11439_13_gram133_run0Rows.map Grid.ofRows
private theorem box11439_13_gram133_run0_eq : (box11439_13_gram132_left.bind (run row11439Orientation.signs 2 0xa2434250)) = box11439_13_gram133_run0 := by decide +kernel

private theorem box11439_13_gram133_run : box11439_13_gram132_left.bind (run row11439Orientation.signs 2 0xa2434250) = box11439_13_gram133_run0 :=
  box11439_13_gram133_run0_eq

private def box11439_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram133_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box11439_13_gram133_left : Option (Grid 12) := box11439_13_gram133_leftRows.map Grid.ofRows
private theorem box11439_13_gram133_left_eq : splitChild? row11439Orientation.signs box11439_13_gram133_run0 0 0 3 10 (-50342003818984) false = box11439_13_gram133_left := by decide +kernel

private def box11439_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram133_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box11439_13_gram133_right : Option (Grid 12) := box11439_13_gram133_rightRows.map Grid.ofRows
private theorem box11439_13_gram133_right_eq : splitChild? row11439Orientation.signs box11439_13_gram133_run0 0 0 3 10 (-50342003818984) true = box11439_13_gram133_right := by decide +kernel

private theorem box11439_13_gram134_run : box11439_13_gram133_left.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram133_left :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram133_left

private def box11439_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram133_left 0 0 3 5 (-49567400658333) false).map Grid.toRows)
private def box11439_13_gram134_left : Option (Grid 12) := box11439_13_gram134_leftRows.map Grid.ofRows
private theorem box11439_13_gram134_left_eq : splitChild? row11439Orientation.signs box11439_13_gram133_left 0 0 3 5 (-49567400658333) false = box11439_13_gram134_left := by decide +kernel

private def box11439_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram133_left 0 0 3 5 (-49567400658333) true).map Grid.toRows)
private def box11439_13_gram134_right : Option (Grid 12) := box11439_13_gram134_rightRows.map Grid.ofRows
private theorem box11439_13_gram134_right_eq : splitChild? row11439Orientation.signs box11439_13_gram133_left 0 0 3 5 (-49567400658333) true = box11439_13_gram134_right := by decide +kernel

private def box11439_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram134_left.bind (run row11439Orientation.signs 5 0x3241213032a5a2434350))).map Grid.toRows)
private def box11439_13_gram135_run0 : Option (Grid 12) := box11439_13_gram135_run0Rows.map Grid.ofRows
private theorem box11439_13_gram135_run0_eq : (box11439_13_gram134_left.bind (run row11439Orientation.signs 5 0x3241213032a5a2434350)) = box11439_13_gram135_run0 := by decide +kernel

private theorem box11439_13_gram135_run : box11439_13_gram134_left.bind (run row11439Orientation.signs 5 0x3241213032a5a2434350) = box11439_13_gram135_run0 :=
  box11439_13_gram135_run0_eq

def box11439_13_gram135 : Tree 12 := .close 5 0x3241213032a5a2434350
private theorem box11439_13_gram135_checked : box11439_13_gram135.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram134_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram135_run (by decide +kernel)

private def box11439_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram134_right.bind (run row11439Orientation.signs 13 0x312032a5a253a24332412130432032a54253a243327032a57053))).map Grid.toRows)
private def box11439_13_gram136_run0 : Option (Grid 12) := box11439_13_gram136_run0Rows.map Grid.ofRows
private theorem box11439_13_gram136_run0_eq : (box11439_13_gram134_right.bind (run row11439Orientation.signs 13 0x312032a5a253a24332412130432032a54253a243327032a57053)) = box11439_13_gram136_run0 := by decide +kernel

private theorem box11439_13_gram136_run : box11439_13_gram134_right.bind (run row11439Orientation.signs 13 0x312032a5a253a24332412130432032a54253a243327032a57053) = box11439_13_gram136_run0 :=
  box11439_13_gram136_run0_eq

def box11439_13_gram136 : Tree 12 := .close 13 0x312032a5a253a24332412130432032a54253a243327032a57053
private theorem box11439_13_gram136_checked : box11439_13_gram136.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram134_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram136_run (by decide +kernel)

def box11439_13_gram134 : Tree 12 := .split 0 0x0 3 5 (-49567400658333) box11439_13_gram135 box11439_13_gram136
private theorem box11439_13_gram134_checked : box11439_13_gram134.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram133_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram134_run box11439_13_gram134_left_eq box11439_13_gram134_right_eq box11439_13_gram135_checked box11439_13_gram136_checked

private def box11439_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram133_right.bind (run row11439Orientation.signs 6 0xa253a2433241213032a5a243))).map Grid.toRows)
private def box11439_13_gram137_run0 : Option (Grid 12) := box11439_13_gram137_run0Rows.map Grid.ofRows
private theorem box11439_13_gram137_run0_eq : (box11439_13_gram133_right.bind (run row11439Orientation.signs 6 0xa253a2433241213032a5a243)) = box11439_13_gram137_run0 := by decide +kernel

private theorem box11439_13_gram137_run : box11439_13_gram133_right.bind (run row11439Orientation.signs 6 0xa253a2433241213032a5a243) = box11439_13_gram137_run0 :=
  box11439_13_gram137_run0_eq

def box11439_13_gram137 : Tree 12 := .close 6 0xa253a2433241213032a5a243
private theorem box11439_13_gram137_checked : box11439_13_gram137.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram133_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram137_run (by decide +kernel)

def box11439_13_gram133 : Tree 12 := .split 2 0xa2434250 3 10 (-50342003818984) box11439_13_gram134 box11439_13_gram137
private theorem box11439_13_gram133_checked : box11439_13_gram133.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram132_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram133_run box11439_13_gram133_left_eq box11439_13_gram133_right_eq box11439_13_gram134_checked box11439_13_gram137_checked

private def box11439_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram132_right.bind (run row11439Orientation.signs 7 0x423032a54053a243403143504250))).map Grid.toRows)
private def box11439_13_gram138_run0 : Option (Grid 12) := box11439_13_gram138_run0Rows.map Grid.ofRows
private theorem box11439_13_gram138_run0_eq : (box11439_13_gram132_right.bind (run row11439Orientation.signs 7 0x423032a54053a243403143504250)) = box11439_13_gram138_run0 := by decide +kernel

private theorem box11439_13_gram138_run : box11439_13_gram132_right.bind (run row11439Orientation.signs 7 0x423032a54053a243403143504250) = box11439_13_gram138_run0 :=
  box11439_13_gram138_run0_eq

def box11439_13_gram138 : Tree 12 := .close 7 0x423032a54053a243403143504250
private theorem box11439_13_gram138_checked : box11439_13_gram138.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram132_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram138_run (by decide +kernel)

def box11439_13_gram132 : Tree 12 := .split 2 0x32707053 0 5 (156870775212408) box11439_13_gram133 box11439_13_gram138
private theorem box11439_13_gram132_checked : box11439_13_gram132.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram130_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram132_run box11439_13_gram132_left_eq box11439_13_gram132_right_eq box11439_13_gram133_checked box11439_13_gram138_checked

def box11439_13_gram130 : Tree 12 := .split 7 0x4310403143104031431040314310 3 5 (-71452509214338) box11439_13_gram131 box11439_13_gram132
private theorem box11439_13_gram130_checked : box11439_13_gram130.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram118_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram130_run box11439_13_gram130_left_eq box11439_13_gram130_right_eq box11439_13_gram131_checked box11439_13_gram132_checked

def box11439_13_gram118 : Tree 12 := .split 5 0x40314310403143104053 3 10 (-73001715535640) box11439_13_gram119 box11439_13_gram130
private theorem box11439_13_gram118_checked : box11439_13_gram118.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram118_run box11439_13_gram118_left_eq box11439_13_gram118_right_eq box11439_13_gram119_checked box11439_13_gram130_checked

def box11439_13_gram82 : Tree 12 := .split 0 0x0 0 5 (113807947509048) box11439_13_gram83 box11439_13_gram118
private theorem box11439_13_gram82_checked : box11439_13_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram80_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram82_run box11439_13_gram82_left_eq box11439_13_gram82_right_eq box11439_13_gram83_checked box11439_13_gram118_checked

def box11439_13_gram80 : Tree 12 := .split 0 0x0 3 5 (-115222726326348) box11439_13_gram81 box11439_13_gram82
theorem box11439_13_gram80_checked : box11439_13_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram80_run box11439_13_gram80_left_eq box11439_13_gram80_right_eq box11439_13_gram81_checked box11439_13_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
