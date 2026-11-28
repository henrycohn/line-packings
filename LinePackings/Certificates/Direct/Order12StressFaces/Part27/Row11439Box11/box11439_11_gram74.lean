module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

/-! # Gram checks for row 11439 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_11_gram74_run : box11439_11_gram0_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram0_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram0_right

private def box11439_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram0_right 0 0 3 5 (-116026646068587) false).map Grid.toRows)
private def box11439_11_gram74_left : Option (Grid 12) := box11439_11_gram74_leftRows.map Grid.ofRows
private theorem box11439_11_gram74_left_eq : splitChild? row11439Orientation.signs box11439_11_gram0_right 0 0 3 5 (-116026646068587) false = box11439_11_gram74_left := by decide +kernel

private def box11439_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram0_right 0 0 3 5 (-116026646068587) true).map Grid.toRows)
private def box11439_11_gram74_right : Option (Grid 12) := box11439_11_gram74_rightRows.map Grid.ofRows
private theorem box11439_11_gram74_right_eq : splitChild? row11439Orientation.signs box11439_11_gram0_right 0 0 3 5 (-116026646068587) true = box11439_11_gram74_right := by decide +kernel

private def box11439_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram74_left.bind (run row11439Orientation.signs 20 0xa432324121304320421032414031213043203241403121304320324140312130321043a542532153))).map Grid.toRows)
private def box11439_11_gram75_run0 : Option (Grid 12) := box11439_11_gram75_run0Rows.map Grid.ofRows
private theorem box11439_11_gram75_run0_eq : (box11439_11_gram74_left.bind (run row11439Orientation.signs 20 0xa432324121304320421032414031213043203241403121304320324140312130321043a542532153)) = box11439_11_gram75_run0 := by decide +kernel

private theorem box11439_11_gram75_run : box11439_11_gram74_left.bind (run row11439Orientation.signs 20 0xa432324121304320421032414031213043203241403121304320324140312130321043a542532153) = box11439_11_gram75_run0 :=
  box11439_11_gram75_run0_eq

def box11439_11_gram75 : Tree 12 := .close 20 0xa432324121304320421032414031213043203241403121304320324140312130321043a542532153
private theorem box11439_11_gram75_checked : box11439_11_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram75_run (by decide +kernel)

private theorem box11439_11_gram76_run : box11439_11_gram74_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram74_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram74_right

private def box11439_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram74_right 0 0 0 5 (113624103092562) false).map Grid.toRows)
private def box11439_11_gram76_left : Option (Grid 12) := box11439_11_gram76_leftRows.map Grid.ofRows
private theorem box11439_11_gram76_left_eq : splitChild? row11439Orientation.signs box11439_11_gram74_right 0 0 0 5 (113624103092562) false = box11439_11_gram76_left := by decide +kernel

private def box11439_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram74_right 0 0 0 5 (113624103092562) true).map Grid.toRows)
private def box11439_11_gram76_right : Option (Grid 12) := box11439_11_gram76_rightRows.map Grid.ofRows
private theorem box11439_11_gram76_right_eq : splitChild? row11439Orientation.signs box11439_11_gram74_right 0 0 0 5 (113624103092562) true = box11439_11_gram76_right := by decide +kernel

private theorem box11439_11_gram77_run : box11439_11_gram76_left.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram76_left :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram76_left

private def box11439_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram76_left 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box11439_11_gram77_left : Option (Grid 12) := box11439_11_gram77_leftRows.map Grid.ofRows
private theorem box11439_11_gram77_left_eq : splitChild? row11439Orientation.signs box11439_11_gram76_left 0 0 3 10 (-71177256309251) false = box11439_11_gram77_left := by decide +kernel

private def box11439_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram76_left 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box11439_11_gram77_right : Option (Grid 12) := box11439_11_gram77_rightRows.map Grid.ofRows
private theorem box11439_11_gram77_right_eq : splitChild? row11439Orientation.signs box11439_11_gram76_left 0 0 3 10 (-71177256309251) true = box11439_11_gram77_right := by decide +kernel

private theorem box11439_11_gram78_run : box11439_11_gram77_left.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram77_left :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram77_left

private def box11439_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram77_left 0 0 3 5 (-70761308236843) false).map Grid.toRows)
private def box11439_11_gram78_left : Option (Grid 12) := box11439_11_gram78_leftRows.map Grid.ofRows
private theorem box11439_11_gram78_left_eq : splitChild? row11439Orientation.signs box11439_11_gram77_left 0 0 3 5 (-70761308236843) false = box11439_11_gram78_left := by decide +kernel

private def box11439_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram77_left 0 0 3 5 (-70761308236843) true).map Grid.toRows)
private def box11439_11_gram78_right : Option (Grid 12) := box11439_11_gram78_rightRows.map Grid.ofRows
private theorem box11439_11_gram78_right_eq : splitChild? row11439Orientation.signs box11439_11_gram77_left 0 0 3 5 (-70761308236843) true = box11439_11_gram78_right := by decide +kernel

private def box11439_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram78_left.bind (run row11439Orientation.signs 3 0xa27585a3a753))).map Grid.toRows)
private def box11439_11_gram79_run0 : Option (Grid 12) := box11439_11_gram79_run0Rows.map Grid.ofRows
private theorem box11439_11_gram79_run0_eq : (box11439_11_gram78_left.bind (run row11439Orientation.signs 3 0xa27585a3a753)) = box11439_11_gram79_run0 := by decide +kernel

private theorem box11439_11_gram79_run : box11439_11_gram78_left.bind (run row11439Orientation.signs 3 0xa27585a3a753) = box11439_11_gram79_run0 :=
  box11439_11_gram79_run0_eq

private def box11439_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram79_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box11439_11_gram79_left : Option (Grid 12) := box11439_11_gram79_leftRows.map Grid.ofRows
private theorem box11439_11_gram79_left_eq : splitChild? row11439Orientation.signs box11439_11_gram79_run0 0 0 0 5 (69560036748830) false = box11439_11_gram79_left := by decide +kernel

private def box11439_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram79_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box11439_11_gram79_right : Option (Grid 12) := box11439_11_gram79_rightRows.map Grid.ofRows
private theorem box11439_11_gram79_right_eq : splitChild? row11439Orientation.signs box11439_11_gram79_run0 0 0 0 5 (69560036748830) true = box11439_11_gram79_right := by decide +kernel

private def box11439_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram79_left.bind (run row11439Orientation.signs 24 0xa183a372a152a73272a1a231a721213032a5a183a152a271815051203210a183a1528150213051203210213032102150))).map Grid.toRows)
private def box11439_11_gram80_run0 : Option (Grid 12) := box11439_11_gram80_run0Rows.map Grid.ofRows
private theorem box11439_11_gram80_run0_eq : (box11439_11_gram79_left.bind (run row11439Orientation.signs 24 0xa183a372a152a73272a1a231a721213032a5a183a152a271815051203210a183a1528150213051203210213032102150)) = box11439_11_gram80_run0 := by decide +kernel

private theorem box11439_11_gram80_run : box11439_11_gram79_left.bind (run row11439Orientation.signs 24 0xa183a372a152a73272a1a231a721213032a5a183a152a271815051203210a183a1528150213051203210213032102150) = box11439_11_gram80_run0 :=
  box11439_11_gram80_run0_eq

def box11439_11_gram80 : Tree 12 := .close 24 0xa183a372a152a73272a1a231a721213032a5a183a152a271815051203210a183a1528150213051203210213032102150
private theorem box11439_11_gram80_checked : box11439_11_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram80_run (by decide +kernel)

private theorem box11439_11_gram81_run : box11439_11_gram79_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram79_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram79_right

private def box11439_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram79_right 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box11439_11_gram81_left : Option (Grid 12) := box11439_11_gram81_leftRows.map Grid.ofRows
private theorem box11439_11_gram81_left_eq : splitChild? row11439Orientation.signs box11439_11_gram79_right 0 0 3 10 (-94017899261327) false = box11439_11_gram81_left := by decide +kernel

private def box11439_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram79_right 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box11439_11_gram81_right : Option (Grid 12) := box11439_11_gram81_rightRows.map Grid.ofRows
private theorem box11439_11_gram81_right_eq : splitChild? row11439Orientation.signs box11439_11_gram79_right 0 0 3 10 (-94017899261327) true = box11439_11_gram81_right := by decide +kernel

private def box11439_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram81_left.bind (run row11439Orientation.signs 7 0x2130327070a57083a05287a385a3))).map Grid.toRows)
private def box11439_11_gram82_run0 : Option (Grid 12) := box11439_11_gram82_run0Rows.map Grid.ofRows
private theorem box11439_11_gram82_run0_eq : (box11439_11_gram81_left.bind (run row11439Orientation.signs 7 0x2130327070a57083a05287a385a3)) = box11439_11_gram82_run0 := by decide +kernel

private theorem box11439_11_gram82_run : box11439_11_gram81_left.bind (run row11439Orientation.signs 7 0x2130327070a57083a05287a385a3) = box11439_11_gram82_run0 :=
  box11439_11_gram82_run0_eq

private def box11439_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram82_run0 0 0 3 5 (-93393977152715) false).map Grid.toRows)
private def box11439_11_gram82_left : Option (Grid 12) := box11439_11_gram82_leftRows.map Grid.ofRows
private theorem box11439_11_gram82_left_eq : splitChild? row11439Orientation.signs box11439_11_gram82_run0 0 0 3 5 (-93393977152715) false = box11439_11_gram82_left := by decide +kernel

private def box11439_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram82_run0 0 0 3 5 (-93393977152715) true).map Grid.toRows)
private def box11439_11_gram82_right : Option (Grid 12) := box11439_11_gram82_rightRows.map Grid.ofRows
private theorem box11439_11_gram82_right_eq : splitChild? row11439Orientation.signs box11439_11_gram82_run0 0 0 3 5 (-93393977152715) true = box11439_11_gram82_right := by decide +kernel

private def box11439_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram82_left.bind (run row11439Orientation.signs 16 0x107371a2a172a1527032a271a7212130321021a7a275a154a183a75381505130))).map Grid.toRows)
private def box11439_11_gram83_run0 : Option (Grid 12) := box11439_11_gram83_run0Rows.map Grid.ofRows
private theorem box11439_11_gram83_run0_eq : (box11439_11_gram82_left.bind (run row11439Orientation.signs 16 0x107371a2a172a1527032a271a7212130321021a7a275a154a183a75381505130)) = box11439_11_gram83_run0 := by decide +kernel

private theorem box11439_11_gram83_run : box11439_11_gram82_left.bind (run row11439Orientation.signs 16 0x107371a2a172a1527032a271a7212130321021a7a275a154a183a75381505130) = box11439_11_gram83_run0 :=
  box11439_11_gram83_run0_eq

def box11439_11_gram83 : Tree 12 := .close 16 0x107371a2a172a1527032a271a7212130321021a7a275a154a183a75381505130
private theorem box11439_11_gram83_checked : box11439_11_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram82_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram83_run (by decide +kernel)

private def box11439_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram82_right.bind (run row11439Orientation.signs 21 0xa170a730713070a880a770a3a183a0738753a052a271817087a385a3a1837083a1738173a75387537053))).map Grid.toRows)
private def box11439_11_gram84_run0 : Option (Grid 12) := box11439_11_gram84_run0Rows.map Grid.ofRows
private theorem box11439_11_gram84_run0_eq : (box11439_11_gram82_right.bind (run row11439Orientation.signs 21 0xa170a730713070a880a770a3a183a0738753a052a271817087a385a3a1837083a1738173a75387537053)) = box11439_11_gram84_run0 := by decide +kernel

private theorem box11439_11_gram84_run : box11439_11_gram82_right.bind (run row11439Orientation.signs 21 0xa170a730713070a880a770a3a183a0738753a052a271817087a385a3a1837083a1738173a75387537053) = box11439_11_gram84_run0 :=
  box11439_11_gram84_run0_eq

def box11439_11_gram84 : Tree 12 := .close 21 0xa170a730713070a880a770a3a183a0738753a052a271817087a385a3a1837083a1738173a75387537053
private theorem box11439_11_gram84_checked : box11439_11_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram84_run (by decide +kernel)

def box11439_11_gram82 : Tree 12 := .split 7 0x2130327070a57083a05287a385a3 3 5 (-93393977152715) box11439_11_gram83 box11439_11_gram84
private theorem box11439_11_gram82_checked : box11439_11_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram82_run box11439_11_gram82_left_eq box11439_11_gram82_right_eq box11439_11_gram83_checked box11439_11_gram84_checked

private def box11439_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram81_right.bind (run row11439Orientation.signs 17 0xa083807387a0a780873070a3875385a070a5a043a052403143a5a27585a3a083a753))).map Grid.toRows)
private def box11439_11_gram85_run0 : Option (Grid 12) := box11439_11_gram85_run0Rows.map Grid.ofRows
private theorem box11439_11_gram85_run0_eq : (box11439_11_gram81_right.bind (run row11439Orientation.signs 17 0xa083807387a0a780873070a3875385a070a5a043a052403143a5a27585a3a083a753)) = box11439_11_gram85_run0 := by decide +kernel

private theorem box11439_11_gram85_run : box11439_11_gram81_right.bind (run row11439Orientation.signs 17 0xa083807387a0a780873070a3875385a070a5a043a052403143a5a27585a3a083a753) = box11439_11_gram85_run0 :=
  box11439_11_gram85_run0_eq

def box11439_11_gram85 : Tree 12 := .close 17 0xa083807387a0a780873070a3875385a070a5a043a052403143a5a27585a3a083a753
private theorem box11439_11_gram85_checked : box11439_11_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram85_run (by decide +kernel)

def box11439_11_gram81 : Tree 12 := .split 0 0x0 3 10 (-94017899261327) box11439_11_gram82 box11439_11_gram85
private theorem box11439_11_gram81_checked : box11439_11_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram79_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram81_run box11439_11_gram81_left_eq box11439_11_gram81_right_eq box11439_11_gram82_checked box11439_11_gram85_checked

def box11439_11_gram79 : Tree 12 := .split 3 0xa27585a3a753 0 5 (69560036748830) box11439_11_gram80 box11439_11_gram81
private theorem box11439_11_gram79_checked : box11439_11_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram78_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram79_run box11439_11_gram79_left_eq box11439_11_gram79_right_eq box11439_11_gram80_checked box11439_11_gram81_checked

private theorem box11439_11_gram86_run : box11439_11_gram78_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram78_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram78_right

private def box11439_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram78_right 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box11439_11_gram86_left : Option (Grid 12) := box11439_11_gram86_leftRows.map Grid.ofRows
private theorem box11439_11_gram86_left_eq : splitChild? row11439Orientation.signs box11439_11_gram78_right 0 0 0 5 (69560036748830) false = box11439_11_gram86_left := by decide +kernel

private def box11439_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram78_right 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box11439_11_gram86_right : Option (Grid 12) := box11439_11_gram86_rightRows.map Grid.ofRows
private theorem box11439_11_gram86_right_eq : splitChild? row11439Orientation.signs box11439_11_gram78_right 0 0 0 5 (69560036748830) true = box11439_11_gram86_right := by decide +kernel

private def box11439_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram86_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_11_gram87_run0 : Option (Grid 12) := box11439_11_gram87_run0Rows.map Grid.ofRows
private theorem box11439_11_gram87_run0_eq : (box11439_11_gram86_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_11_gram87_run0 := by decide +kernel

private theorem box11439_11_gram87_run : box11439_11_gram86_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_11_gram87_run0 :=
  box11439_11_gram87_run0_eq

def box11439_11_gram87 : Tree 12 := .close 3 0x312021505130
private theorem box11439_11_gram87_checked : box11439_11_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram87_run (by decide +kernel)

private theorem box11439_11_gram88_run : box11439_11_gram86_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram86_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram86_right

private def box11439_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram86_right 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box11439_11_gram88_left : Option (Grid 12) := box11439_11_gram88_leftRows.map Grid.ofRows
private theorem box11439_11_gram88_left_eq : splitChild? row11439Orientation.signs box11439_11_gram86_right 0 0 3 10 (-94017899261327) false = box11439_11_gram88_left := by decide +kernel

private def box11439_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram86_right 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box11439_11_gram88_right : Option (Grid 12) := box11439_11_gram88_rightRows.map Grid.ofRows
private theorem box11439_11_gram88_right_eq : splitChild? row11439Orientation.signs box11439_11_gram86_right 0 0 3 10 (-94017899261327) true = box11439_11_gram88_right := by decide +kernel

private theorem box11439_11_gram89_run : box11439_11_gram88_left.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram88_left :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram88_left

private def box11439_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram88_left 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram89_left : Option (Grid 12) := box11439_11_gram89_leftRows.map Grid.ofRows
private theorem box11439_11_gram89_left_eq : splitChild? row11439Orientation.signs box11439_11_gram88_left 0 0 3 5 (-48128639320971) false = box11439_11_gram89_left := by decide +kernel

private def box11439_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram88_left 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram89_right : Option (Grid 12) := box11439_11_gram89_rightRows.map Grid.ofRows
private theorem box11439_11_gram89_right_eq : splitChild? row11439Orientation.signs box11439_11_gram88_left 0 0 3 5 (-48128639320971) true = box11439_11_gram89_right := by decide +kernel

private def box11439_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram89_left.bind (run row11439Orientation.signs 6 0xa0737083875385a3a7537053))).map Grid.toRows)
private def box11439_11_gram90_run0 : Option (Grid 12) := box11439_11_gram90_run0Rows.map Grid.ofRows
private theorem box11439_11_gram90_run0_eq : (box11439_11_gram89_left.bind (run row11439Orientation.signs 6 0xa0737083875385a3a7537053)) = box11439_11_gram90_run0 := by decide +kernel

private theorem box11439_11_gram90_run : box11439_11_gram89_left.bind (run row11439Orientation.signs 6 0xa0737083875385a3a7537053) = box11439_11_gram90_run0 :=
  box11439_11_gram90_run0_eq

private def box11439_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram90_run0 0 0 0 5 (91592069920696) false).map Grid.toRows)
private def box11439_11_gram90_left : Option (Grid 12) := box11439_11_gram90_leftRows.map Grid.ofRows
private theorem box11439_11_gram90_left_eq : splitChild? row11439Orientation.signs box11439_11_gram90_run0 0 0 0 5 (91592069920696) false = box11439_11_gram90_left := by decide +kernel

private def box11439_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram90_run0 0 0 0 5 (91592069920696) true).map Grid.toRows)
private def box11439_11_gram90_right : Option (Grid 12) := box11439_11_gram90_rightRows.map Grid.ofRows
private theorem box11439_11_gram90_right_eq : splitChild? row11439Orientation.signs box11439_11_gram90_run0 0 0 0 5 (91592069920696) true = box11439_11_gram90_right := by decide +kernel

private def box11439_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram90_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130))).map Grid.toRows)
private def box11439_11_gram91_run0 : Option (Grid 12) := box11439_11_gram91_run0Rows.map Grid.ofRows
private theorem box11439_11_gram91_run0_eq : (box11439_11_gram90_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130)) = box11439_11_gram91_run0 := by decide +kernel

private theorem box11439_11_gram91_run : box11439_11_gram90_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130) = box11439_11_gram91_run0 :=
  box11439_11_gram91_run0_eq

def box11439_11_gram91 : Tree 12 := .close 9 0xa052a27121303210a183a053815021505130
private theorem box11439_11_gram91_checked : box11439_11_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram91_run (by decide +kernel)

private def box11439_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram90_right.bind (run row11439Orientation.signs 8 0xa052a271a150a1835183a05381505130))).map Grid.toRows)
private def box11439_11_gram92_run0 : Option (Grid 12) := box11439_11_gram92_run0Rows.map Grid.ofRows
private theorem box11439_11_gram92_run0_eq : (box11439_11_gram90_right.bind (run row11439Orientation.signs 8 0xa052a271a150a1835183a05381505130)) = box11439_11_gram92_run0 := by decide +kernel

private theorem box11439_11_gram92_run : box11439_11_gram90_right.bind (run row11439Orientation.signs 8 0xa052a271a150a1835183a05381505130) = box11439_11_gram92_run0 :=
  box11439_11_gram92_run0_eq

def box11439_11_gram92 : Tree 12 := .close 8 0xa052a271a150a1835183a05381505130
private theorem box11439_11_gram92_checked : box11439_11_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram92_run (by decide +kernel)

def box11439_11_gram90 : Tree 12 := .split 6 0xa0737083875385a3a7537053 0 5 (91592069920696) box11439_11_gram91 box11439_11_gram92
private theorem box11439_11_gram90_checked : box11439_11_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram90_run box11439_11_gram90_left_eq box11439_11_gram90_right_eq box11439_11_gram91_checked box11439_11_gram92_checked

private def box11439_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram89_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130))).map Grid.toRows)
private def box11439_11_gram93_run0 : Option (Grid 12) := box11439_11_gram93_run0Rows.map Grid.ofRows
private theorem box11439_11_gram93_run0_eq : (box11439_11_gram89_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130)) = box11439_11_gram93_run0 := by decide +kernel

private theorem box11439_11_gram93_run : box11439_11_gram89_right.bind (run row11439Orientation.signs 7 0x312032a5a27676a5a75321505130) = box11439_11_gram93_run0 :=
  box11439_11_gram93_run0_eq

def box11439_11_gram93 : Tree 12 := .close 7 0x312032a5a27676a5a75321505130
private theorem box11439_11_gram93_checked : box11439_11_gram93.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram93_run (by decide +kernel)

def box11439_11_gram89 : Tree 12 := .split 0 0x0 3 5 (-48128639320971) box11439_11_gram90 box11439_11_gram93
private theorem box11439_11_gram89_checked : box11439_11_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram88_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram89_run box11439_11_gram89_left_eq box11439_11_gram89_right_eq box11439_11_gram90_checked box11439_11_gram93_checked

private theorem box11439_11_gram94_run : box11439_11_gram88_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram88_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram88_right

private def box11439_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram88_right 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram94_left : Option (Grid 12) := box11439_11_gram94_leftRows.map Grid.ofRows
private theorem box11439_11_gram94_left_eq : splitChild? row11439Orientation.signs box11439_11_gram88_right 0 0 3 5 (-48128639320971) false = box11439_11_gram94_left := by decide +kernel

private def box11439_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram88_right 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram94_right : Option (Grid 12) := box11439_11_gram94_rightRows.map Grid.ofRows
private theorem box11439_11_gram94_right_eq : splitChild? row11439Orientation.signs box11439_11_gram88_right 0 0 3 5 (-48128639320971) true = box11439_11_gram94_right := by decide +kernel

private def box11439_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram94_left.bind (run row11439Orientation.signs 8 0xa07370a570838753a052a27585a3a753))).map Grid.toRows)
private def box11439_11_gram95_run0 : Option (Grid 12) := box11439_11_gram95_run0Rows.map Grid.ofRows
private theorem box11439_11_gram95_run0_eq : (box11439_11_gram94_left.bind (run row11439Orientation.signs 8 0xa07370a570838753a052a27585a3a753)) = box11439_11_gram95_run0 := by decide +kernel

private theorem box11439_11_gram95_run : box11439_11_gram94_left.bind (run row11439Orientation.signs 8 0xa07370a570838753a052a27585a3a753) = box11439_11_gram95_run0 :=
  box11439_11_gram95_run0_eq

private def box11439_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram95_run0 0 0 0 5 (91592069920696) false).map Grid.toRows)
private def box11439_11_gram95_left : Option (Grid 12) := box11439_11_gram95_leftRows.map Grid.ofRows
private theorem box11439_11_gram95_left_eq : splitChild? row11439Orientation.signs box11439_11_gram95_run0 0 0 0 5 (91592069920696) false = box11439_11_gram95_left := by decide +kernel

private def box11439_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram95_run0 0 0 0 5 (91592069920696) true).map Grid.toRows)
private def box11439_11_gram95_right : Option (Grid 12) := box11439_11_gram95_rightRows.map Grid.ofRows
private theorem box11439_11_gram95_right_eq : splitChild? row11439Orientation.signs box11439_11_gram95_run0 0 0 0 5 (91592069920696) true = box11439_11_gram95_right := by decide +kernel

private def box11439_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram95_left.bind (run row11439Orientation.signs 2 0xa053a052))).map Grid.toRows)
private def box11439_11_gram96_run0 : Option (Grid 12) := box11439_11_gram96_run0Rows.map Grid.ofRows
private theorem box11439_11_gram96_run0_eq : (box11439_11_gram95_left.bind (run row11439Orientation.signs 2 0xa053a052)) = box11439_11_gram96_run0 := by decide +kernel

private theorem box11439_11_gram96_run : box11439_11_gram95_left.bind (run row11439Orientation.signs 2 0xa053a052) = box11439_11_gram96_run0 :=
  box11439_11_gram96_run0_eq

def box11439_11_gram96 : Tree 12 := .close 2 0xa053a052
private theorem box11439_11_gram96_checked : box11439_11_gram96.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram95_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram96_run (by decide +kernel)

private def box11439_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram95_right.bind (run row11439Orientation.signs 16 0x872187a081a0a780a17021708230a130321082a570a3a183a052815021505130))).map Grid.toRows)
private def box11439_11_gram97_run0 : Option (Grid 12) := box11439_11_gram97_run0Rows.map Grid.ofRows
private theorem box11439_11_gram97_run0_eq : (box11439_11_gram95_right.bind (run row11439Orientation.signs 16 0x872187a081a0a780a17021708230a130321082a570a3a183a052815021505130)) = box11439_11_gram97_run0 := by decide +kernel

private theorem box11439_11_gram97_run : box11439_11_gram95_right.bind (run row11439Orientation.signs 16 0x872187a081a0a780a17021708230a130321082a570a3a183a052815021505130) = box11439_11_gram97_run0 :=
  box11439_11_gram97_run0_eq

def box11439_11_gram97 : Tree 12 := .close 16 0x872187a081a0a780a17021708230a130321082a570a3a183a052815021505130
private theorem box11439_11_gram97_checked : box11439_11_gram97.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram97_run (by decide +kernel)

def box11439_11_gram95 : Tree 12 := .split 8 0xa07370a570838753a052a27585a3a753 0 5 (91592069920696) box11439_11_gram96 box11439_11_gram97
private theorem box11439_11_gram95_checked : box11439_11_gram95.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram95_run box11439_11_gram95_left_eq box11439_11_gram95_right_eq box11439_11_gram96_checked box11439_11_gram97_checked

private def box11439_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram94_right.bind (run row11439Orientation.signs 8 0x321032a5a27321303210a75321505130))).map Grid.toRows)
private def box11439_11_gram98_run0 : Option (Grid 12) := box11439_11_gram98_run0Rows.map Grid.ofRows
private theorem box11439_11_gram98_run0_eq : (box11439_11_gram94_right.bind (run row11439Orientation.signs 8 0x321032a5a27321303210a75321505130)) = box11439_11_gram98_run0 := by decide +kernel

private theorem box11439_11_gram98_run : box11439_11_gram94_right.bind (run row11439Orientation.signs 8 0x321032a5a27321303210a75321505130) = box11439_11_gram98_run0 :=
  box11439_11_gram98_run0_eq

def box11439_11_gram98 : Tree 12 := .close 8 0x321032a5a27321303210a75321505130
private theorem box11439_11_gram98_checked : box11439_11_gram98.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram94_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram98_run (by decide +kernel)

def box11439_11_gram94 : Tree 12 := .split 0 0x0 3 5 (-48128639320971) box11439_11_gram95 box11439_11_gram98
private theorem box11439_11_gram94_checked : box11439_11_gram94.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram88_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram94_run box11439_11_gram94_left_eq box11439_11_gram94_right_eq box11439_11_gram95_checked box11439_11_gram98_checked

def box11439_11_gram88 : Tree 12 := .split 0 0x0 3 10 (-94017899261327) box11439_11_gram89 box11439_11_gram94
private theorem box11439_11_gram88_checked : box11439_11_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram86_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram88_run box11439_11_gram88_left_eq box11439_11_gram88_right_eq box11439_11_gram89_checked box11439_11_gram94_checked

def box11439_11_gram86 : Tree 12 := .split 0 0x0 0 5 (69560036748830) box11439_11_gram87 box11439_11_gram88
private theorem box11439_11_gram86_checked : box11439_11_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram78_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram86_run box11439_11_gram86_left_eq box11439_11_gram86_right_eq box11439_11_gram87_checked box11439_11_gram88_checked

def box11439_11_gram78 : Tree 12 := .split 0 0x0 3 5 (-70761308236843) box11439_11_gram79 box11439_11_gram86
private theorem box11439_11_gram78_checked : box11439_11_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram78_run box11439_11_gram78_left_eq box11439_11_gram78_right_eq box11439_11_gram79_checked box11439_11_gram86_checked

private def box11439_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram77_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_11_gram99_run0 : Option (Grid 12) := box11439_11_gram99_run0Rows.map Grid.ofRows
private theorem box11439_11_gram99_run0_eq : (box11439_11_gram77_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_11_gram99_run0 := by decide +kernel

private theorem box11439_11_gram99_run : box11439_11_gram77_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_11_gram99_run0 :=
  box11439_11_gram99_run0_eq

private def box11439_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram99_run0 0 0 3 5 (-70761308236843) false).map Grid.toRows)
private def box11439_11_gram99_left : Option (Grid 12) := box11439_11_gram99_leftRows.map Grid.ofRows
private theorem box11439_11_gram99_left_eq : splitChild? row11439Orientation.signs box11439_11_gram99_run0 0 0 3 5 (-70761308236843) false = box11439_11_gram99_left := by decide +kernel

private def box11439_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram99_run0 0 0 3 5 (-70761308236843) true).map Grid.toRows)
private def box11439_11_gram99_right : Option (Grid 12) := box11439_11_gram99_rightRows.map Grid.ofRows
private theorem box11439_11_gram99_right_eq : splitChild? row11439Orientation.signs box11439_11_gram99_run0 0 0 3 5 (-70761308236843) true = box11439_11_gram99_right := by decide +kernel

private def box11439_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram99_left.bind (run row11439Orientation.signs 5 0xa043403143a5a275a753))).map Grid.toRows)
private def box11439_11_gram100_run0 : Option (Grid 12) := box11439_11_gram100_run0Rows.map Grid.ofRows
private theorem box11439_11_gram100_run0_eq : (box11439_11_gram99_left.bind (run row11439Orientation.signs 5 0xa043403143a5a275a753)) = box11439_11_gram100_run0 := by decide +kernel

private theorem box11439_11_gram100_run : box11439_11_gram99_left.bind (run row11439Orientation.signs 5 0xa043403143a5a275a753) = box11439_11_gram100_run0 :=
  box11439_11_gram100_run0_eq

private def box11439_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram100_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box11439_11_gram100_left : Option (Grid 12) := box11439_11_gram100_leftRows.map Grid.ofRows
private theorem box11439_11_gram100_left_eq : splitChild? row11439Orientation.signs box11439_11_gram100_run0 0 0 0 5 (69560036748830) false = box11439_11_gram100_left := by decide +kernel

private def box11439_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram100_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box11439_11_gram100_right : Option (Grid 12) := box11439_11_gram100_rightRows.map Grid.ofRows
private theorem box11439_11_gram100_right_eq : splitChild? row11439Orientation.signs box11439_11_gram100_run0 0 0 0 5 (69560036748830) true = box11439_11_gram100_right := by decide +kernel

private def box11439_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram100_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150))).map Grid.toRows)
private def box11439_11_gram101_run0 : Option (Grid 12) := box11439_11_gram101_run0Rows.map Grid.ofRows
private theorem box11439_11_gram101_run0_eq : (box11439_11_gram100_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150)) = box11439_11_gram101_run0 := by decide +kernel

private theorem box11439_11_gram101_run : box11439_11_gram100_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150) = box11439_11_gram101_run0 :=
  box11439_11_gram101_run0_eq

def box11439_11_gram101 : Tree 12 := .close 5 0x312032a5a24332102150
private theorem box11439_11_gram101_checked : box11439_11_gram101.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram100_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram101_run (by decide +kernel)

private def box11439_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram100_right.bind (run row11439Orientation.signs 2 0x40a3a052))).map Grid.toRows)
private def box11439_11_gram102_run0 : Option (Grid 12) := box11439_11_gram102_run0Rows.map Grid.ofRows
private theorem box11439_11_gram102_run0_eq : (box11439_11_gram100_right.bind (run row11439Orientation.signs 2 0x40a3a052)) = box11439_11_gram102_run0 := by decide +kernel

private theorem box11439_11_gram102_run : box11439_11_gram100_right.bind (run row11439Orientation.signs 2 0x40a3a052) = box11439_11_gram102_run0 :=
  box11439_11_gram102_run0_eq

def box11439_11_gram102 : Tree 12 := .close 2 0x40a3a052
private theorem box11439_11_gram102_checked : box11439_11_gram102.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram100_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram102_run (by decide +kernel)

def box11439_11_gram100 : Tree 12 := .split 5 0xa043403143a5a275a753 0 5 (69560036748830) box11439_11_gram101 box11439_11_gram102
private theorem box11439_11_gram100_checked : box11439_11_gram100.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram99_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram100_run box11439_11_gram100_left_eq box11439_11_gram100_right_eq box11439_11_gram101_checked box11439_11_gram102_checked

private theorem box11439_11_gram103_run : box11439_11_gram99_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram99_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram99_right

private def box11439_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram99_right 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box11439_11_gram103_left : Option (Grid 12) := box11439_11_gram103_leftRows.map Grid.ofRows
private theorem box11439_11_gram103_left_eq : splitChild? row11439Orientation.signs box11439_11_gram99_right 0 0 0 5 (69560036748830) false = box11439_11_gram103_left := by decide +kernel

private def box11439_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram99_right 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box11439_11_gram103_right : Option (Grid 12) := box11439_11_gram103_rightRows.map Grid.ofRows
private theorem box11439_11_gram103_right_eq : splitChild? row11439Orientation.signs box11439_11_gram99_right 0 0 0 5 (69560036748830) true = box11439_11_gram103_right := by decide +kernel

private def box11439_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram103_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_11_gram104_run0 : Option (Grid 12) := box11439_11_gram104_run0Rows.map Grid.ofRows
private theorem box11439_11_gram104_run0_eq : (box11439_11_gram103_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_11_gram104_run0 := by decide +kernel

private theorem box11439_11_gram104_run : box11439_11_gram103_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_11_gram104_run0 :=
  box11439_11_gram104_run0_eq

def box11439_11_gram104 : Tree 12 := .close 3 0x312021505130
private theorem box11439_11_gram104_checked : box11439_11_gram104.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram103_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram104_run (by decide +kernel)

private def box11439_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram103_right.bind (run row11439Orientation.signs 3 0x321021505130))).map Grid.toRows)
private def box11439_11_gram105_run0 : Option (Grid 12) := box11439_11_gram105_run0Rows.map Grid.ofRows
private theorem box11439_11_gram105_run0_eq : (box11439_11_gram103_right.bind (run row11439Orientation.signs 3 0x321021505130)) = box11439_11_gram105_run0 := by decide +kernel

private theorem box11439_11_gram105_run : box11439_11_gram103_right.bind (run row11439Orientation.signs 3 0x321021505130) = box11439_11_gram105_run0 :=
  box11439_11_gram105_run0_eq

private def box11439_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram105_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box11439_11_gram105_left : Option (Grid 12) := box11439_11_gram105_leftRows.map Grid.ofRows
private theorem box11439_11_gram105_left_eq : splitChild? row11439Orientation.signs box11439_11_gram105_run0 0 0 3 10 (-48336613357175) false = box11439_11_gram105_left := by decide +kernel

private def box11439_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram105_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box11439_11_gram105_right : Option (Grid 12) := box11439_11_gram105_rightRows.map Grid.ofRows
private theorem box11439_11_gram105_right_eq : splitChild? row11439Orientation.signs box11439_11_gram105_run0 0 0 3 10 (-48336613357175) true = box11439_11_gram105_right := by decide +kernel

private theorem box11439_11_gram106_run : box11439_11_gram105_left.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram105_left :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram105_left

private def box11439_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram105_left 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram106_left : Option (Grid 12) := box11439_11_gram106_leftRows.map Grid.ofRows
private theorem box11439_11_gram106_left_eq : splitChild? row11439Orientation.signs box11439_11_gram105_left 0 0 3 5 (-48128639320971) false = box11439_11_gram106_left := by decide +kernel

private def box11439_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram105_left 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram106_right : Option (Grid 12) := box11439_11_gram106_rightRows.map Grid.ofRows
private theorem box11439_11_gram106_right_eq : splitChild? row11439Orientation.signs box11439_11_gram105_left 0 0 3 5 (-48128639320971) true = box11439_11_gram106_right := by decide +kernel

private def box11439_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram106_left.bind (run row11439Orientation.signs 7 0x3241213043a532a5a275a7534253))).map Grid.toRows)
private def box11439_11_gram107_run0 : Option (Grid 12) := box11439_11_gram107_run0Rows.map Grid.ofRows
private theorem box11439_11_gram107_run0_eq : (box11439_11_gram106_left.bind (run row11439Orientation.signs 7 0x3241213043a532a5a275a7534253)) = box11439_11_gram107_run0 := by decide +kernel

private theorem box11439_11_gram107_run : box11439_11_gram106_left.bind (run row11439Orientation.signs 7 0x3241213043a532a5a275a7534253) = box11439_11_gram107_run0 :=
  box11439_11_gram107_run0_eq

def box11439_11_gram107 : Tree 12 := .close 7 0x3241213043a532a5a275a7534253
private theorem box11439_11_gram107_checked : box11439_11_gram107.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram106_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram107_run (by decide +kernel)

private def box11439_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram106_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130))).map Grid.toRows)
private def box11439_11_gram108_run0 : Option (Grid 12) := box11439_11_gram108_run0Rows.map Grid.ofRows
private theorem box11439_11_gram108_run0_eq : (box11439_11_gram106_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130)) = box11439_11_gram108_run0 := by decide +kernel

private theorem box11439_11_gram108_run : box11439_11_gram106_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130) = box11439_11_gram108_run0 :=
  box11439_11_gram108_run0_eq

def box11439_11_gram108 : Tree 12 := .close 6 0xa273a2533210a75321505130
private theorem box11439_11_gram108_checked : box11439_11_gram108.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram106_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram108_run (by decide +kernel)

def box11439_11_gram106 : Tree 12 := .split 0 0x0 3 5 (-48128639320971) box11439_11_gram107 box11439_11_gram108
private theorem box11439_11_gram106_checked : box11439_11_gram106.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram105_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram106_run box11439_11_gram106_left_eq box11439_11_gram106_right_eq box11439_11_gram107_checked box11439_11_gram108_checked

private def box11439_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram105_right.bind (run row11439Orientation.signs 1 0x43a5))).map Grid.toRows)
private def box11439_11_gram109_run0 : Option (Grid 12) := box11439_11_gram109_run0Rows.map Grid.ofRows
private theorem box11439_11_gram109_run0_eq : (box11439_11_gram105_right.bind (run row11439Orientation.signs 1 0x43a5)) = box11439_11_gram109_run0 := by decide +kernel

private theorem box11439_11_gram109_run : box11439_11_gram105_right.bind (run row11439Orientation.signs 1 0x43a5) = box11439_11_gram109_run0 :=
  box11439_11_gram109_run0_eq

private def box11439_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram109_run0 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram109_left : Option (Grid 12) := box11439_11_gram109_leftRows.map Grid.ofRows
private theorem box11439_11_gram109_left_eq : splitChild? row11439Orientation.signs box11439_11_gram109_run0 0 0 3 5 (-48128639320971) false = box11439_11_gram109_left := by decide +kernel

private def box11439_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram109_run0 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram109_right : Option (Grid 12) := box11439_11_gram109_rightRows.map Grid.ofRows
private theorem box11439_11_gram109_right_eq : splitChild? row11439Orientation.signs box11439_11_gram109_run0 0 0 3 5 (-48128639320971) true = box11439_11_gram109_right := by decide +kernel

private def box11439_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram109_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753))).map Grid.toRows)
private def box11439_11_gram110_run0 : Option (Grid 12) := box11439_11_gram110_run0Rows.map Grid.ofRows
private theorem box11439_11_gram110_run0_eq : (box11439_11_gram109_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753)) = box11439_11_gram110_run0 := by decide +kernel

private theorem box11439_11_gram110_run : box11439_11_gram109_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753) = box11439_11_gram110_run0 :=
  box11439_11_gram110_run0_eq

def box11439_11_gram110 : Tree 12 := .close 5 0x3241213032a5a275a753
private theorem box11439_11_gram110_checked : box11439_11_gram110.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram110_run (by decide +kernel)

private def box11439_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram109_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130))).map Grid.toRows)
private def box11439_11_gram111_run0 : Option (Grid 12) := box11439_11_gram111_run0Rows.map Grid.ofRows
private theorem box11439_11_gram111_run0_eq : (box11439_11_gram109_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130)) = box11439_11_gram111_run0 := by decide +kernel

private theorem box11439_11_gram111_run : box11439_11_gram109_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130) = box11439_11_gram111_run0 :=
  box11439_11_gram111_run0_eq

def box11439_11_gram111 : Tree 12 := .close 5 0xa253a243321021505130
private theorem box11439_11_gram111_checked : box11439_11_gram111.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram109_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram111_run (by decide +kernel)

def box11439_11_gram109 : Tree 12 := .split 1 0x43a5 3 5 (-48128639320971) box11439_11_gram110 box11439_11_gram111
private theorem box11439_11_gram109_checked : box11439_11_gram109.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram105_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram109_run box11439_11_gram109_left_eq box11439_11_gram109_right_eq box11439_11_gram110_checked box11439_11_gram111_checked

def box11439_11_gram105 : Tree 12 := .split 3 0x321021505130 3 10 (-48336613357175) box11439_11_gram106 box11439_11_gram109
private theorem box11439_11_gram105_checked : box11439_11_gram105.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram103_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram105_run box11439_11_gram105_left_eq box11439_11_gram105_right_eq box11439_11_gram106_checked box11439_11_gram109_checked

def box11439_11_gram103 : Tree 12 := .split 0 0x0 0 5 (69560036748830) box11439_11_gram104 box11439_11_gram105
private theorem box11439_11_gram103_checked : box11439_11_gram103.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram99_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram103_run box11439_11_gram103_left_eq box11439_11_gram103_right_eq box11439_11_gram104_checked box11439_11_gram105_checked

def box11439_11_gram99 : Tree 12 := .split 1 0xa083 3 5 (-70761308236843) box11439_11_gram100 box11439_11_gram103
private theorem box11439_11_gram99_checked : box11439_11_gram99.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram77_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram99_run box11439_11_gram99_left_eq box11439_11_gram99_right_eq box11439_11_gram100_checked box11439_11_gram103_checked

def box11439_11_gram77 : Tree 12 := .split 0 0x0 3 10 (-71177256309251) box11439_11_gram78 box11439_11_gram99
private theorem box11439_11_gram77_checked : box11439_11_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram77_run box11439_11_gram77_left_eq box11439_11_gram77_right_eq box11439_11_gram78_checked box11439_11_gram99_checked

private def box11439_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram76_right.bind (run row11439Orientation.signs 1 0x4053))).map Grid.toRows)
private def box11439_11_gram112_run0 : Option (Grid 12) := box11439_11_gram112_run0Rows.map Grid.ofRows
private theorem box11439_11_gram112_run0_eq : (box11439_11_gram76_right.bind (run row11439Orientation.signs 1 0x4053)) = box11439_11_gram112_run0 := by decide +kernel

private theorem box11439_11_gram112_run : box11439_11_gram76_right.bind (run row11439Orientation.signs 1 0x4053) = box11439_11_gram112_run0 :=
  box11439_11_gram112_run0_eq

private def box11439_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram112_run0 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box11439_11_gram112_left : Option (Grid 12) := box11439_11_gram112_leftRows.map Grid.ofRows
private theorem box11439_11_gram112_left_eq : splitChild? row11439Orientation.signs box11439_11_gram112_run0 0 0 3 10 (-71177256309251) false = box11439_11_gram112_left := by decide +kernel

private def box11439_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram112_run0 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box11439_11_gram112_right : Option (Grid 12) := box11439_11_gram112_rightRows.map Grid.ofRows
private theorem box11439_11_gram112_right_eq : splitChild? row11439Orientation.signs box11439_11_gram112_run0 0 0 3 10 (-71177256309251) true = box11439_11_gram112_right := by decide +kernel

private def box11439_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram112_left.bind (run row11439Orientation.signs 4 0x4031431040314310))).map Grid.toRows)
private def box11439_11_gram113_run0 : Option (Grid 12) := box11439_11_gram113_run0Rows.map Grid.ofRows
private theorem box11439_11_gram113_run0_eq : (box11439_11_gram112_left.bind (run row11439Orientation.signs 4 0x4031431040314310)) = box11439_11_gram113_run0 := by decide +kernel

private theorem box11439_11_gram113_run : box11439_11_gram112_left.bind (run row11439Orientation.signs 4 0x4031431040314310) = box11439_11_gram113_run0 :=
  box11439_11_gram113_run0_eq

private def box11439_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram113_run0 0 0 3 5 (-70761308236843) false).map Grid.toRows)
private def box11439_11_gram113_left : Option (Grid 12) := box11439_11_gram113_leftRows.map Grid.ofRows
private theorem box11439_11_gram113_left_eq : splitChild? row11439Orientation.signs box11439_11_gram113_run0 0 0 3 5 (-70761308236843) false = box11439_11_gram113_left := by decide +kernel

private def box11439_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram113_run0 0 0 3 5 (-70761308236843) true).map Grid.toRows)
private def box11439_11_gram113_right : Option (Grid 12) := box11439_11_gram113_rightRows.map Grid.ofRows
private theorem box11439_11_gram113_right_eq : splitChild? row11439Orientation.signs box11439_11_gram113_run0 0 0 3 5 (-70761308236843) true = box11439_11_gram113_right := by decide +kernel

private def box11439_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram113_left.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_11_gram114_run0 : Option (Grid 12) := box11439_11_gram114_run0Rows.map Grid.ofRows
private theorem box11439_11_gram114_run0_eq : (box11439_11_gram113_left.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_11_gram114_run0 := by decide +kernel

private theorem box11439_11_gram114_run : box11439_11_gram113_left.bind (run row11439Orientation.signs 2 0x30414053) = box11439_11_gram114_run0 :=
  box11439_11_gram114_run0_eq

def box11439_11_gram114 : Tree 12 := .close 2 0x30414053
private theorem box11439_11_gram114_checked : box11439_11_gram114.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram113_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram114_run (by decide +kernel)

private theorem box11439_11_gram115_run : box11439_11_gram113_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram113_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram113_right

private def box11439_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram113_right 0 0 0 5 (157688169436294) false).map Grid.toRows)
private def box11439_11_gram115_left : Option (Grid 12) := box11439_11_gram115_leftRows.map Grid.ofRows
private theorem box11439_11_gram115_left_eq : splitChild? row11439Orientation.signs box11439_11_gram113_right 0 0 0 5 (157688169436294) false = box11439_11_gram115_left := by decide +kernel

private def box11439_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram113_right 0 0 0 5 (157688169436294) true).map Grid.toRows)
private def box11439_11_gram115_right : Option (Grid 12) := box11439_11_gram115_rightRows.map Grid.ofRows
private theorem box11439_11_gram115_right_eq : splitChild? row11439Orientation.signs box11439_11_gram113_right 0 0 0 5 (157688169436294) true = box11439_11_gram115_right := by decide +kernel

private def box11439_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram115_left.bind (run row11439Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11439_11_gram116_run0 : Option (Grid 12) := box11439_11_gram116_run0Rows.map Grid.ofRows
private theorem box11439_11_gram116_run0_eq : (box11439_11_gram115_left.bind (run row11439Orientation.signs 1 0x4250)) = box11439_11_gram116_run0 := by decide +kernel

private theorem box11439_11_gram116_run : box11439_11_gram115_left.bind (run row11439Orientation.signs 1 0x4250) = box11439_11_gram116_run0 :=
  box11439_11_gram116_run0_eq

private def box11439_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram116_run0 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box11439_11_gram116_left : Option (Grid 12) := box11439_11_gram116_leftRows.map Grid.ofRows
private theorem box11439_11_gram116_left_eq : splitChild? row11439Orientation.signs box11439_11_gram116_run0 0 0 3 10 (-94017899261327) false = box11439_11_gram116_left := by decide +kernel

private def box11439_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram116_run0 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box11439_11_gram116_right : Option (Grid 12) := box11439_11_gram116_rightRows.map Grid.ofRows
private theorem box11439_11_gram116_right_eq : splitChild? row11439Orientation.signs box11439_11_gram116_run0 0 0 3 10 (-94017899261327) true = box11439_11_gram116_right := by decide +kernel

private def box11439_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram116_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_11_gram117_run0 : Option (Grid 12) := box11439_11_gram117_run0Rows.map Grid.ofRows
private theorem box11439_11_gram117_run0_eq : (box11439_11_gram116_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_11_gram117_run0 := by decide +kernel

private theorem box11439_11_gram117_run : box11439_11_gram116_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_11_gram117_run0 :=
  box11439_11_gram117_run0_eq

private def box11439_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram117_run0 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram117_left : Option (Grid 12) := box11439_11_gram117_leftRows.map Grid.ofRows
private theorem box11439_11_gram117_left_eq : splitChild? row11439Orientation.signs box11439_11_gram117_run0 0 0 3 5 (-48128639320971) false = box11439_11_gram117_left := by decide +kernel

private def box11439_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram117_run0 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram117_right : Option (Grid 12) := box11439_11_gram117_rightRows.map Grid.ofRows
private theorem box11439_11_gram117_right_eq : splitChild? row11439Orientation.signs box11439_11_gram117_run0 0 0 3 5 (-48128639320971) true = box11439_11_gram117_right := by decide +kernel

private def box11439_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram117_left.bind (run row11439Orientation.signs 16 0x42504230432032a5a24340313270425043107083875342537053405340314350))).map Grid.toRows)
private def box11439_11_gram118_run0 : Option (Grid 12) := box11439_11_gram118_run0Rows.map Grid.ofRows
private theorem box11439_11_gram118_run0_eq : (box11439_11_gram117_left.bind (run row11439Orientation.signs 16 0x42504230432032a5a24340313270425043107083875342537053405340314350)) = box11439_11_gram118_run0 := by decide +kernel

private theorem box11439_11_gram118_run : box11439_11_gram117_left.bind (run row11439Orientation.signs 16 0x42504230432032a5a24340313270425043107083875342537053405340314350) = box11439_11_gram118_run0 :=
  box11439_11_gram118_run0_eq

def box11439_11_gram118 : Tree 12 := .close 16 0x42504230432032a5a24340313270425043107083875342537053405340314350
private theorem box11439_11_gram118_checked : box11439_11_gram118.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram118_run (by decide +kernel)

private def box11439_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram117_right.bind (run row11439Orientation.signs 9 0x32412130432032a53270a27676a5a7537053))).map Grid.toRows)
private def box11439_11_gram119_run0 : Option (Grid 12) := box11439_11_gram119_run0Rows.map Grid.ofRows
private theorem box11439_11_gram119_run0_eq : (box11439_11_gram117_right.bind (run row11439Orientation.signs 9 0x32412130432032a53270a27676a5a7537053)) = box11439_11_gram119_run0 := by decide +kernel

private theorem box11439_11_gram119_run : box11439_11_gram117_right.bind (run row11439Orientation.signs 9 0x32412130432032a53270a27676a5a7537053) = box11439_11_gram119_run0 :=
  box11439_11_gram119_run0_eq

def box11439_11_gram119 : Tree 12 := .close 9 0x32412130432032a53270a27676a5a7537053
private theorem box11439_11_gram119_checked : box11439_11_gram119.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram117_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram119_run (by decide +kernel)

def box11439_11_gram117 : Tree 12 := .split 1 0x85a3 3 5 (-48128639320971) box11439_11_gram118 box11439_11_gram119
private theorem box11439_11_gram117_checked : box11439_11_gram117.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram116_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram117_run box11439_11_gram117_left_eq box11439_11_gram117_right_eq box11439_11_gram118_checked box11439_11_gram119_checked

private theorem box11439_11_gram120_run : box11439_11_gram116_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram116_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram116_right

private def box11439_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram116_right 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram120_left : Option (Grid 12) := box11439_11_gram120_leftRows.map Grid.ofRows
private theorem box11439_11_gram120_left_eq : splitChild? row11439Orientation.signs box11439_11_gram116_right 0 0 3 5 (-48128639320971) false = box11439_11_gram120_left := by decide +kernel

private def box11439_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram116_right 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram120_right : Option (Grid 12) := box11439_11_gram120_rightRows.map Grid.ofRows
private theorem box11439_11_gram120_right_eq : splitChild? row11439Orientation.signs box11439_11_gram116_right 0 0 3 5 (-48128639320971) true = box11439_11_gram120_right := by decide +kernel

private def box11439_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram120_left.bind (run row11439Orientation.signs 12 0x432032a5a243403132704250431042537053405340314350))).map Grid.toRows)
private def box11439_11_gram121_run0 : Option (Grid 12) := box11439_11_gram121_run0Rows.map Grid.ofRows
private theorem box11439_11_gram121_run0_eq : (box11439_11_gram120_left.bind (run row11439Orientation.signs 12 0x432032a5a243403132704250431042537053405340314350)) = box11439_11_gram121_run0 := by decide +kernel

private theorem box11439_11_gram121_run : box11439_11_gram120_left.bind (run row11439Orientation.signs 12 0x432032a5a243403132704250431042537053405340314350) = box11439_11_gram121_run0 :=
  box11439_11_gram121_run0_eq

def box11439_11_gram121 : Tree 12 := .close 12 0x432032a5a243403132704250431042537053405340314350
private theorem box11439_11_gram121_checked : box11439_11_gram121.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram120_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram121_run (by decide +kernel)

private def box11439_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram120_right.bind (run row11439Orientation.signs 11 0xa253a24332412130432032a53270a27676a5a7537053))).map Grid.toRows)
private def box11439_11_gram122_run0 : Option (Grid 12) := box11439_11_gram122_run0Rows.map Grid.ofRows
private theorem box11439_11_gram122_run0_eq : (box11439_11_gram120_right.bind (run row11439Orientation.signs 11 0xa253a24332412130432032a53270a27676a5a7537053)) = box11439_11_gram122_run0 := by decide +kernel

private theorem box11439_11_gram122_run : box11439_11_gram120_right.bind (run row11439Orientation.signs 11 0xa253a24332412130432032a53270a27676a5a7537053) = box11439_11_gram122_run0 :=
  box11439_11_gram122_run0_eq

def box11439_11_gram122 : Tree 12 := .close 11 0xa253a24332412130432032a53270a27676a5a7537053
private theorem box11439_11_gram122_checked : box11439_11_gram122.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram120_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram122_run (by decide +kernel)

def box11439_11_gram120 : Tree 12 := .split 0 0x0 3 5 (-48128639320971) box11439_11_gram121 box11439_11_gram122
private theorem box11439_11_gram120_checked : box11439_11_gram120.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram116_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram120_run box11439_11_gram120_left_eq box11439_11_gram120_right_eq box11439_11_gram121_checked box11439_11_gram122_checked

def box11439_11_gram116 : Tree 12 := .split 1 0x4250 3 10 (-94017899261327) box11439_11_gram117 box11439_11_gram120
private theorem box11439_11_gram116_checked : box11439_11_gram116.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram115_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram116_run box11439_11_gram116_left_eq box11439_11_gram116_right_eq box11439_11_gram117_checked box11439_11_gram120_checked

private def box11439_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram115_right.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_11_gram123_run0 : Option (Grid 12) := box11439_11_gram123_run0Rows.map Grid.ofRows
private theorem box11439_11_gram123_run0_eq : (box11439_11_gram115_right.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_11_gram123_run0 := by decide +kernel

private theorem box11439_11_gram123_run : box11439_11_gram115_right.bind (run row11439Orientation.signs 2 0x30414053) = box11439_11_gram123_run0 :=
  box11439_11_gram123_run0_eq

def box11439_11_gram123 : Tree 12 := .close 2 0x30414053
private theorem box11439_11_gram123_checked : box11439_11_gram123.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram115_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram123_run (by decide +kernel)

def box11439_11_gram115 : Tree 12 := .split 0 0x0 0 5 (157688169436294) box11439_11_gram116 box11439_11_gram123
private theorem box11439_11_gram115_checked : box11439_11_gram115.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram115_run box11439_11_gram115_left_eq box11439_11_gram115_right_eq box11439_11_gram116_checked box11439_11_gram123_checked

def box11439_11_gram113 : Tree 12 := .split 4 0x4031431040314310 3 5 (-70761308236843) box11439_11_gram114 box11439_11_gram115
private theorem box11439_11_gram113_checked : box11439_11_gram113.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram112_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram113_run box11439_11_gram113_left_eq box11439_11_gram113_right_eq box11439_11_gram114_checked box11439_11_gram115_checked

private def box11439_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram112_right.bind (run row11439Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box11439_11_gram124_run0 : Option (Grid 12) := box11439_11_gram124_run0Rows.map Grid.ofRows
private theorem box11439_11_gram124_run0_eq : (box11439_11_gram112_right.bind (run row11439Orientation.signs 6 0x403143104031431040314310)) = box11439_11_gram124_run0 := by decide +kernel

private theorem box11439_11_gram124_run : box11439_11_gram112_right.bind (run row11439Orientation.signs 6 0x403143104031431040314310) = box11439_11_gram124_run0 :=
  box11439_11_gram124_run0_eq

private def box11439_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram124_run0 0 0 3 5 (-70761308236843) false).map Grid.toRows)
private def box11439_11_gram124_left : Option (Grid 12) := box11439_11_gram124_leftRows.map Grid.ofRows
private theorem box11439_11_gram124_left_eq : splitChild? row11439Orientation.signs box11439_11_gram124_run0 0 0 3 5 (-70761308236843) false = box11439_11_gram124_left := by decide +kernel

private def box11439_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram124_run0 0 0 3 5 (-70761308236843) true).map Grid.toRows)
private def box11439_11_gram124_right : Option (Grid 12) := box11439_11_gram124_rightRows.map Grid.ofRows
private theorem box11439_11_gram124_right_eq : splitChild? row11439Orientation.signs box11439_11_gram124_run0 0 0 3 5 (-70761308236843) true = box11439_11_gram124_right := by decide +kernel

private def box11439_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram124_left.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_11_gram125_run0 : Option (Grid 12) := box11439_11_gram125_run0Rows.map Grid.ofRows
private theorem box11439_11_gram125_run0_eq : (box11439_11_gram124_left.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_11_gram125_run0 := by decide +kernel

private theorem box11439_11_gram125_run : box11439_11_gram124_left.bind (run row11439Orientation.signs 2 0x30414053) = box11439_11_gram125_run0 :=
  box11439_11_gram125_run0_eq

def box11439_11_gram125 : Tree 12 := .close 2 0x30414053
private theorem box11439_11_gram125_checked : box11439_11_gram125.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram125_run (by decide +kernel)

private def box11439_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram124_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_11_gram126_run0 : Option (Grid 12) := box11439_11_gram126_run0Rows.map Grid.ofRows
private theorem box11439_11_gram126_run0_eq : (box11439_11_gram124_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_11_gram126_run0 := by decide +kernel

private theorem box11439_11_gram126_run : box11439_11_gram124_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_11_gram126_run0 :=
  box11439_11_gram126_run0_eq

private def box11439_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram126_run0 0 0 0 5 (157688169436294) false).map Grid.toRows)
private def box11439_11_gram126_left : Option (Grid 12) := box11439_11_gram126_leftRows.map Grid.ofRows
private theorem box11439_11_gram126_left_eq : splitChild? row11439Orientation.signs box11439_11_gram126_run0 0 0 0 5 (157688169436294) false = box11439_11_gram126_left := by decide +kernel

private def box11439_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram126_run0 0 0 0 5 (157688169436294) true).map Grid.toRows)
private def box11439_11_gram126_right : Option (Grid 12) := box11439_11_gram126_rightRows.map Grid.ofRows
private theorem box11439_11_gram126_right_eq : splitChild? row11439Orientation.signs box11439_11_gram126_run0 0 0 0 5 (157688169436294) true = box11439_11_gram126_right := by decide +kernel

private def box11439_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram126_left.bind (run row11439Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11439_11_gram127_run0 : Option (Grid 12) := box11439_11_gram127_run0Rows.map Grid.ofRows
private theorem box11439_11_gram127_run0_eq : (box11439_11_gram126_left.bind (run row11439Orientation.signs 1 0x4250)) = box11439_11_gram127_run0 := by decide +kernel

private theorem box11439_11_gram127_run : box11439_11_gram126_left.bind (run row11439Orientation.signs 1 0x4250) = box11439_11_gram127_run0 :=
  box11439_11_gram127_run0_eq

private def box11439_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram127_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box11439_11_gram127_left : Option (Grid 12) := box11439_11_gram127_leftRows.map Grid.ofRows
private theorem box11439_11_gram127_left_eq : splitChild? row11439Orientation.signs box11439_11_gram127_run0 0 0 3 10 (-48336613357175) false = box11439_11_gram127_left := by decide +kernel

private def box11439_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram127_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box11439_11_gram127_right : Option (Grid 12) := box11439_11_gram127_rightRows.map Grid.ofRows
private theorem box11439_11_gram127_right_eq : splitChild? row11439Orientation.signs box11439_11_gram127_run0 0 0 3 10 (-48336613357175) true = box11439_11_gram127_right := by decide +kernel

private theorem box11439_11_gram128_run : box11439_11_gram127_left.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram127_left :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram127_left

private def box11439_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram127_left 0 0 3 5 (-48128639320971) false).map Grid.toRows)
private def box11439_11_gram128_left : Option (Grid 12) := box11439_11_gram128_leftRows.map Grid.ofRows
private theorem box11439_11_gram128_left_eq : splitChild? row11439Orientation.signs box11439_11_gram127_left 0 0 3 5 (-48128639320971) false = box11439_11_gram128_left := by decide +kernel

private def box11439_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram127_left 0 0 3 5 (-48128639320971) true).map Grid.toRows)
private def box11439_11_gram128_right : Option (Grid 12) := box11439_11_gram128_rightRows.map Grid.ofRows
private theorem box11439_11_gram128_right_eq : splitChild? row11439Orientation.signs box11439_11_gram127_left 0 0 3 5 (-48128639320971) true = box11439_11_gram128_right := by decide +kernel

private def box11439_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram128_left.bind (run row11439Orientation.signs 7 0x32412130432032a5a275a7534253))).map Grid.toRows)
private def box11439_11_gram129_run0 : Option (Grid 12) := box11439_11_gram129_run0Rows.map Grid.ofRows
private theorem box11439_11_gram129_run0_eq : (box11439_11_gram128_left.bind (run row11439Orientation.signs 7 0x32412130432032a5a275a7534253)) = box11439_11_gram129_run0 := by decide +kernel

private theorem box11439_11_gram129_run : box11439_11_gram128_left.bind (run row11439Orientation.signs 7 0x32412130432032a5a275a7534253) = box11439_11_gram129_run0 :=
  box11439_11_gram129_run0_eq

def box11439_11_gram129 : Tree 12 := .close 7 0x32412130432032a5a275a7534253
private theorem box11439_11_gram129_checked : box11439_11_gram129.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram128_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram129_run (by decide +kernel)

private def box11439_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram128_right.bind (run row11439Orientation.signs 3 0x3270a0737053))).map Grid.toRows)
private def box11439_11_gram130_run0 : Option (Grid 12) := box11439_11_gram130_run0Rows.map Grid.ofRows
private theorem box11439_11_gram130_run0_eq : (box11439_11_gram128_right.bind (run row11439Orientation.signs 3 0x3270a0737053)) = box11439_11_gram130_run0 := by decide +kernel

private theorem box11439_11_gram130_run : box11439_11_gram128_right.bind (run row11439Orientation.signs 3 0x3270a0737053) = box11439_11_gram130_run0 :=
  box11439_11_gram130_run0_eq

private def box11439_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram130_run0 0 0 0 5 (135656136264428) false).map Grid.toRows)
private def box11439_11_gram130_left : Option (Grid 12) := box11439_11_gram130_leftRows.map Grid.ofRows
private theorem box11439_11_gram130_left_eq : splitChild? row11439Orientation.signs box11439_11_gram130_run0 0 0 0 5 (135656136264428) false = box11439_11_gram130_left := by decide +kernel

private def box11439_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram130_run0 0 0 0 5 (135656136264428) true).map Grid.toRows)
private def box11439_11_gram130_right : Option (Grid 12) := box11439_11_gram130_rightRows.map Grid.ofRows
private theorem box11439_11_gram130_right_eq : splitChild? row11439Orientation.signs box11439_11_gram130_run0 0 0 0 5 (135656136264428) true = box11439_11_gram130_right := by decide +kernel

private def box11439_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram130_left.bind (run row11439Orientation.signs 14 0xa053a043a0524031432132502130321032a5a2434350425021505130))).map Grid.toRows)
private def box11439_11_gram131_run0 : Option (Grid 12) := box11439_11_gram131_run0Rows.map Grid.ofRows
private theorem box11439_11_gram131_run0_eq : (box11439_11_gram130_left.bind (run row11439Orientation.signs 14 0xa053a043a0524031432132502130321032a5a2434350425021505130)) = box11439_11_gram131_run0 := by decide +kernel

private theorem box11439_11_gram131_run : box11439_11_gram130_left.bind (run row11439Orientation.signs 14 0xa053a043a0524031432132502130321032a5a2434350425021505130) = box11439_11_gram131_run0 :=
  box11439_11_gram131_run0_eq

def box11439_11_gram131 : Tree 12 := .close 14 0xa053a043a0524031432132502130321032a5a2434350425021505130
private theorem box11439_11_gram131_checked : box11439_11_gram131.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram130_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram131_run (by decide +kernel)

private def box11439_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram130_right.bind (run row11439Orientation.signs 8 0x4230432032a54053a243403143504250))).map Grid.toRows)
private def box11439_11_gram132_run0 : Option (Grid 12) := box11439_11_gram132_run0Rows.map Grid.ofRows
private theorem box11439_11_gram132_run0_eq : (box11439_11_gram130_right.bind (run row11439Orientation.signs 8 0x4230432032a54053a243403143504250)) = box11439_11_gram132_run0 := by decide +kernel

private theorem box11439_11_gram132_run : box11439_11_gram130_right.bind (run row11439Orientation.signs 8 0x4230432032a54053a243403143504250) = box11439_11_gram132_run0 :=
  box11439_11_gram132_run0_eq

def box11439_11_gram132 : Tree 12 := .close 8 0x4230432032a54053a243403143504250
private theorem box11439_11_gram132_checked : box11439_11_gram132.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram130_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram132_run (by decide +kernel)

def box11439_11_gram130 : Tree 12 := .split 3 0x3270a0737053 0 5 (135656136264428) box11439_11_gram131 box11439_11_gram132
private theorem box11439_11_gram130_checked : box11439_11_gram130.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram128_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram130_run box11439_11_gram130_left_eq box11439_11_gram130_right_eq box11439_11_gram131_checked box11439_11_gram132_checked

def box11439_11_gram128 : Tree 12 := .split 0 0x0 3 5 (-48128639320971) box11439_11_gram129 box11439_11_gram130
private theorem box11439_11_gram128_checked : box11439_11_gram128.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram127_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram128_run box11439_11_gram128_left_eq box11439_11_gram128_right_eq box11439_11_gram129_checked box11439_11_gram130_checked

private def box11439_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram127_right.bind (run row11439Orientation.signs 14 0x4031402143a0213032a5a243a0523241213032a5a243403143a5a083))).map Grid.toRows)
private def box11439_11_gram133_run0 : Option (Grid 12) := box11439_11_gram133_run0Rows.map Grid.ofRows
private theorem box11439_11_gram133_run0_eq : (box11439_11_gram127_right.bind (run row11439Orientation.signs 14 0x4031402143a0213032a5a243a0523241213032a5a243403143a5a083)) = box11439_11_gram133_run0 := by decide +kernel

private theorem box11439_11_gram133_run : box11439_11_gram127_right.bind (run row11439Orientation.signs 14 0x4031402143a0213032a5a243a0523241213032a5a243403143a5a083) = box11439_11_gram133_run0 :=
  box11439_11_gram133_run0_eq

def box11439_11_gram133 : Tree 12 := .close 14 0x4031402143a0213032a5a243a0523241213032a5a243403143a5a083
private theorem box11439_11_gram133_checked : box11439_11_gram133.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram127_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram133_run (by decide +kernel)

def box11439_11_gram127 : Tree 12 := .split 1 0x4250 3 10 (-48336613357175) box11439_11_gram128 box11439_11_gram133
private theorem box11439_11_gram127_checked : box11439_11_gram127.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram126_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram127_run box11439_11_gram127_left_eq box11439_11_gram127_right_eq box11439_11_gram128_checked box11439_11_gram133_checked

private def box11439_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram126_right.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_11_gram134_run0 : Option (Grid 12) := box11439_11_gram134_run0Rows.map Grid.ofRows
private theorem box11439_11_gram134_run0_eq : (box11439_11_gram126_right.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_11_gram134_run0 := by decide +kernel

private theorem box11439_11_gram134_run : box11439_11_gram126_right.bind (run row11439Orientation.signs 2 0x30414053) = box11439_11_gram134_run0 :=
  box11439_11_gram134_run0_eq

def box11439_11_gram134 : Tree 12 := .close 2 0x30414053
private theorem box11439_11_gram134_checked : box11439_11_gram134.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram126_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram134_run (by decide +kernel)

def box11439_11_gram126 : Tree 12 := .split 2 0x32707053 0 5 (157688169436294) box11439_11_gram127 box11439_11_gram134
private theorem box11439_11_gram126_checked : box11439_11_gram126.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram124_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram126_run box11439_11_gram126_left_eq box11439_11_gram126_right_eq box11439_11_gram127_checked box11439_11_gram134_checked

def box11439_11_gram124 : Tree 12 := .split 6 0x403143104031431040314310 3 5 (-70761308236843) box11439_11_gram125 box11439_11_gram126
private theorem box11439_11_gram124_checked : box11439_11_gram124.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram112_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram124_run box11439_11_gram124_left_eq box11439_11_gram124_right_eq box11439_11_gram125_checked box11439_11_gram126_checked

def box11439_11_gram112 : Tree 12 := .split 1 0x4053 3 10 (-71177256309251) box11439_11_gram113 box11439_11_gram124
private theorem box11439_11_gram112_checked : box11439_11_gram112.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram112_run box11439_11_gram112_left_eq box11439_11_gram112_right_eq box11439_11_gram113_checked box11439_11_gram124_checked

def box11439_11_gram76 : Tree 12 := .split 0 0x0 0 5 (113624103092562) box11439_11_gram77 box11439_11_gram112
private theorem box11439_11_gram76_checked : box11439_11_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram74_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram76_run box11439_11_gram76_left_eq box11439_11_gram76_right_eq box11439_11_gram77_checked box11439_11_gram112_checked

def box11439_11_gram74 : Tree 12 := .split 0 0x0 3 5 (-116026646068587) box11439_11_gram75 box11439_11_gram76
theorem box11439_11_gram74_checked : box11439_11_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram74_run box11439_11_gram74_left_eq box11439_11_gram74_right_eq box11439_11_gram75_checked box11439_11_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
