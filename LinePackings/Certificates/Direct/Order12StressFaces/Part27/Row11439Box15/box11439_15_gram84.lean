module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.Bounds

/-! # Gram checks for row 11439 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_15_gram84_run : box11439_15_gram0_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram0_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram0_right

private def box11439_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram0_right 0 0 3 5 (-114391044435157) false).map Grid.toRows)
private def box11439_15_gram84_left : Option (Grid 12) := box11439_15_gram84_leftRows.map Grid.ofRows
private theorem box11439_15_gram84_left_eq : splitChild? row11439Orientation.signs box11439_15_gram0_right 0 0 3 5 (-114391044435157) false = box11439_15_gram84_left := by decide +kernel

private def box11439_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram0_right 0 0 3 5 (-114391044435157) true).map Grid.toRows)
private def box11439_15_gram84_right : Option (Grid 12) := box11439_15_gram84_rightRows.map Grid.ofRows
private theorem box11439_15_gram84_right_eq : splitChild? row11439Orientation.signs box11439_15_gram0_right 0 0 3 5 (-114391044435157) true = box11439_15_gram84_right := by decide +kernel

private def box11439_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram84_left.bind (run row11439Orientation.signs 15 0x20414031213043203241403121304320324140312130321043a542532153))).map Grid.toRows)
private def box11439_15_gram85_run0 : Option (Grid 12) := box11439_15_gram85_run0Rows.map Grid.ofRows
private theorem box11439_15_gram85_run0_eq : (box11439_15_gram84_left.bind (run row11439Orientation.signs 15 0x20414031213043203241403121304320324140312130321043a542532153)) = box11439_15_gram85_run0 := by decide +kernel

private theorem box11439_15_gram85_run : box11439_15_gram84_left.bind (run row11439Orientation.signs 15 0x20414031213043203241403121304320324140312130321043a542532153) = box11439_15_gram85_run0 :=
  box11439_15_gram85_run0_eq

def box11439_15_gram85 : Tree 12 := .close 15 0x20414031213043203241403121304320324140312130321043a542532153
private theorem box11439_15_gram85_checked : box11439_15_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram85_run (by decide +kernel)

private theorem box11439_15_gram86_run : box11439_15_gram84_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram84_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram84_right

private def box11439_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram84_right 0 0 0 5 (113967486704656) false).map Grid.toRows)
private def box11439_15_gram86_left : Option (Grid 12) := box11439_15_gram86_leftRows.map Grid.ofRows
private theorem box11439_15_gram86_left_eq : splitChild? row11439Orientation.signs box11439_15_gram84_right 0 0 0 5 (113967486704656) false = box11439_15_gram86_left := by decide +kernel

private def box11439_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram84_right 0 0 0 5 (113967486704656) true).map Grid.toRows)
private def box11439_15_gram86_right : Option (Grid 12) := box11439_15_gram86_rightRows.map Grid.ofRows
private theorem box11439_15_gram86_right_eq : splitChild? row11439Orientation.signs box11439_15_gram84_right 0 0 0 5 (113967486704656) true = box11439_15_gram86_right := by decide +kernel

private theorem box11439_15_gram87_run : box11439_15_gram86_left.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram86_left :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram86_left

private def box11439_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram86_left 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box11439_15_gram87_left : Option (Grid 12) := box11439_15_gram87_leftRows.map Grid.ofRows
private theorem box11439_15_gram87_left_eq : splitChild? row11439Orientation.signs box11439_15_gram86_left 0 0 3 10 (-74831993377562) false = box11439_15_gram87_left := by decide +kernel

private def box11439_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram86_left 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box11439_15_gram87_right : Option (Grid 12) := box11439_15_gram87_rightRows.map Grid.ofRows
private theorem box11439_15_gram87_right_eq : splitChild? row11439Orientation.signs box11439_15_gram86_left 0 0 3 10 (-74831993377562) true = box11439_15_gram87_right := by decide +kernel

private theorem box11439_15_gram88_run : box11439_15_gram87_left.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram87_left :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram87_left

private def box11439_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram87_left 0 0 3 5 (-72133708194380) false).map Grid.toRows)
private def box11439_15_gram88_left : Option (Grid 12) := box11439_15_gram88_leftRows.map Grid.ofRows
private theorem box11439_15_gram88_left_eq : splitChild? row11439Orientation.signs box11439_15_gram87_left 0 0 3 5 (-72133708194380) false = box11439_15_gram88_left := by decide +kernel

private def box11439_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram87_left 0 0 3 5 (-72133708194380) true).map Grid.toRows)
private def box11439_15_gram88_right : Option (Grid 12) := box11439_15_gram88_rightRows.map Grid.ofRows
private theorem box11439_15_gram88_right_eq : splitChild? row11439Orientation.signs box11439_15_gram87_left 0 0 3 5 (-72133708194380) true = box11439_15_gram88_right := by decide +kernel

private def box11439_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram88_left.bind (run row11439Orientation.signs 3 0xa27585a3a753))).map Grid.toRows)
private def box11439_15_gram89_run0 : Option (Grid 12) := box11439_15_gram89_run0Rows.map Grid.ofRows
private theorem box11439_15_gram89_run0_eq : (box11439_15_gram88_left.bind (run row11439Orientation.signs 3 0xa27585a3a753)) = box11439_15_gram89_run0 := by decide +kernel

private theorem box11439_15_gram89_run : box11439_15_gram88_left.bind (run row11439Orientation.signs 3 0xa27585a3a753) = box11439_15_gram89_run0 :=
  box11439_15_gram89_run0_eq

private def box11439_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram89_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box11439_15_gram89_left : Option (Grid 12) := box11439_15_gram89_leftRows.map Grid.ofRows
private theorem box11439_15_gram89_left_eq : splitChild? row11439Orientation.signs box11439_15_gram89_run0 0 0 0 5 (71921929329129) false = box11439_15_gram89_left := by decide +kernel

private def box11439_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram89_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box11439_15_gram89_right : Option (Grid 12) := box11439_15_gram89_rightRows.map Grid.ofRows
private theorem box11439_15_gram89_right_eq : splitChild? row11439Orientation.signs box11439_15_gram89_run0 0 0 0 5 (71921929329129) true = box11439_15_gram89_right := by decide +kernel

private def box11439_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram89_left.bind (run row11439Orientation.signs 18 0xa1528150a253a2315120a152a27121303210a183a1528150213051203210213032102150))).map Grid.toRows)
private def box11439_15_gram90_run0 : Option (Grid 12) := box11439_15_gram90_run0Rows.map Grid.ofRows
private theorem box11439_15_gram90_run0_eq : (box11439_15_gram89_left.bind (run row11439Orientation.signs 18 0xa1528150a253a2315120a152a27121303210a183a1528150213051203210213032102150)) = box11439_15_gram90_run0 := by decide +kernel

private theorem box11439_15_gram90_run : box11439_15_gram89_left.bind (run row11439Orientation.signs 18 0xa1528150a253a2315120a152a27121303210a183a1528150213051203210213032102150) = box11439_15_gram90_run0 :=
  box11439_15_gram90_run0_eq

private def box11439_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram90_run0 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box11439_15_gram90_left : Option (Grid 12) := box11439_15_gram90_leftRows.map Grid.ofRows
private theorem box11439_15_gram90_left_eq : splitChild? row11439Orientation.signs box11439_15_gram90_run0 0 0 3 10 (-97309804089542) false = box11439_15_gram90_left := by decide +kernel

private def box11439_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram90_run0 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box11439_15_gram90_right : Option (Grid 12) := box11439_15_gram90_rightRows.map Grid.ofRows
private theorem box11439_15_gram90_right_eq : splitChild? row11439Orientation.signs box11439_15_gram90_run0 0 0 3 10 (-97309804089542) true = box11439_15_gram90_right := by decide +kernel

private def box11439_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram90_left.bind (run row11439Orientation.signs 4 0x312032a521a3a183))).map Grid.toRows)
private def box11439_15_gram91_run0 : Option (Grid 12) := box11439_15_gram91_run0Rows.map Grid.ofRows
private theorem box11439_15_gram91_run0_eq : (box11439_15_gram90_left.bind (run row11439Orientation.signs 4 0x312032a521a3a183)) = box11439_15_gram91_run0 := by decide +kernel

private theorem box11439_15_gram91_run : box11439_15_gram90_left.bind (run row11439Orientation.signs 4 0x312032a521a3a183) = box11439_15_gram91_run0 :=
  box11439_15_gram91_run0_eq

def box11439_15_gram91 : Tree 12 := .close 4 0x312032a521a3a183
private theorem box11439_15_gram91_checked : box11439_15_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram91_run (by decide +kernel)

private def box11439_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram90_right.bind (run row11439Orientation.signs 4 0x321032a521a3a183))).map Grid.toRows)
private def box11439_15_gram92_run0 : Option (Grid 12) := box11439_15_gram92_run0Rows.map Grid.ofRows
private theorem box11439_15_gram92_run0_eq : (box11439_15_gram90_right.bind (run row11439Orientation.signs 4 0x321032a521a3a183)) = box11439_15_gram92_run0 := by decide +kernel

private theorem box11439_15_gram92_run : box11439_15_gram90_right.bind (run row11439Orientation.signs 4 0x321032a521a3a183) = box11439_15_gram92_run0 :=
  box11439_15_gram92_run0_eq

def box11439_15_gram92 : Tree 12 := .close 4 0x321032a521a3a183
private theorem box11439_15_gram92_checked : box11439_15_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram92_run (by decide +kernel)

def box11439_15_gram90 : Tree 12 := .split 18 0xa1528150a253a2315120a152a27121303210a183a1528150213051203210213032102150 3 10 (-97309804089542) box11439_15_gram91 box11439_15_gram92
private theorem box11439_15_gram90_checked : box11439_15_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram90_run box11439_15_gram90_left_eq box11439_15_gram90_right_eq box11439_15_gram91_checked box11439_15_gram92_checked

private def box11439_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram89_right.bind (run row11439Orientation.signs 7 0x4031435040537032403143505130))).map Grid.toRows)
private def box11439_15_gram93_run0 : Option (Grid 12) := box11439_15_gram93_run0Rows.map Grid.ofRows
private theorem box11439_15_gram93_run0_eq : (box11439_15_gram89_right.bind (run row11439Orientation.signs 7 0x4031435040537032403143505130)) = box11439_15_gram93_run0 := by decide +kernel

private theorem box11439_15_gram93_run : box11439_15_gram89_right.bind (run row11439Orientation.signs 7 0x4031435040537032403143505130) = box11439_15_gram93_run0 :=
  box11439_15_gram93_run0_eq

private def box11439_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram93_run0 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box11439_15_gram93_left : Option (Grid 12) := box11439_15_gram93_leftRows.map Grid.ofRows
private theorem box11439_15_gram93_left_eq : splitChild? row11439Orientation.signs box11439_15_gram93_run0 0 0 3 10 (-97309804089542) false = box11439_15_gram93_left := by decide +kernel

private def box11439_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram93_run0 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box11439_15_gram93_right : Option (Grid 12) := box11439_15_gram93_rightRows.map Grid.ofRows
private theorem box11439_15_gram93_right_eq : splitChild? row11439Orientation.signs box11439_15_gram93_run0 0 0 3 10 (-97309804089542) true = box11439_15_gram93_right := by decide +kernel

private def box11439_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram93_left.bind (run row11439Orientation.signs 9 0x2130327070a5a1837083a052815087a385a3))).map Grid.toRows)
private def box11439_15_gram94_run0 : Option (Grid 12) := box11439_15_gram94_run0Rows.map Grid.ofRows
private theorem box11439_15_gram94_run0_eq : (box11439_15_gram93_left.bind (run row11439Orientation.signs 9 0x2130327070a5a1837083a052815087a385a3)) = box11439_15_gram94_run0 := by decide +kernel

private theorem box11439_15_gram94_run : box11439_15_gram93_left.bind (run row11439Orientation.signs 9 0x2130327070a5a1837083a052815087a385a3) = box11439_15_gram94_run0 :=
  box11439_15_gram94_run0_eq

private def box11439_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram94_run0 0 0 3 5 (-93262376314769) false).map Grid.toRows)
private def box11439_15_gram94_left : Option (Grid 12) := box11439_15_gram94_leftRows.map Grid.ofRows
private theorem box11439_15_gram94_left_eq : splitChild? row11439Orientation.signs box11439_15_gram94_run0 0 0 3 5 (-93262376314769) false = box11439_15_gram94_left := by decide +kernel

private def box11439_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram94_run0 0 0 3 5 (-93262376314769) true).map Grid.toRows)
private def box11439_15_gram94_right : Option (Grid 12) := box11439_15_gram94_rightRows.map Grid.ofRows
private theorem box11439_15_gram94_right_eq : splitChild? row11439Orientation.signs box11439_15_gram94_run0 0 0 3 5 (-93262376314769) true = box11439_15_gram94_right := by decide +kernel

private def box11439_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram94_left.bind (run row11439Orientation.signs 13 0x10a3a043a172a152a052a27121a7a183a7534031435081505130))).map Grid.toRows)
private def box11439_15_gram95_run0 : Option (Grid 12) := box11439_15_gram95_run0Rows.map Grid.ofRows
private theorem box11439_15_gram95_run0_eq : (box11439_15_gram94_left.bind (run row11439Orientation.signs 13 0x10a3a043a172a152a052a27121a7a183a7534031435081505130)) = box11439_15_gram95_run0 := by decide +kernel

private theorem box11439_15_gram95_run : box11439_15_gram94_left.bind (run row11439Orientation.signs 13 0x10a3a043a172a152a052a27121a7a183a7534031435081505130) = box11439_15_gram95_run0 :=
  box11439_15_gram95_run0_eq

def box11439_15_gram95 : Tree 12 := .close 13 0x10a3a043a172a152a052a27121a7a183a7534031435081505130
private theorem box11439_15_gram95_checked : box11439_15_gram95.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram95_run (by decide +kernel)

private def box11439_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram94_right.bind (run row11439Orientation.signs 22 0x723032a57083a27187a0213070a5a1838753a052a27132708170a27587a385a37083a173a073a75387537053))).map Grid.toRows)
private def box11439_15_gram96_run0 : Option (Grid 12) := box11439_15_gram96_run0Rows.map Grid.ofRows
private theorem box11439_15_gram96_run0_eq : (box11439_15_gram94_right.bind (run row11439Orientation.signs 22 0x723032a57083a27187a0213070a5a1838753a052a27132708170a27587a385a37083a173a073a75387537053)) = box11439_15_gram96_run0 := by decide +kernel

private theorem box11439_15_gram96_run : box11439_15_gram94_right.bind (run row11439Orientation.signs 22 0x723032a57083a27187a0213070a5a1838753a052a27132708170a27587a385a37083a173a073a75387537053) = box11439_15_gram96_run0 :=
  box11439_15_gram96_run0_eq

def box11439_15_gram96 : Tree 12 := .close 22 0x723032a57083a27187a0213070a5a1838753a052a27132708170a27587a385a37083a173a073a75387537053
private theorem box11439_15_gram96_checked : box11439_15_gram96.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram96_run (by decide +kernel)

def box11439_15_gram94 : Tree 12 := .split 9 0x2130327070a5a1837083a052815087a385a3 3 5 (-93262376314769) box11439_15_gram95 box11439_15_gram96
private theorem box11439_15_gram94_checked : box11439_15_gram94.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram94_run box11439_15_gram94_left_eq box11439_15_gram94_right_eq box11439_15_gram95_checked box11439_15_gram96_checked

private def box11439_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram93_right.bind (run row11439Orientation.signs 23 0xa07171a0a170a130a183a0738170873070a37083875385a070a5a043a05240314350a27585a3a073a75340314350))).map Grid.toRows)
private def box11439_15_gram97_run0 : Option (Grid 12) := box11439_15_gram97_run0Rows.map Grid.ofRows
private theorem box11439_15_gram97_run0_eq : (box11439_15_gram93_right.bind (run row11439Orientation.signs 23 0xa07171a0a170a130a183a0738170873070a37083875385a070a5a043a05240314350a27585a3a073a75340314350)) = box11439_15_gram97_run0 := by decide +kernel

private theorem box11439_15_gram97_run : box11439_15_gram93_right.bind (run row11439Orientation.signs 23 0xa07171a0a170a130a183a0738170873070a37083875385a070a5a043a05240314350a27585a3a073a75340314350) = box11439_15_gram97_run0 :=
  box11439_15_gram97_run0_eq

def box11439_15_gram97 : Tree 12 := .close 23 0xa07171a0a170a130a183a0738170873070a37083875385a070a5a043a05240314350a27585a3a073a75340314350
private theorem box11439_15_gram97_checked : box11439_15_gram97.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram97_run (by decide +kernel)

def box11439_15_gram93 : Tree 12 := .split 7 0x4031435040537032403143505130 3 10 (-97309804089542) box11439_15_gram94 box11439_15_gram97
private theorem box11439_15_gram93_checked : box11439_15_gram93.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram93_run box11439_15_gram93_left_eq box11439_15_gram93_right_eq box11439_15_gram94_checked box11439_15_gram97_checked

def box11439_15_gram89 : Tree 12 := .split 3 0xa27585a3a753 0 5 (71921929329129) box11439_15_gram90 box11439_15_gram93
private theorem box11439_15_gram89_checked : box11439_15_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram89_run box11439_15_gram89_left_eq box11439_15_gram89_right_eq box11439_15_gram90_checked box11439_15_gram93_checked

private theorem box11439_15_gram98_run : box11439_15_gram88_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram88_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram88_right

private def box11439_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram88_right 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box11439_15_gram98_left : Option (Grid 12) := box11439_15_gram98_leftRows.map Grid.ofRows
private theorem box11439_15_gram98_left_eq : splitChild? row11439Orientation.signs box11439_15_gram88_right 0 0 0 5 (71921929329129) false = box11439_15_gram98_left := by decide +kernel

private def box11439_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram88_right 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box11439_15_gram98_right : Option (Grid 12) := box11439_15_gram98_rightRows.map Grid.ofRows
private theorem box11439_15_gram98_right_eq : splitChild? row11439Orientation.signs box11439_15_gram88_right 0 0 0 5 (71921929329129) true = box11439_15_gram98_right := by decide +kernel

private def box11439_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram98_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_15_gram99_run0 : Option (Grid 12) := box11439_15_gram99_run0Rows.map Grid.ofRows
private theorem box11439_15_gram99_run0_eq : (box11439_15_gram98_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_15_gram99_run0 := by decide +kernel

private theorem box11439_15_gram99_run : box11439_15_gram98_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_15_gram99_run0 :=
  box11439_15_gram99_run0_eq

def box11439_15_gram99 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_15_gram99_checked : box11439_15_gram99.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram99_run (by decide +kernel)

private theorem box11439_15_gram100_run : box11439_15_gram98_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram98_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram98_right

private def box11439_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram98_right 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box11439_15_gram100_left : Option (Grid 12) := box11439_15_gram100_leftRows.map Grid.ofRows
private theorem box11439_15_gram100_left_eq : splitChild? row11439Orientation.signs box11439_15_gram98_right 0 0 3 10 (-97309804089542) false = box11439_15_gram100_left := by decide +kernel

private def box11439_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram98_right 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box11439_15_gram100_right : Option (Grid 12) := box11439_15_gram100_rightRows.map Grid.ofRows
private theorem box11439_15_gram100_right_eq : splitChild? row11439Orientation.signs box11439_15_gram98_right 0 0 3 10 (-97309804089542) true = box11439_15_gram100_right := by decide +kernel

private theorem box11439_15_gram101_run : box11439_15_gram100_left.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram100_left :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram100_left

private def box11439_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram100_left 0 0 3 5 (-51005040073991) false).map Grid.toRows)
private def box11439_15_gram101_left : Option (Grid 12) := box11439_15_gram101_leftRows.map Grid.ofRows
private theorem box11439_15_gram101_left_eq : splitChild? row11439Orientation.signs box11439_15_gram100_left 0 0 3 5 (-51005040073991) false = box11439_15_gram101_left := by decide +kernel

private def box11439_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram100_left 0 0 3 5 (-51005040073991) true).map Grid.toRows)
private def box11439_15_gram101_right : Option (Grid 12) := box11439_15_gram101_rightRows.map Grid.ofRows
private theorem box11439_15_gram101_right_eq : splitChild? row11439Orientation.signs box11439_15_gram100_left 0 0 3 5 (-51005040073991) true = box11439_15_gram101_right := by decide +kernel

private def box11439_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram101_left.bind (run row11439Orientation.signs 7 0xa07370a570838753a05285a3a753))).map Grid.toRows)
private def box11439_15_gram102_run0 : Option (Grid 12) := box11439_15_gram102_run0Rows.map Grid.ofRows
private theorem box11439_15_gram102_run0_eq : (box11439_15_gram101_left.bind (run row11439Orientation.signs 7 0xa07370a570838753a05285a3a753)) = box11439_15_gram102_run0 := by decide +kernel

private theorem box11439_15_gram102_run : box11439_15_gram101_left.bind (run row11439Orientation.signs 7 0xa07370a570838753a05285a3a753) = box11439_15_gram102_run0 :=
  box11439_15_gram102_run0_eq

private def box11439_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram102_run0 0 0 0 5 (92944708016892) false).map Grid.toRows)
private def box11439_15_gram102_left : Option (Grid 12) := box11439_15_gram102_leftRows.map Grid.ofRows
private theorem box11439_15_gram102_left_eq : splitChild? row11439Orientation.signs box11439_15_gram102_run0 0 0 0 5 (92944708016892) false = box11439_15_gram102_left := by decide +kernel

private def box11439_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram102_run0 0 0 0 5 (92944708016892) true).map Grid.toRows)
private def box11439_15_gram102_right : Option (Grid 12) := box11439_15_gram102_rightRows.map Grid.ofRows
private theorem box11439_15_gram102_right_eq : splitChild? row11439Orientation.signs box11439_15_gram102_run0 0 0 0 5 (92944708016892) true = box11439_15_gram102_right := by decide +kernel

private def box11439_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram102_left.bind (run row11439Orientation.signs 14 0x10a3a152a0525132a271a15021303210a183a053a052815021505130))).map Grid.toRows)
private def box11439_15_gram103_run0 : Option (Grid 12) := box11439_15_gram103_run0Rows.map Grid.ofRows
private theorem box11439_15_gram103_run0_eq : (box11439_15_gram102_left.bind (run row11439Orientation.signs 14 0x10a3a152a0525132a271a15021303210a183a053a052815021505130)) = box11439_15_gram103_run0 := by decide +kernel

private theorem box11439_15_gram103_run : box11439_15_gram102_left.bind (run row11439Orientation.signs 14 0x10a3a152a0525132a271a15021303210a183a053a052815021505130) = box11439_15_gram103_run0 :=
  box11439_15_gram103_run0_eq

def box11439_15_gram103 : Tree 12 := .close 14 0x10a3a152a0525132a271a15021303210a183a053a052815021505130
private theorem box11439_15_gram103_checked : box11439_15_gram103.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram102_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram103_run (by decide +kernel)

private def box11439_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram102_right.bind (run row11439Orientation.signs 9 0x312032a5a27121303210a183815021505130))).map Grid.toRows)
private def box11439_15_gram104_run0 : Option (Grid 12) := box11439_15_gram104_run0Rows.map Grid.ofRows
private theorem box11439_15_gram104_run0_eq : (box11439_15_gram102_right.bind (run row11439Orientation.signs 9 0x312032a5a27121303210a183815021505130)) = box11439_15_gram104_run0 := by decide +kernel

private theorem box11439_15_gram104_run : box11439_15_gram102_right.bind (run row11439Orientation.signs 9 0x312032a5a27121303210a183815021505130) = box11439_15_gram104_run0 :=
  box11439_15_gram104_run0_eq

def box11439_15_gram104 : Tree 12 := .close 9 0x312032a5a27121303210a183815021505130
private theorem box11439_15_gram104_checked : box11439_15_gram104.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram104_run (by decide +kernel)

def box11439_15_gram102 : Tree 12 := .split 7 0xa07370a570838753a05285a3a753 0 5 (92944708016892) box11439_15_gram103 box11439_15_gram104
private theorem box11439_15_gram102_checked : box11439_15_gram102.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram101_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram102_run box11439_15_gram102_left_eq box11439_15_gram102_right_eq box11439_15_gram103_checked box11439_15_gram104_checked

private def box11439_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram101_right.bind (run row11439Orientation.signs 6 0x312032a5a276a75321505130))).map Grid.toRows)
private def box11439_15_gram105_run0 : Option (Grid 12) := box11439_15_gram105_run0Rows.map Grid.ofRows
private theorem box11439_15_gram105_run0_eq : (box11439_15_gram101_right.bind (run row11439Orientation.signs 6 0x312032a5a276a75321505130)) = box11439_15_gram105_run0 := by decide +kernel

private theorem box11439_15_gram105_run : box11439_15_gram101_right.bind (run row11439Orientation.signs 6 0x312032a5a276a75321505130) = box11439_15_gram105_run0 :=
  box11439_15_gram105_run0_eq

def box11439_15_gram105 : Tree 12 := .close 6 0x312032a5a276a75321505130
private theorem box11439_15_gram105_checked : box11439_15_gram105.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram101_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram105_run (by decide +kernel)

def box11439_15_gram101 : Tree 12 := .split 0 0x0 3 5 (-51005040073991) box11439_15_gram102 box11439_15_gram105
private theorem box11439_15_gram101_checked : box11439_15_gram101.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram100_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram101_run box11439_15_gram101_left_eq box11439_15_gram101_right_eq box11439_15_gram102_checked box11439_15_gram105_checked

private theorem box11439_15_gram106_run : box11439_15_gram100_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram100_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram100_right

private def box11439_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram100_right 0 0 3 5 (-51005040073991) false).map Grid.toRows)
private def box11439_15_gram106_left : Option (Grid 12) := box11439_15_gram106_leftRows.map Grid.ofRows
private theorem box11439_15_gram106_left_eq : splitChild? row11439Orientation.signs box11439_15_gram100_right 0 0 3 5 (-51005040073991) false = box11439_15_gram106_left := by decide +kernel

private def box11439_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram100_right 0 0 3 5 (-51005040073991) true).map Grid.toRows)
private def box11439_15_gram106_right : Option (Grid 12) := box11439_15_gram106_rightRows.map Grid.ofRows
private theorem box11439_15_gram106_right_eq : splitChild? row11439Orientation.signs box11439_15_gram100_right 0 0 3 5 (-51005040073991) true = box11439_15_gram106_right := by decide +kernel

private def box11439_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram106_left.bind (run row11439Orientation.signs 10 0xa07370a570838753a052403143a5a27585a3a753))).map Grid.toRows)
private def box11439_15_gram107_run0 : Option (Grid 12) := box11439_15_gram107_run0Rows.map Grid.ofRows
private theorem box11439_15_gram107_run0_eq : (box11439_15_gram106_left.bind (run row11439Orientation.signs 10 0xa07370a570838753a052403143a5a27585a3a753)) = box11439_15_gram107_run0 := by decide +kernel

private theorem box11439_15_gram107_run : box11439_15_gram106_left.bind (run row11439Orientation.signs 10 0xa07370a570838753a052403143a5a27585a3a753) = box11439_15_gram107_run0 :=
  box11439_15_gram107_run0_eq

private def box11439_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram107_run0 0 0 0 5 (92944708016892) false).map Grid.toRows)
private def box11439_15_gram107_left : Option (Grid 12) := box11439_15_gram107_leftRows.map Grid.ofRows
private theorem box11439_15_gram107_left_eq : splitChild? row11439Orientation.signs box11439_15_gram107_run0 0 0 0 5 (92944708016892) false = box11439_15_gram107_left := by decide +kernel

private def box11439_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram107_run0 0 0 0 5 (92944708016892) true).map Grid.toRows)
private def box11439_15_gram107_right : Option (Grid 12) := box11439_15_gram107_rightRows.map Grid.ofRows
private theorem box11439_15_gram107_right_eq : splitChild? row11439Orientation.signs box11439_15_gram107_run0 0 0 0 5 (92944708016892) true = box11439_15_gram107_right := by decide +kernel

private def box11439_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram107_left.bind (run row11439Orientation.signs 3 0x50a3a053a052))).map Grid.toRows)
private def box11439_15_gram108_run0 : Option (Grid 12) := box11439_15_gram108_run0Rows.map Grid.ofRows
private theorem box11439_15_gram108_run0_eq : (box11439_15_gram107_left.bind (run row11439Orientation.signs 3 0x50a3a053a052)) = box11439_15_gram108_run0 := by decide +kernel

private theorem box11439_15_gram108_run : box11439_15_gram107_left.bind (run row11439Orientation.signs 3 0x50a3a053a052) = box11439_15_gram108_run0 :=
  box11439_15_gram108_run0_eq

def box11439_15_gram108 : Tree 12 := .close 3 0x50a3a053a052
private theorem box11439_15_gram108_checked : box11439_15_gram108.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram108_run (by decide +kernel)

private def box11439_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram107_right.bind (run row11439Orientation.signs 23 0x10a440a3a183a073a053a052a27140314321817042502130321070a3a18370534053a05240314350815021505130))).map Grid.toRows)
private def box11439_15_gram109_run0 : Option (Grid 12) := box11439_15_gram109_run0Rows.map Grid.ofRows
private theorem box11439_15_gram109_run0_eq : (box11439_15_gram107_right.bind (run row11439Orientation.signs 23 0x10a440a3a183a073a053a052a27140314321817042502130321070a3a18370534053a05240314350815021505130)) = box11439_15_gram109_run0 := by decide +kernel

private theorem box11439_15_gram109_run : box11439_15_gram107_right.bind (run row11439Orientation.signs 23 0x10a440a3a183a073a053a052a27140314321817042502130321070a3a18370534053a05240314350815021505130) = box11439_15_gram109_run0 :=
  box11439_15_gram109_run0_eq

def box11439_15_gram109 : Tree 12 := .close 23 0x10a440a3a183a073a053a052a27140314321817042502130321070a3a18370534053a05240314350815021505130
private theorem box11439_15_gram109_checked : box11439_15_gram109.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram109_run (by decide +kernel)

def box11439_15_gram107 : Tree 12 := .split 10 0xa07370a570838753a052403143a5a27585a3a753 0 5 (92944708016892) box11439_15_gram108 box11439_15_gram109
private theorem box11439_15_gram107_checked : box11439_15_gram107.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram107_run box11439_15_gram107_left_eq box11439_15_gram107_right_eq box11439_15_gram108_checked box11439_15_gram109_checked

private def box11439_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram106_right.bind (run row11439Orientation.signs 10 0x321032a5a25321303210a27676a5a75321505130))).map Grid.toRows)
private def box11439_15_gram110_run0 : Option (Grid 12) := box11439_15_gram110_run0Rows.map Grid.ofRows
private theorem box11439_15_gram110_run0_eq : (box11439_15_gram106_right.bind (run row11439Orientation.signs 10 0x321032a5a25321303210a27676a5a75321505130)) = box11439_15_gram110_run0 := by decide +kernel

private theorem box11439_15_gram110_run : box11439_15_gram106_right.bind (run row11439Orientation.signs 10 0x321032a5a25321303210a27676a5a75321505130) = box11439_15_gram110_run0 :=
  box11439_15_gram110_run0_eq

def box11439_15_gram110 : Tree 12 := .close 10 0x321032a5a25321303210a27676a5a75321505130
private theorem box11439_15_gram110_checked : box11439_15_gram110.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram110_run (by decide +kernel)

def box11439_15_gram106 : Tree 12 := .split 0 0x0 3 5 (-51005040073991) box11439_15_gram107 box11439_15_gram110
private theorem box11439_15_gram106_checked : box11439_15_gram106.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram100_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram106_run box11439_15_gram106_left_eq box11439_15_gram106_right_eq box11439_15_gram107_checked box11439_15_gram110_checked

def box11439_15_gram100 : Tree 12 := .split 0 0x0 3 10 (-97309804089542) box11439_15_gram101 box11439_15_gram106
private theorem box11439_15_gram100_checked : box11439_15_gram100.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram100_run box11439_15_gram100_left_eq box11439_15_gram100_right_eq box11439_15_gram101_checked box11439_15_gram106_checked

def box11439_15_gram98 : Tree 12 := .split 0 0x0 0 5 (71921929329129) box11439_15_gram99 box11439_15_gram100
private theorem box11439_15_gram98_checked : box11439_15_gram98.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram98_run box11439_15_gram98_left_eq box11439_15_gram98_right_eq box11439_15_gram99_checked box11439_15_gram100_checked

def box11439_15_gram88 : Tree 12 := .split 0 0x0 3 5 (-72133708194380) box11439_15_gram89 box11439_15_gram98
private theorem box11439_15_gram88_checked : box11439_15_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram88_run box11439_15_gram88_left_eq box11439_15_gram88_right_eq box11439_15_gram89_checked box11439_15_gram98_checked

private def box11439_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram87_right.bind (run row11439Orientation.signs 1 0xa083))).map Grid.toRows)
private def box11439_15_gram111_run0 : Option (Grid 12) := box11439_15_gram111_run0Rows.map Grid.ofRows
private theorem box11439_15_gram111_run0_eq : (box11439_15_gram87_right.bind (run row11439Orientation.signs 1 0xa083)) = box11439_15_gram111_run0 := by decide +kernel

private theorem box11439_15_gram111_run : box11439_15_gram87_right.bind (run row11439Orientation.signs 1 0xa083) = box11439_15_gram111_run0 :=
  box11439_15_gram111_run0_eq

private def box11439_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram111_run0 0 0 3 5 (-72133708194380) false).map Grid.toRows)
private def box11439_15_gram111_left : Option (Grid 12) := box11439_15_gram111_leftRows.map Grid.ofRows
private theorem box11439_15_gram111_left_eq : splitChild? row11439Orientation.signs box11439_15_gram111_run0 0 0 3 5 (-72133708194380) false = box11439_15_gram111_left := by decide +kernel

private def box11439_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram111_run0 0 0 3 5 (-72133708194380) true).map Grid.toRows)
private def box11439_15_gram111_right : Option (Grid 12) := box11439_15_gram111_rightRows.map Grid.ofRows
private theorem box11439_15_gram111_right_eq : splitChild? row11439Orientation.signs box11439_15_gram111_run0 0 0 3 5 (-72133708194380) true = box11439_15_gram111_right := by decide +kernel

private def box11439_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram111_left.bind (run row11439Orientation.signs 4 0x403143a5a275a753))).map Grid.toRows)
private def box11439_15_gram112_run0 : Option (Grid 12) := box11439_15_gram112_run0Rows.map Grid.ofRows
private theorem box11439_15_gram112_run0_eq : (box11439_15_gram111_left.bind (run row11439Orientation.signs 4 0x403143a5a275a753)) = box11439_15_gram112_run0 := by decide +kernel

private theorem box11439_15_gram112_run : box11439_15_gram111_left.bind (run row11439Orientation.signs 4 0x403143a5a275a753) = box11439_15_gram112_run0 :=
  box11439_15_gram112_run0_eq

private def box11439_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram112_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box11439_15_gram112_left : Option (Grid 12) := box11439_15_gram112_leftRows.map Grid.ofRows
private theorem box11439_15_gram112_left_eq : splitChild? row11439Orientation.signs box11439_15_gram112_run0 0 0 0 5 (71921929329129) false = box11439_15_gram112_left := by decide +kernel

private def box11439_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram112_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box11439_15_gram112_right : Option (Grid 12) := box11439_15_gram112_rightRows.map Grid.ofRows
private theorem box11439_15_gram112_right_eq : splitChild? row11439Orientation.signs box11439_15_gram112_run0 0 0 0 5 (71921929329129) true = box11439_15_gram112_right := by decide +kernel

private def box11439_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram112_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150))).map Grid.toRows)
private def box11439_15_gram113_run0 : Option (Grid 12) := box11439_15_gram113_run0Rows.map Grid.ofRows
private theorem box11439_15_gram113_run0_eq : (box11439_15_gram112_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150)) = box11439_15_gram113_run0 := by decide +kernel

private theorem box11439_15_gram113_run : box11439_15_gram112_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150) = box11439_15_gram113_run0 :=
  box11439_15_gram113_run0_eq

def box11439_15_gram113 : Tree 12 := .close 5 0x312032a5a24332102150
private theorem box11439_15_gram113_checked : box11439_15_gram113.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram113_run (by decide +kernel)

private def box11439_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram112_right.bind (run row11439Orientation.signs 3 0xa43040a3a052))).map Grid.toRows)
private def box11439_15_gram114_run0 : Option (Grid 12) := box11439_15_gram114_run0Rows.map Grid.ofRows
private theorem box11439_15_gram114_run0_eq : (box11439_15_gram112_right.bind (run row11439Orientation.signs 3 0xa43040a3a052)) = box11439_15_gram114_run0 := by decide +kernel

private theorem box11439_15_gram114_run : box11439_15_gram112_right.bind (run row11439Orientation.signs 3 0xa43040a3a052) = box11439_15_gram114_run0 :=
  box11439_15_gram114_run0_eq

def box11439_15_gram114 : Tree 12 := .close 3 0xa43040a3a052
private theorem box11439_15_gram114_checked : box11439_15_gram114.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram112_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram114_run (by decide +kernel)

def box11439_15_gram112 : Tree 12 := .split 4 0x403143a5a275a753 0 5 (71921929329129) box11439_15_gram113 box11439_15_gram114
private theorem box11439_15_gram112_checked : box11439_15_gram112.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram112_run box11439_15_gram112_left_eq box11439_15_gram112_right_eq box11439_15_gram113_checked box11439_15_gram114_checked

private theorem box11439_15_gram115_run : box11439_15_gram111_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram111_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram111_right

private def box11439_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram111_right 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box11439_15_gram115_left : Option (Grid 12) := box11439_15_gram115_leftRows.map Grid.ofRows
private theorem box11439_15_gram115_left_eq : splitChild? row11439Orientation.signs box11439_15_gram111_right 0 0 0 5 (71921929329129) false = box11439_15_gram115_left := by decide +kernel

private def box11439_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram111_right 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box11439_15_gram115_right : Option (Grid 12) := box11439_15_gram115_rightRows.map Grid.ofRows
private theorem box11439_15_gram115_right_eq : splitChild? row11439Orientation.signs box11439_15_gram111_right 0 0 0 5 (71921929329129) true = box11439_15_gram115_right := by decide +kernel

private def box11439_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram115_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_15_gram116_run0 : Option (Grid 12) := box11439_15_gram116_run0Rows.map Grid.ofRows
private theorem box11439_15_gram116_run0_eq : (box11439_15_gram115_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_15_gram116_run0 := by decide +kernel

private theorem box11439_15_gram116_run : box11439_15_gram115_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_15_gram116_run0 :=
  box11439_15_gram116_run0_eq

def box11439_15_gram116 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_15_gram116_checked : box11439_15_gram116.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram115_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram116_run (by decide +kernel)

private theorem box11439_15_gram117_run : box11439_15_gram115_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram115_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram115_right

private def box11439_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram115_right 0 0 3 10 (-52354182665582) false).map Grid.toRows)
private def box11439_15_gram117_left : Option (Grid 12) := box11439_15_gram117_leftRows.map Grid.ofRows
private theorem box11439_15_gram117_left_eq : splitChild? row11439Orientation.signs box11439_15_gram115_right 0 0 3 10 (-52354182665582) false = box11439_15_gram117_left := by decide +kernel

private def box11439_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram115_right 0 0 3 10 (-52354182665582) true).map Grid.toRows)
private def box11439_15_gram117_right : Option (Grid 12) := box11439_15_gram117_rightRows.map Grid.ofRows
private theorem box11439_15_gram117_right_eq : splitChild? row11439Orientation.signs box11439_15_gram115_right 0 0 3 10 (-52354182665582) true = box11439_15_gram117_right := by decide +kernel

private theorem box11439_15_gram118_run : box11439_15_gram117_left.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram117_left :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram117_left

private def box11439_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram117_left 0 0 3 5 (-51005040073991) false).map Grid.toRows)
private def box11439_15_gram118_left : Option (Grid 12) := box11439_15_gram118_leftRows.map Grid.ofRows
private theorem box11439_15_gram118_left_eq : splitChild? row11439Orientation.signs box11439_15_gram117_left 0 0 3 5 (-51005040073991) false = box11439_15_gram118_left := by decide +kernel

private def box11439_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram117_left 0 0 3 5 (-51005040073991) true).map Grid.toRows)
private def box11439_15_gram118_right : Option (Grid 12) := box11439_15_gram118_rightRows.map Grid.ofRows
private theorem box11439_15_gram118_right_eq : splitChild? row11439Orientation.signs box11439_15_gram117_left 0 0 3 5 (-51005040073991) true = box11439_15_gram118_right := by decide +kernel

private def box11439_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram118_left.bind (run row11439Orientation.signs 9 0xa253a2433241213043a532a5a275a7534253))).map Grid.toRows)
private def box11439_15_gram119_run0 : Option (Grid 12) := box11439_15_gram119_run0Rows.map Grid.ofRows
private theorem box11439_15_gram119_run0_eq : (box11439_15_gram118_left.bind (run row11439Orientation.signs 9 0xa253a2433241213043a532a5a275a7534253)) = box11439_15_gram119_run0 := by decide +kernel

private theorem box11439_15_gram119_run : box11439_15_gram118_left.bind (run row11439Orientation.signs 9 0xa253a2433241213043a532a5a275a7534253) = box11439_15_gram119_run0 :=
  box11439_15_gram119_run0_eq

def box11439_15_gram119 : Tree 12 := .close 9 0xa253a2433241213043a532a5a275a7534253
private theorem box11439_15_gram119_checked : box11439_15_gram119.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram119_run (by decide +kernel)

private def box11439_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram118_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130))).map Grid.toRows)
private def box11439_15_gram120_run0 : Option (Grid 12) := box11439_15_gram120_run0Rows.map Grid.ofRows
private theorem box11439_15_gram120_run0_eq : (box11439_15_gram118_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130)) = box11439_15_gram120_run0 := by decide +kernel

private theorem box11439_15_gram120_run : box11439_15_gram118_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130) = box11439_15_gram120_run0 :=
  box11439_15_gram120_run0_eq

def box11439_15_gram120 : Tree 12 := .close 6 0xa273a2533210a75321505130
private theorem box11439_15_gram120_checked : box11439_15_gram120.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram120_run (by decide +kernel)

def box11439_15_gram118 : Tree 12 := .split 0 0x0 3 5 (-51005040073991) box11439_15_gram119 box11439_15_gram120
private theorem box11439_15_gram118_checked : box11439_15_gram118.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram118_run box11439_15_gram118_left_eq box11439_15_gram118_right_eq box11439_15_gram119_checked box11439_15_gram120_checked

private def box11439_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram117_right.bind (run row11439Orientation.signs 1 0x43a5))).map Grid.toRows)
private def box11439_15_gram121_run0 : Option (Grid 12) := box11439_15_gram121_run0Rows.map Grid.ofRows
private theorem box11439_15_gram121_run0_eq : (box11439_15_gram117_right.bind (run row11439Orientation.signs 1 0x43a5)) = box11439_15_gram121_run0 := by decide +kernel

private theorem box11439_15_gram121_run : box11439_15_gram117_right.bind (run row11439Orientation.signs 1 0x43a5) = box11439_15_gram121_run0 :=
  box11439_15_gram121_run0_eq

private def box11439_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram121_run0 0 0 3 5 (-51005040073991) false).map Grid.toRows)
private def box11439_15_gram121_left : Option (Grid 12) := box11439_15_gram121_leftRows.map Grid.ofRows
private theorem box11439_15_gram121_left_eq : splitChild? row11439Orientation.signs box11439_15_gram121_run0 0 0 3 5 (-51005040073991) false = box11439_15_gram121_left := by decide +kernel

private def box11439_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram121_run0 0 0 3 5 (-51005040073991) true).map Grid.toRows)
private def box11439_15_gram121_right : Option (Grid 12) := box11439_15_gram121_rightRows.map Grid.ofRows
private theorem box11439_15_gram121_right_eq : splitChild? row11439Orientation.signs box11439_15_gram121_run0 0 0 3 5 (-51005040073991) true = box11439_15_gram121_right := by decide +kernel

private def box11439_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram121_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753))).map Grid.toRows)
private def box11439_15_gram122_run0 : Option (Grid 12) := box11439_15_gram122_run0Rows.map Grid.ofRows
private theorem box11439_15_gram122_run0_eq : (box11439_15_gram121_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753)) = box11439_15_gram122_run0 := by decide +kernel

private theorem box11439_15_gram122_run : box11439_15_gram121_left.bind (run row11439Orientation.signs 5 0x3241213032a5a275a753) = box11439_15_gram122_run0 :=
  box11439_15_gram122_run0_eq

def box11439_15_gram122 : Tree 12 := .close 5 0x3241213032a5a275a753
private theorem box11439_15_gram122_checked : box11439_15_gram122.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram122_run (by decide +kernel)

private def box11439_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram121_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130))).map Grid.toRows)
private def box11439_15_gram123_run0 : Option (Grid 12) := box11439_15_gram123_run0Rows.map Grid.ofRows
private theorem box11439_15_gram123_run0_eq : (box11439_15_gram121_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130)) = box11439_15_gram123_run0 := by decide +kernel

private theorem box11439_15_gram123_run : box11439_15_gram121_right.bind (run row11439Orientation.signs 5 0xa253a243321021505130) = box11439_15_gram123_run0 :=
  box11439_15_gram123_run0_eq

def box11439_15_gram123 : Tree 12 := .close 5 0xa253a243321021505130
private theorem box11439_15_gram123_checked : box11439_15_gram123.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram123_run (by decide +kernel)

def box11439_15_gram121 : Tree 12 := .split 1 0x43a5 3 5 (-51005040073991) box11439_15_gram122 box11439_15_gram123
private theorem box11439_15_gram121_checked : box11439_15_gram121.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram121_run box11439_15_gram121_left_eq box11439_15_gram121_right_eq box11439_15_gram122_checked box11439_15_gram123_checked

def box11439_15_gram117 : Tree 12 := .split 0 0x0 3 10 (-52354182665582) box11439_15_gram118 box11439_15_gram121
private theorem box11439_15_gram117_checked : box11439_15_gram117.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram115_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram117_run box11439_15_gram117_left_eq box11439_15_gram117_right_eq box11439_15_gram118_checked box11439_15_gram121_checked

def box11439_15_gram115 : Tree 12 := .split 0 0x0 0 5 (71921929329129) box11439_15_gram116 box11439_15_gram117
private theorem box11439_15_gram115_checked : box11439_15_gram115.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram111_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram115_run box11439_15_gram115_left_eq box11439_15_gram115_right_eq box11439_15_gram116_checked box11439_15_gram117_checked

def box11439_15_gram111 : Tree 12 := .split 1 0xa083 3 5 (-72133708194380) box11439_15_gram112 box11439_15_gram115
private theorem box11439_15_gram111_checked : box11439_15_gram111.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram111_run box11439_15_gram111_left_eq box11439_15_gram111_right_eq box11439_15_gram112_checked box11439_15_gram115_checked

def box11439_15_gram87 : Tree 12 := .split 0 0x0 3 10 (-74831993377562) box11439_15_gram88 box11439_15_gram111
private theorem box11439_15_gram87_checked : box11439_15_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram87_run box11439_15_gram87_left_eq box11439_15_gram87_right_eq box11439_15_gram88_checked box11439_15_gram111_checked

private def box11439_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram86_right.bind (run row11439Orientation.signs 5 0x40314310403143104053))).map Grid.toRows)
private def box11439_15_gram124_run0 : Option (Grid 12) := box11439_15_gram124_run0Rows.map Grid.ofRows
private theorem box11439_15_gram124_run0_eq : (box11439_15_gram86_right.bind (run row11439Orientation.signs 5 0x40314310403143104053)) = box11439_15_gram124_run0 := by decide +kernel

private theorem box11439_15_gram124_run : box11439_15_gram86_right.bind (run row11439Orientation.signs 5 0x40314310403143104053) = box11439_15_gram124_run0 :=
  box11439_15_gram124_run0_eq

private def box11439_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram124_run0 0 0 3 10 (-74831993377562) false).map Grid.toRows)
private def box11439_15_gram124_left : Option (Grid 12) := box11439_15_gram124_leftRows.map Grid.ofRows
private theorem box11439_15_gram124_left_eq : splitChild? row11439Orientation.signs box11439_15_gram124_run0 0 0 3 10 (-74831993377562) false = box11439_15_gram124_left := by decide +kernel

private def box11439_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram124_run0 0 0 3 10 (-74831993377562) true).map Grid.toRows)
private def box11439_15_gram124_right : Option (Grid 12) := box11439_15_gram124_rightRows.map Grid.ofRows
private theorem box11439_15_gram124_right_eq : splitChild? row11439Orientation.signs box11439_15_gram124_run0 0 0 3 10 (-74831993377562) true = box11439_15_gram124_right := by decide +kernel

private def box11439_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram124_left.bind (run row11439Orientation.signs 6 0x403143104031431040314310))).map Grid.toRows)
private def box11439_15_gram125_run0 : Option (Grid 12) := box11439_15_gram125_run0Rows.map Grid.ofRows
private theorem box11439_15_gram125_run0_eq : (box11439_15_gram124_left.bind (run row11439Orientation.signs 6 0x403143104031431040314310)) = box11439_15_gram125_run0 := by decide +kernel

private theorem box11439_15_gram125_run : box11439_15_gram124_left.bind (run row11439Orientation.signs 6 0x403143104031431040314310) = box11439_15_gram125_run0 :=
  box11439_15_gram125_run0_eq

private def box11439_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram125_run0 0 0 3 5 (-72133708194380) false).map Grid.toRows)
private def box11439_15_gram125_left : Option (Grid 12) := box11439_15_gram125_leftRows.map Grid.ofRows
private theorem box11439_15_gram125_left_eq : splitChild? row11439Orientation.signs box11439_15_gram125_run0 0 0 3 5 (-72133708194380) false = box11439_15_gram125_left := by decide +kernel

private def box11439_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram125_run0 0 0 3 5 (-72133708194380) true).map Grid.toRows)
private def box11439_15_gram125_right : Option (Grid 12) := box11439_15_gram125_rightRows.map Grid.ofRows
private theorem box11439_15_gram125_right_eq : splitChild? row11439Orientation.signs box11439_15_gram125_run0 0 0 3 5 (-72133708194380) true = box11439_15_gram125_right := by decide +kernel

private def box11439_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram125_left.bind (run row11439Orientation.signs 3 0x403143104053))).map Grid.toRows)
private def box11439_15_gram126_run0 : Option (Grid 12) := box11439_15_gram126_run0Rows.map Grid.ofRows
private theorem box11439_15_gram126_run0_eq : (box11439_15_gram125_left.bind (run row11439Orientation.signs 3 0x403143104053)) = box11439_15_gram126_run0 := by decide +kernel

private theorem box11439_15_gram126_run : box11439_15_gram125_left.bind (run row11439Orientation.signs 3 0x403143104053) = box11439_15_gram126_run0 :=
  box11439_15_gram126_run0_eq

def box11439_15_gram126 : Tree 12 := .close 3 0x403143104053
private theorem box11439_15_gram126_checked : box11439_15_gram126.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram126_run (by decide +kernel)

private def box11439_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram125_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_15_gram127_run0 : Option (Grid 12) := box11439_15_gram127_run0Rows.map Grid.ofRows
private theorem box11439_15_gram127_run0_eq : (box11439_15_gram125_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_15_gram127_run0 := by decide +kernel

private theorem box11439_15_gram127_run : box11439_15_gram125_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_15_gram127_run0 :=
  box11439_15_gram127_run0_eq

private def box11439_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram127_run0 0 0 0 5 (156013044080183) false).map Grid.toRows)
private def box11439_15_gram127_left : Option (Grid 12) := box11439_15_gram127_leftRows.map Grid.ofRows
private theorem box11439_15_gram127_left_eq : splitChild? row11439Orientation.signs box11439_15_gram127_run0 0 0 0 5 (156013044080183) false = box11439_15_gram127_left := by decide +kernel

private def box11439_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram127_run0 0 0 0 5 (156013044080183) true).map Grid.toRows)
private def box11439_15_gram127_right : Option (Grid 12) := box11439_15_gram127_rightRows.map Grid.ofRows
private theorem box11439_15_gram127_right_eq : splitChild? row11439Orientation.signs box11439_15_gram127_run0 0 0 0 5 (156013044080183) true = box11439_15_gram127_right := by decide +kernel

private def box11439_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram127_left.bind (run row11439Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11439_15_gram128_run0 : Option (Grid 12) := box11439_15_gram128_run0Rows.map Grid.ofRows
private theorem box11439_15_gram128_run0_eq : (box11439_15_gram127_left.bind (run row11439Orientation.signs 1 0x4250)) = box11439_15_gram128_run0 := by decide +kernel

private theorem box11439_15_gram128_run : box11439_15_gram127_left.bind (run row11439Orientation.signs 1 0x4250) = box11439_15_gram128_run0 :=
  box11439_15_gram128_run0_eq

private def box11439_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram128_run0 0 0 3 10 (-97309804089542) false).map Grid.toRows)
private def box11439_15_gram128_left : Option (Grid 12) := box11439_15_gram128_leftRows.map Grid.ofRows
private theorem box11439_15_gram128_left_eq : splitChild? row11439Orientation.signs box11439_15_gram128_run0 0 0 3 10 (-97309804089542) false = box11439_15_gram128_left := by decide +kernel

private def box11439_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram128_run0 0 0 3 10 (-97309804089542) true).map Grid.toRows)
private def box11439_15_gram128_right : Option (Grid 12) := box11439_15_gram128_rightRows.map Grid.ofRows
private theorem box11439_15_gram128_right_eq : splitChild? row11439Orientation.signs box11439_15_gram128_run0 0 0 3 10 (-97309804089542) true = box11439_15_gram128_right := by decide +kernel

private theorem box11439_15_gram129_run : box11439_15_gram128_left.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram128_left :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram128_left

private def box11439_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram128_left 0 0 3 5 (-51005040073991) false).map Grid.toRows)
private def box11439_15_gram129_left : Option (Grid 12) := box11439_15_gram129_leftRows.map Grid.ofRows
private theorem box11439_15_gram129_left_eq : splitChild? row11439Orientation.signs box11439_15_gram128_left 0 0 3 5 (-51005040073991) false = box11439_15_gram129_left := by decide +kernel

private def box11439_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram128_left 0 0 3 5 (-51005040073991) true).map Grid.toRows)
private def box11439_15_gram129_right : Option (Grid 12) := box11439_15_gram129_rightRows.map Grid.ofRows
private theorem box11439_15_gram129_right_eq : splitChild? row11439Orientation.signs box11439_15_gram128_left 0 0 3 5 (-51005040073991) true = box11439_15_gram129_right := by decide +kernel

private def box11439_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram129_left.bind (run row11439Orientation.signs 11 0x432032a5a24340314250324043104253405340314350))).map Grid.toRows)
private def box11439_15_gram130_run0 : Option (Grid 12) := box11439_15_gram130_run0Rows.map Grid.ofRows
private theorem box11439_15_gram130_run0_eq : (box11439_15_gram129_left.bind (run row11439Orientation.signs 11 0x432032a5a24340314250324043104253405340314350)) = box11439_15_gram130_run0 := by decide +kernel

private theorem box11439_15_gram130_run : box11439_15_gram129_left.bind (run row11439Orientation.signs 11 0x432032a5a24340314250324043104253405340314350) = box11439_15_gram130_run0 :=
  box11439_15_gram130_run0_eq

def box11439_15_gram130 : Tree 12 := .close 11 0x432032a5a24340314250324043104253405340314350
private theorem box11439_15_gram130_checked : box11439_15_gram130.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram129_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram130_run (by decide +kernel)

private def box11439_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram129_right.bind (run row11439Orientation.signs 6 0x3241213032a5a27676a5a753))).map Grid.toRows)
private def box11439_15_gram131_run0 : Option (Grid 12) := box11439_15_gram131_run0Rows.map Grid.ofRows
private theorem box11439_15_gram131_run0_eq : (box11439_15_gram129_right.bind (run row11439Orientation.signs 6 0x3241213032a5a27676a5a753)) = box11439_15_gram131_run0 := by decide +kernel

private theorem box11439_15_gram131_run : box11439_15_gram129_right.bind (run row11439Orientation.signs 6 0x3241213032a5a27676a5a753) = box11439_15_gram131_run0 :=
  box11439_15_gram131_run0_eq

def box11439_15_gram131 : Tree 12 := .close 6 0x3241213032a5a27676a5a753
private theorem box11439_15_gram131_checked : box11439_15_gram131.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram129_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram131_run (by decide +kernel)

def box11439_15_gram129 : Tree 12 := .split 0 0x0 3 5 (-51005040073991) box11439_15_gram130 box11439_15_gram131
private theorem box11439_15_gram129_checked : box11439_15_gram129.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram129_run box11439_15_gram129_left_eq box11439_15_gram129_right_eq box11439_15_gram130_checked box11439_15_gram131_checked

private def box11439_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram128_right.bind (run row11439Orientation.signs 5 0xa043a052a073a753a243))).map Grid.toRows)
private def box11439_15_gram132_run0 : Option (Grid 12) := box11439_15_gram132_run0Rows.map Grid.ofRows
private theorem box11439_15_gram132_run0_eq : (box11439_15_gram128_right.bind (run row11439Orientation.signs 5 0xa043a052a073a753a243)) = box11439_15_gram132_run0 := by decide +kernel

private theorem box11439_15_gram132_run : box11439_15_gram128_right.bind (run row11439Orientation.signs 5 0xa043a052a073a753a243) = box11439_15_gram132_run0 :=
  box11439_15_gram132_run0_eq

private def box11439_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram132_run0 0 0 3 5 (-51005040073991) false).map Grid.toRows)
private def box11439_15_gram132_left : Option (Grid 12) := box11439_15_gram132_leftRows.map Grid.ofRows
private theorem box11439_15_gram132_left_eq : splitChild? row11439Orientation.signs box11439_15_gram132_run0 0 0 3 5 (-51005040073991) false = box11439_15_gram132_left := by decide +kernel

private def box11439_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram132_run0 0 0 3 5 (-51005040073991) true).map Grid.toRows)
private def box11439_15_gram132_right : Option (Grid 12) := box11439_15_gram132_rightRows.map Grid.ofRows
private theorem box11439_15_gram132_right_eq : splitChild? row11439Orientation.signs box11439_15_gram132_run0 0 0 3 5 (-51005040073991) true = box11439_15_gram132_right := by decide +kernel

private def box11439_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram132_left.bind (run row11439Orientation.signs 13 0xa43232414250a2402130432032a542534053a243a04340314350))).map Grid.toRows)
private def box11439_15_gram133_run0 : Option (Grid 12) := box11439_15_gram133_run0Rows.map Grid.ofRows
private theorem box11439_15_gram133_run0_eq : (box11439_15_gram132_left.bind (run row11439Orientation.signs 13 0xa43232414250a2402130432032a542534053a243a04340314350)) = box11439_15_gram133_run0 := by decide +kernel

private theorem box11439_15_gram133_run : box11439_15_gram132_left.bind (run row11439Orientation.signs 13 0xa43232414250a2402130432032a542534053a243a04340314350) = box11439_15_gram133_run0 :=
  box11439_15_gram133_run0_eq

def box11439_15_gram133 : Tree 12 := .close 13 0xa43232414250a2402130432032a542534053a243a04340314350
private theorem box11439_15_gram133_checked : box11439_15_gram133.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram132_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram133_run (by decide +kernel)

private def box11439_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram132_right.bind (run row11439Orientation.signs 7 0x43a0432032a5a052a27676a5a753))).map Grid.toRows)
private def box11439_15_gram134_run0 : Option (Grid 12) := box11439_15_gram134_run0Rows.map Grid.ofRows
private theorem box11439_15_gram134_run0_eq : (box11439_15_gram132_right.bind (run row11439Orientation.signs 7 0x43a0432032a5a052a27676a5a753)) = box11439_15_gram134_run0 := by decide +kernel

private theorem box11439_15_gram134_run : box11439_15_gram132_right.bind (run row11439Orientation.signs 7 0x43a0432032a5a052a27676a5a753) = box11439_15_gram134_run0 :=
  box11439_15_gram134_run0_eq

def box11439_15_gram134 : Tree 12 := .close 7 0x43a0432032a5a052a27676a5a753
private theorem box11439_15_gram134_checked : box11439_15_gram134.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram132_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram134_run (by decide +kernel)

def box11439_15_gram132 : Tree 12 := .split 5 0xa043a052a073a753a243 3 5 (-51005040073991) box11439_15_gram133 box11439_15_gram134
private theorem box11439_15_gram132_checked : box11439_15_gram132.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram128_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram132_run box11439_15_gram132_left_eq box11439_15_gram132_right_eq box11439_15_gram133_checked box11439_15_gram134_checked

def box11439_15_gram128 : Tree 12 := .split 1 0x4250 3 10 (-97309804089542) box11439_15_gram129 box11439_15_gram132
private theorem box11439_15_gram128_checked : box11439_15_gram128.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram127_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram128_run box11439_15_gram128_left_eq box11439_15_gram128_right_eq box11439_15_gram129_checked box11439_15_gram132_checked

private def box11439_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram127_right.bind (run row11439Orientation.signs 7 0x5340431053a84053403143508530))).map Grid.toRows)
private def box11439_15_gram135_run0 : Option (Grid 12) := box11439_15_gram135_run0Rows.map Grid.ofRows
private theorem box11439_15_gram135_run0_eq : (box11439_15_gram127_right.bind (run row11439Orientation.signs 7 0x5340431053a84053403143508530)) = box11439_15_gram135_run0 := by decide +kernel

private theorem box11439_15_gram135_run : box11439_15_gram127_right.bind (run row11439Orientation.signs 7 0x5340431053a84053403143508530) = box11439_15_gram135_run0 :=
  box11439_15_gram135_run0_eq

def box11439_15_gram135 : Tree 12 := .close 7 0x5340431053a84053403143508530
private theorem box11439_15_gram135_checked : box11439_15_gram135.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram135_run (by decide +kernel)

def box11439_15_gram127 : Tree 12 := .split 2 0x32707053 0 5 (156013044080183) box11439_15_gram128 box11439_15_gram135
private theorem box11439_15_gram127_checked : box11439_15_gram127.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram125_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram127_run box11439_15_gram127_left_eq box11439_15_gram127_right_eq box11439_15_gram128_checked box11439_15_gram135_checked

def box11439_15_gram125 : Tree 12 := .split 6 0x403143104031431040314310 3 5 (-72133708194380) box11439_15_gram126 box11439_15_gram127
private theorem box11439_15_gram125_checked : box11439_15_gram125.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram125_run box11439_15_gram125_left_eq box11439_15_gram125_right_eq box11439_15_gram126_checked box11439_15_gram127_checked

private def box11439_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram124_right.bind (run row11439Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box11439_15_gram136_run0 : Option (Grid 12) := box11439_15_gram136_run0Rows.map Grid.ofRows
private theorem box11439_15_gram136_run0_eq : (box11439_15_gram124_right.bind (run row11439Orientation.signs 2 0x40314310)) = box11439_15_gram136_run0 := by decide +kernel

private theorem box11439_15_gram136_run : box11439_15_gram124_right.bind (run row11439Orientation.signs 2 0x40314310) = box11439_15_gram136_run0 :=
  box11439_15_gram136_run0_eq

private def box11439_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram136_run0 0 0 3 5 (-72133708194380) false).map Grid.toRows)
private def box11439_15_gram136_left : Option (Grid 12) := box11439_15_gram136_leftRows.map Grid.ofRows
private theorem box11439_15_gram136_left_eq : splitChild? row11439Orientation.signs box11439_15_gram136_run0 0 0 3 5 (-72133708194380) false = box11439_15_gram136_left := by decide +kernel

private def box11439_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram136_run0 0 0 3 5 (-72133708194380) true).map Grid.toRows)
private def box11439_15_gram136_right : Option (Grid 12) := box11439_15_gram136_rightRows.map Grid.ofRows
private theorem box11439_15_gram136_right_eq : splitChild? row11439Orientation.signs box11439_15_gram136_run0 0 0 3 5 (-72133708194380) true = box11439_15_gram136_right := by decide +kernel

private def box11439_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram136_left.bind (run row11439Orientation.signs 3 0x403143104053))).map Grid.toRows)
private def box11439_15_gram137_run0 : Option (Grid 12) := box11439_15_gram137_run0Rows.map Grid.ofRows
private theorem box11439_15_gram137_run0_eq : (box11439_15_gram136_left.bind (run row11439Orientation.signs 3 0x403143104053)) = box11439_15_gram137_run0 := by decide +kernel

private theorem box11439_15_gram137_run : box11439_15_gram136_left.bind (run row11439Orientation.signs 3 0x403143104053) = box11439_15_gram137_run0 :=
  box11439_15_gram137_run0_eq

def box11439_15_gram137 : Tree 12 := .close 3 0x403143104053
private theorem box11439_15_gram137_checked : box11439_15_gram137.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram136_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram137_run (by decide +kernel)

private def box11439_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram136_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_15_gram138_run0 : Option (Grid 12) := box11439_15_gram138_run0Rows.map Grid.ofRows
private theorem box11439_15_gram138_run0_eq : (box11439_15_gram136_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_15_gram138_run0 := by decide +kernel

private theorem box11439_15_gram138_run : box11439_15_gram136_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_15_gram138_run0 :=
  box11439_15_gram138_run0_eq

private def box11439_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram138_run0 0 0 0 5 (156013044080183) false).map Grid.toRows)
private def box11439_15_gram138_left : Option (Grid 12) := box11439_15_gram138_leftRows.map Grid.ofRows
private theorem box11439_15_gram138_left_eq : splitChild? row11439Orientation.signs box11439_15_gram138_run0 0 0 0 5 (156013044080183) false = box11439_15_gram138_left := by decide +kernel

private def box11439_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram138_run0 0 0 0 5 (156013044080183) true).map Grid.toRows)
private def box11439_15_gram138_right : Option (Grid 12) := box11439_15_gram138_rightRows.map Grid.ofRows
private theorem box11439_15_gram138_right_eq : splitChild? row11439Orientation.signs box11439_15_gram138_run0 0 0 0 5 (156013044080183) true = box11439_15_gram138_right := by decide +kernel

private def box11439_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram138_left.bind (run row11439Orientation.signs 11 0x432032a542a34253a24332412130432032a5a2434250))).map Grid.toRows)
private def box11439_15_gram139_run0 : Option (Grid 12) := box11439_15_gram139_run0Rows.map Grid.ofRows
private theorem box11439_15_gram139_run0_eq : (box11439_15_gram138_left.bind (run row11439Orientation.signs 11 0x432032a542a34253a24332412130432032a5a2434250)) = box11439_15_gram139_run0 := by decide +kernel

private theorem box11439_15_gram139_run : box11439_15_gram138_left.bind (run row11439Orientation.signs 11 0x432032a542a34253a24332412130432032a5a2434250) = box11439_15_gram139_run0 :=
  box11439_15_gram139_run0_eq

def box11439_15_gram139 : Tree 12 := .close 11 0x432032a542a34253a24332412130432032a5a2434250
private theorem box11439_15_gram139_checked : box11439_15_gram139.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram138_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram139_run (by decide +kernel)

private def box11439_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram138_right.bind (run row11439Orientation.signs 6 0x432032a5a243403143504250))).map Grid.toRows)
private def box11439_15_gram140_run0 : Option (Grid 12) := box11439_15_gram140_run0Rows.map Grid.ofRows
private theorem box11439_15_gram140_run0_eq : (box11439_15_gram138_right.bind (run row11439Orientation.signs 6 0x432032a5a243403143504250)) = box11439_15_gram140_run0 := by decide +kernel

private theorem box11439_15_gram140_run : box11439_15_gram138_right.bind (run row11439Orientation.signs 6 0x432032a5a243403143504250) = box11439_15_gram140_run0 :=
  box11439_15_gram140_run0_eq

def box11439_15_gram140 : Tree 12 := .close 6 0x432032a5a243403143504250
private theorem box11439_15_gram140_checked : box11439_15_gram140.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram138_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram140_run (by decide +kernel)

def box11439_15_gram138 : Tree 12 := .split 2 0x32707053 0 5 (156013044080183) box11439_15_gram139 box11439_15_gram140
private theorem box11439_15_gram138_checked : box11439_15_gram138.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram138_run box11439_15_gram138_left_eq box11439_15_gram138_right_eq box11439_15_gram139_checked box11439_15_gram140_checked

def box11439_15_gram136 : Tree 12 := .split 2 0x40314310 3 5 (-72133708194380) box11439_15_gram137 box11439_15_gram138
private theorem box11439_15_gram136_checked : box11439_15_gram136.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram124_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram136_run box11439_15_gram136_left_eq box11439_15_gram136_right_eq box11439_15_gram137_checked box11439_15_gram138_checked

def box11439_15_gram124 : Tree 12 := .split 5 0x40314310403143104053 3 10 (-74831993377562) box11439_15_gram125 box11439_15_gram136
private theorem box11439_15_gram124_checked : box11439_15_gram124.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram124_run box11439_15_gram124_left_eq box11439_15_gram124_right_eq box11439_15_gram125_checked box11439_15_gram136_checked

def box11439_15_gram86 : Tree 12 := .split 0 0x0 0 5 (113967486704656) box11439_15_gram87 box11439_15_gram124
private theorem box11439_15_gram86_checked : box11439_15_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram86_run box11439_15_gram86_left_eq box11439_15_gram86_right_eq box11439_15_gram87_checked box11439_15_gram124_checked

def box11439_15_gram84 : Tree 12 := .split 0 0x0 3 5 (-114391044435157) box11439_15_gram85 box11439_15_gram86
theorem box11439_15_gram84_checked : box11439_15_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram84_run box11439_15_gram84_left_eq box11439_15_gram84_right_eq box11439_15_gram85_checked box11439_15_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
