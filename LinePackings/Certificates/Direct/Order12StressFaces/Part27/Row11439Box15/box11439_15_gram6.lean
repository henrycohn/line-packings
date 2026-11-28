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
private def box11439_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram5_left.bind (run row11439Orientation.signs 2 0x85a34253))).map Grid.toRows)
private def box11439_15_gram6_run0 : Option (Grid 12) := box11439_15_gram6_run0Rows.map Grid.ofRows
private theorem box11439_15_gram6_run0_eq : (box11439_15_gram5_left.bind (run row11439Orientation.signs 2 0x85a34253)) = box11439_15_gram6_run0 := by decide +kernel

private theorem box11439_15_gram6_run : box11439_15_gram5_left.bind (run row11439Orientation.signs 2 0x85a34253) = box11439_15_gram6_run0 :=
  box11439_15_gram6_run0_eq

private def box11439_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram6_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box11439_15_gram6_left : Option (Grid 12) := box11439_15_gram6_leftRows.map Grid.ofRows
private theorem box11439_15_gram6_left_eq : splitChild? row11439Orientation.signs box11439_15_gram6_run0 0 0 0 5 (71921929329129) false = box11439_15_gram6_left := by decide +kernel

private def box11439_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram6_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box11439_15_gram6_right : Option (Grid 12) := box11439_15_gram6_rightRows.map Grid.ofRows
private theorem box11439_15_gram6_right_eq : splitChild? row11439Orientation.signs box11439_15_gram6_run0 0 0 0 5 (71921929329129) true = box11439_15_gram6_right := by decide +kernel

private def box11439_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram6_left.bind (run row11439Orientation.signs 22 0x5120a783a15287327032a2718231815021305120321021303210a18381508230213051203210213032102150))).map Grid.toRows)
private def box11439_15_gram7_run0 : Option (Grid 12) := box11439_15_gram7_run0Rows.map Grid.ofRows
private theorem box11439_15_gram7_run0_eq : (box11439_15_gram6_left.bind (run row11439Orientation.signs 22 0x5120a783a15287327032a2718231815021305120321021303210a18381508230213051203210213032102150)) = box11439_15_gram7_run0 := by decide +kernel

private theorem box11439_15_gram7_run : box11439_15_gram6_left.bind (run row11439Orientation.signs 22 0x5120a783a15287327032a2718231815021305120321021303210a18381508230213051203210213032102150) = box11439_15_gram7_run0 :=
  box11439_15_gram7_run0_eq

private def box11439_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram7_run0 0 0 3 10 (-187221046937460) false).map Grid.toRows)
private def box11439_15_gram7_left : Option (Grid 12) := box11439_15_gram7_leftRows.map Grid.ofRows
private theorem box11439_15_gram7_left_eq : splitChild? row11439Orientation.signs box11439_15_gram7_run0 0 0 3 10 (-187221046937460) false = box11439_15_gram7_left := by decide +kernel

private def box11439_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram7_run0 0 0 3 10 (-187221046937460) true).map Grid.toRows)
private def box11439_15_gram7_right : Option (Grid 12) := box11439_15_gram7_rightRows.map Grid.ofRows
private theorem box11439_15_gram7_right_eq : splitChild? row11439Orientation.signs box11439_15_gram7_run0 0 0 3 10 (-187221046937460) true = box11439_15_gram7_right := by decide +kernel

private def box11439_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram7_left.bind (run row11439Orientation.signs 32 0xa076a783873282312130321072a5215021303210a27672a5a78351838732823185a02150813021303210a276a7835183a083807387327032a071823185a021303210a783a1528732a0718231215071305183a0837083a07380738150a27676a5708587a385a3a783a183))).map Grid.toRows)
private def box11439_15_gram8_run0 : Option (Grid 12) := box11439_15_gram8_run0Rows.map Grid.ofRows
private theorem box11439_15_gram8_run0_eq : (box11439_15_gram7_left.bind (run row11439Orientation.signs 32 0xa076a783873282312130321072a5215021303210a27672a5a78351838732823185a02150813021303210a276a7835183a083807387327032a071823185a021303210a783a1528732a0718231215071305183a0837083a07380738150a27676a5708587a385a3a783a183)) = box11439_15_gram8_run0 := by decide +kernel

private def box11439_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram8_run0.bind (run row11439Orientation.signs 21 0xa076a783873282312130321072a5215021303210a27672a5a78351838732823185a02150813021303210))).map Grid.toRows)
private def box11439_15_gram8_run32 : Option (Grid 12) := box11439_15_gram8_run32Rows.map Grid.ofRows
private theorem box11439_15_gram8_run32_eq : (box11439_15_gram8_run0.bind (run row11439Orientation.signs 21 0xa076a783873282312130321072a5215021303210a27672a5a78351838732823185a02150813021303210)) = box11439_15_gram8_run32 := by decide +kernel

private theorem box11439_15_gram8_run : box11439_15_gram7_left.bind (run row11439Orientation.signs 53 0xa076a783873282312130321072a5215021303210a27672a5a78351838732823185a02150813021303210a276a7835183a083807387327032a071823185a021303210a783a1528732a0718231215071305183a0837083a07380738150a27676a5708587a385a3a783a183) = box11439_15_gram8_run32 :=
  run_from_eq row11439Orientation.signs 32 21 0xa076a783873282312130321072a5215021303210a27672a5a78351838732823185a02150813021303210a276a7835183a083807387327032a071823185a021303210a783a1528732a0718231215071305183a0837083a07380738150a27676a5708587a385a3a783a183 box11439_15_gram8_run0_eq (box11439_15_gram8_run32_eq)

def box11439_15_gram8 : Tree 12 := .close 53 0xa076a783873282312130321072a5215021303210a27672a5a78351838732823185a02150813021303210a276a7835183a083807387327032a071823185a021303210a783a1528732a0718231215071305183a0837083a07380738150a27676a5708587a385a3a783a183
private theorem box11439_15_gram8_checked : box11439_15_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram8_run (by decide +kernel)

private def box11439_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram7_right.bind (run row11439Orientation.signs 32 0x72312150723071302130321051a7508771a521a570a5a17587a3a78351838732a071a751823185a0713021305120321021a570a5a783518387327032a751a0518231a0312130532051203210a152a25121502130321021a55183a152a271815085a3a183a073))).map Grid.toRows)
private def box11439_15_gram9_run0 : Option (Grid 12) := box11439_15_gram9_run0Rows.map Grid.ofRows
private theorem box11439_15_gram9_run0_eq : (box11439_15_gram7_right.bind (run row11439Orientation.signs 32 0x72312150723071302130321051a7508771a521a570a5a17587a3a78351838732a071a751823185a0713021305120321021a570a5a783518387327032a751a0518231a0312130532051203210a152a25121502130321021a55183a152a271815085a3a183a073)) = box11439_15_gram9_run0 := by decide +kernel

private def box11439_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram9_run0.bind (run row11439Orientation.signs 19 0x72312150723071302130321051a7508771a521a570a5a17587a3a78351838732a071a7518231))).map Grid.toRows)
private def box11439_15_gram9_run32 : Option (Grid 12) := box11439_15_gram9_run32Rows.map Grid.ofRows
private theorem box11439_15_gram9_run32_eq : (box11439_15_gram9_run0.bind (run row11439Orientation.signs 19 0x72312150723071302130321051a7508771a521a570a5a17587a3a78351838732a071a7518231)) = box11439_15_gram9_run32 := by decide +kernel

private theorem box11439_15_gram9_run : box11439_15_gram7_right.bind (run row11439Orientation.signs 51 0x72312150723071302130321051a7508771a521a570a5a17587a3a78351838732a071a751823185a0713021305120321021a570a5a783518387327032a751a0518231a0312130532051203210a152a25121502130321021a55183a152a271815085a3a183a073) = box11439_15_gram9_run32 :=
  run_from_eq row11439Orientation.signs 32 19 0x72312150723071302130321051a7508771a521a570a5a17587a3a78351838732a071a751823185a0713021305120321021a570a5a783518387327032a751a0518231a0312130532051203210a152a25121502130321021a55183a152a271815085a3a183a073 box11439_15_gram9_run0_eq (box11439_15_gram9_run32_eq)

def box11439_15_gram9 : Tree 12 := .close 51 0x72312150723071302130321051a7508771a521a570a5a17587a3a78351838732a071a751823185a0713021305120321021a570a5a783518387327032a751a0518231a0312130532051203210a152a25121502130321021a55183a152a271815085a3a183a073
private theorem box11439_15_gram9_checked : box11439_15_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram9_run (by decide +kernel)

def box11439_15_gram7 : Tree 12 := .split 22 0x5120a783a15287327032a2718231815021305120321021303210a18381508230213051203210213032102150 3 10 (-187221046937460) box11439_15_gram8 box11439_15_gram9
private theorem box11439_15_gram7_checked : box11439_15_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram7_run box11439_15_gram7_left_eq box11439_15_gram7_right_eq box11439_15_gram8_checked box11439_15_gram9_checked

private theorem box11439_15_gram10_run : box11439_15_gram6_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram6_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram6_right

private def box11439_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram6_right 0 0 3 10 (-187221046937460) false).map Grid.toRows)
private def box11439_15_gram10_left : Option (Grid 12) := box11439_15_gram10_leftRows.map Grid.ofRows
private theorem box11439_15_gram10_left_eq : splitChild? row11439Orientation.signs box11439_15_gram6_right 0 0 3 10 (-187221046937460) false = box11439_15_gram10_left := by decide +kernel

private def box11439_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram6_right 0 0 3 10 (-187221046937460) true).map Grid.toRows)
private def box11439_15_gram10_right : Option (Grid 12) := box11439_15_gram10_rightRows.map Grid.ofRows
private theorem box11439_15_gram10_right_eq : splitChild? row11439Orientation.signs box11439_15_gram6_right 0 0 3 10 (-187221046937460) true = box11439_15_gram10_right := by decide +kernel

private def box11439_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram10_left.bind (run row11439Orientation.signs 3 0x708387a3a753))).map Grid.toRows)
private def box11439_15_gram11_run0 : Option (Grid 12) := box11439_15_gram11_run0Rows.map Grid.ofRows
private theorem box11439_15_gram11_run0_eq : (box11439_15_gram10_left.bind (run row11439Orientation.signs 3 0x708387a3a753)) = box11439_15_gram11_run0 := by decide +kernel

private theorem box11439_15_gram11_run : box11439_15_gram10_left.bind (run row11439Orientation.signs 3 0x708387a3a753) = box11439_15_gram11_run0 :=
  box11439_15_gram11_run0_eq

private def box11439_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram11_run0 0 0 3 5 (-93262376314769) false).map Grid.toRows)
private def box11439_15_gram11_left : Option (Grid 12) := box11439_15_gram11_leftRows.map Grid.ofRows
private theorem box11439_15_gram11_left_eq : splitChild? row11439Orientation.signs box11439_15_gram11_run0 0 0 3 5 (-93262376314769) false = box11439_15_gram11_left := by decide +kernel

private def box11439_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram11_run0 0 0 3 5 (-93262376314769) true).map Grid.toRows)
private def box11439_15_gram11_right : Option (Grid 12) := box11439_15_gram11_rightRows.map Grid.ofRows
private theorem box11439_15_gram11_right_eq : splitChild? row11439Orientation.signs box11439_15_gram11_run0 0 0 3 5 (-93262376314769) true = box11439_15_gram11_right := by decide +kernel

private def box11439_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram11_left.bind (run row11439Orientation.signs 3 0xa38585a38530))).map Grid.toRows)
private def box11439_15_gram12_run0 : Option (Grid 12) := box11439_15_gram12_run0Rows.map Grid.ofRows
private theorem box11439_15_gram12_run0_eq : (box11439_15_gram11_left.bind (run row11439Orientation.signs 3 0xa38585a38530)) = box11439_15_gram12_run0 := by decide +kernel

private theorem box11439_15_gram12_run : box11439_15_gram11_left.bind (run row11439Orientation.signs 3 0xa38585a38530) = box11439_15_gram12_run0 :=
  box11439_15_gram12_run0_eq

def box11439_15_gram12 : Tree 12 := .close 3 0xa38585a38530
private theorem box11439_15_gram12_checked : box11439_15_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram12_run (by decide +kernel)

private def box11439_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram11_right.bind (run row11439Orientation.signs 13 0x51838130213032a58053817082baba76a27676a585a3a7537053))).map Grid.toRows)
private def box11439_15_gram13_run0 : Option (Grid 12) := box11439_15_gram13_run0Rows.map Grid.ofRows
private theorem box11439_15_gram13_run0_eq : (box11439_15_gram11_right.bind (run row11439Orientation.signs 13 0x51838130213032a58053817082baba76a27676a585a3a7537053)) = box11439_15_gram13_run0 := by decide +kernel

private theorem box11439_15_gram13_run : box11439_15_gram11_right.bind (run row11439Orientation.signs 13 0x51838130213032a58053817082baba76a27676a585a3a7537053) = box11439_15_gram13_run0 :=
  box11439_15_gram13_run0_eq

private def box11439_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram13_run0 0 0 0 5 (92944708016892) false).map Grid.toRows)
private def box11439_15_gram13_left : Option (Grid 12) := box11439_15_gram13_leftRows.map Grid.ofRows
private theorem box11439_15_gram13_left_eq : splitChild? row11439Orientation.signs box11439_15_gram13_run0 0 0 0 5 (92944708016892) false = box11439_15_gram13_left := by decide +kernel

private def box11439_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram13_run0 0 0 0 5 (92944708016892) true).map Grid.toRows)
private def box11439_15_gram13_right : Option (Grid 12) := box11439_15_gram13_rightRows.map Grid.ofRows
private theorem box11439_15_gram13_right_eq : splitChild? row11439Orientation.signs box11439_15_gram13_run0 0 0 0 5 (92944708016892) true = box11439_15_gram13_right := by decide +kernel

private def box11439_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram13_left.bind (run row11439Orientation.signs 32 0xa076a7838732823121502130321072a5a7835183873285a0a27672a5a783a0838073a05287327032823121303210a276a7838732823121303210213032102150))).map Grid.toRows)
private def box11439_15_gram14_run0 : Option (Grid 12) := box11439_15_gram14_run0Rows.map Grid.ofRows
private theorem box11439_15_gram14_run0_eq : (box11439_15_gram13_left.bind (run row11439Orientation.signs 32 0xa076a7838732823121502130321072a5a7835183873285a0a27672a5a783a0838073a05287327032823121303210a276a7838732823121303210213032102150)) = box11439_15_gram14_run0 := by decide +kernel

private theorem box11439_15_gram14_run : box11439_15_gram13_left.bind (run row11439Orientation.signs 32 0xa076a7838732823121502130321072a5a7835183873285a0a27672a5a783a0838073a05287327032823121303210a276a7838732823121303210213032102150) = box11439_15_gram14_run0 :=
  box11439_15_gram14_run0_eq

def box11439_15_gram14 : Tree 12 := .close 32 0xa076a7838732823121502130321072a5a7835183873285a0a27672a5a783a0838073a05287327032823121303210a276a7838732823121303210213032102150
private theorem box11439_15_gram14_checked : box11439_15_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram14_run (by decide +kernel)

private def box11439_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram13_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_15_gram15_run0 : Option (Grid 12) := box11439_15_gram15_run0Rows.map Grid.ofRows
private theorem box11439_15_gram15_run0_eq : (box11439_15_gram13_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_15_gram15_run0 := by decide +kernel

private theorem box11439_15_gram15_run : box11439_15_gram13_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_15_gram15_run0 :=
  box11439_15_gram15_run0_eq

def box11439_15_gram15 : Tree 12 := .close 2 0xa3858530
private theorem box11439_15_gram15_checked : box11439_15_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram15_run (by decide +kernel)

def box11439_15_gram13 : Tree 12 := .split 13 0x51838130213032a58053817082baba76a27676a585a3a7537053 0 5 (92944708016892) box11439_15_gram14 box11439_15_gram15
private theorem box11439_15_gram13_checked : box11439_15_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram13_run box11439_15_gram13_left_eq box11439_15_gram13_right_eq box11439_15_gram14_checked box11439_15_gram15_checked

def box11439_15_gram11 : Tree 12 := .split 3 0x708387a3a753 3 5 (-93262376314769) box11439_15_gram12 box11439_15_gram13
private theorem box11439_15_gram11_checked : box11439_15_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram11_run box11439_15_gram11_left_eq box11439_15_gram11_right_eq box11439_15_gram12_checked box11439_15_gram13_checked

private def box11439_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram10_right.bind (run row11439Orientation.signs 3 0x708387a385a3))).map Grid.toRows)
private def box11439_15_gram16_run0 : Option (Grid 12) := box11439_15_gram16_run0Rows.map Grid.ofRows
private theorem box11439_15_gram16_run0_eq : (box11439_15_gram10_right.bind (run row11439Orientation.signs 3 0x708387a385a3)) = box11439_15_gram16_run0 := by decide +kernel

private theorem box11439_15_gram16_run : box11439_15_gram10_right.bind (run row11439Orientation.signs 3 0x708387a385a3) = box11439_15_gram16_run0 :=
  box11439_15_gram16_run0_eq

private def box11439_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram16_run0 0 0 3 5 (-93262376314769) false).map Grid.toRows)
private def box11439_15_gram16_left : Option (Grid 12) := box11439_15_gram16_leftRows.map Grid.ofRows
private theorem box11439_15_gram16_left_eq : splitChild? row11439Orientation.signs box11439_15_gram16_run0 0 0 3 5 (-93262376314769) false = box11439_15_gram16_left := by decide +kernel

private def box11439_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram16_run0 0 0 3 5 (-93262376314769) true).map Grid.toRows)
private def box11439_15_gram16_right : Option (Grid 12) := box11439_15_gram16_rightRows.map Grid.ofRows
private theorem box11439_15_gram16_right_eq : splitChild? row11439Orientation.signs box11439_15_gram16_run0 0 0 3 5 (-93262376314769) true = box11439_15_gram16_right := by decide +kernel

private def box11439_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram16_left.bind (run row11439Orientation.signs 7 0xa085a0835083a073a75380538530))).map Grid.toRows)
private def box11439_15_gram17_run0 : Option (Grid 12) := box11439_15_gram17_run0Rows.map Grid.ofRows
private theorem box11439_15_gram17_run0_eq : (box11439_15_gram16_left.bind (run row11439Orientation.signs 7 0xa085a0835083a073a75380538530)) = box11439_15_gram17_run0 := by decide +kernel

private theorem box11439_15_gram17_run : box11439_15_gram16_left.bind (run row11439Orientation.signs 7 0xa085a0835083a073a75380538530) = box11439_15_gram17_run0 :=
  box11439_15_gram17_run0_eq

def box11439_15_gram17 : Tree 12 := .close 7 0xa085a0835083a073a75380538530
private theorem box11439_15_gram17_checked : box11439_15_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram17_run (by decide +kernel)

private def box11439_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram16_right.bind (run row11439Orientation.signs 25 0x40a12150823061a3a183518363726072a0528130213072a570835083a0738753805332708150a27676a585a35183a7537053))).map Grid.toRows)
private def box11439_15_gram18_run0 : Option (Grid 12) := box11439_15_gram18_run0Rows.map Grid.ofRows
private theorem box11439_15_gram18_run0_eq : (box11439_15_gram16_right.bind (run row11439Orientation.signs 25 0x40a12150823061a3a183518363726072a0528130213072a570835083a0738753805332708150a27676a585a35183a7537053)) = box11439_15_gram18_run0 := by decide +kernel

private theorem box11439_15_gram18_run : box11439_15_gram16_right.bind (run row11439Orientation.signs 25 0x40a12150823061a3a183518363726072a0528130213072a570835083a0738753805332708150a27676a585a35183a7537053) = box11439_15_gram18_run0 :=
  box11439_15_gram18_run0_eq

private def box11439_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram18_run0 0 0 0 5 (90441203448413) false).map Grid.toRows)
private def box11439_15_gram18_left : Option (Grid 12) := box11439_15_gram18_leftRows.map Grid.ofRows
private theorem box11439_15_gram18_left_eq : splitChild? row11439Orientation.signs box11439_15_gram18_run0 0 0 0 5 (90441203448413) false = box11439_15_gram18_left := by decide +kernel

private def box11439_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram18_run0 0 0 0 5 (90441203448413) true).map Grid.toRows)
private def box11439_15_gram18_right : Option (Grid 12) := box11439_15_gram18_rightRows.map Grid.ofRows
private theorem box11439_15_gram18_right_eq : splitChild? row11439Orientation.signs box11439_15_gram18_run0 0 0 0 5 (90441203448413) true = box11439_15_gram18_right := by decide +kernel

private def box11439_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram18_left.bind (run row11439Orientation.signs 32 0x65326132603263a47453a1526432a071a2519041432142507032403143214250713021305120321040314321402142502130321063a480739143a15287327432643270328231403143214250213051203210a253403143214021928042502130321063a5905482314031432140214250213061203210b2766452a0524031432142502150213065203210))).map Grid.toRows)
private def box11439_15_gram19_run0 : Option (Grid 12) := box11439_15_gram19_run0Rows.map Grid.ofRows
private theorem box11439_15_gram19_run0_eq : (box11439_15_gram18_left.bind (run row11439Orientation.signs 32 0x65326132603263a47453a1526432a071a2519041432142507032403143214250713021305120321040314321402142502130321063a480739143a15287327432643270328231403143214250213051203210a253403143214021928042502130321063a5905482314031432140214250213061203210b2766452a0524031432142502150213065203210)) = box11439_15_gram19_run0 := by decide +kernel

private def box11439_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram19_run0.bind (run row11439Orientation.signs 32 0x65326132603263a47453a1526432a071a2519041432142507032403143214250713021305120321040314321402142502130321063a480739143a1528732743264327032823140314321))).map Grid.toRows)
private def box11439_15_gram19_run32 : Option (Grid 12) := box11439_15_gram19_run32Rows.map Grid.ofRows
private theorem box11439_15_gram19_run32_eq : (box11439_15_gram19_run0.bind (run row11439Orientation.signs 32 0x65326132603263a47453a1526432a071a2519041432142507032403143214250713021305120321040314321402142502130321063a480739143a1528732743264327032823140314321)) = box11439_15_gram19_run32 := by decide +kernel

private def box11439_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram19_run32.bind (run row11439Orientation.signs 5 0x65326132603263a47453))).map Grid.toRows)
private def box11439_15_gram19_run64 : Option (Grid 12) := box11439_15_gram19_run64Rows.map Grid.ofRows
private theorem box11439_15_gram19_run64_eq : (box11439_15_gram19_run32.bind (run row11439Orientation.signs 5 0x65326132603263a47453)) = box11439_15_gram19_run64 := by decide +kernel

private theorem box11439_15_gram19_run : box11439_15_gram18_left.bind (run row11439Orientation.signs 69 0x65326132603263a47453a1526432a071a2519041432142507032403143214250713021305120321040314321402142502130321063a480739143a15287327432643270328231403143214250213051203210a253403143214021928042502130321063a5905482314031432140214250213061203210b2766452a0524031432142502150213065203210) = box11439_15_gram19_run64 :=
  run_from_eq row11439Orientation.signs 32 37 0x65326132603263a47453a1526432a071a2519041432142507032403143214250713021305120321040314321402142502130321063a480739143a15287327432643270328231403143214250213051203210a253403143214021928042502130321063a5905482314031432140214250213061203210b2766452a0524031432142502150213065203210 box11439_15_gram19_run0_eq (run_from_eq row11439Orientation.signs 32 5 0x65326132603263a47453a1526432a071a2519041432142507032403143214250713021305120321040314321402142502130321063a480739143a1528732743264327032823140314321 box11439_15_gram19_run32_eq (box11439_15_gram19_run64_eq))

private def box11439_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram19_run64 0 0 3 10 (-175982141581470) false).map Grid.toRows)
private def box11439_15_gram19_left : Option (Grid 12) := box11439_15_gram19_leftRows.map Grid.ofRows
private theorem box11439_15_gram19_left_eq : splitChild? row11439Orientation.signs box11439_15_gram19_run64 0 0 3 10 (-175982141581470) false = box11439_15_gram19_left := by decide +kernel

private def box11439_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram19_run64 0 0 3 10 (-175982141581470) true).map Grid.toRows)
private def box11439_15_gram19_right : Option (Grid 12) := box11439_15_gram19_rightRows.map Grid.ofRows
private theorem box11439_15_gram19_right_eq : splitChild? row11439Orientation.signs box11439_15_gram19_run64 0 0 3 10 (-175982141581470) true = box11439_15_gram19_right := by decide +kernel

private def box11439_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram19_left.bind (run row11439Orientation.signs 32 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b13281326132703276a164a163a140a1a271a071a7618231432186a0713021304210321082a621a6ba76b376b27672a5a47587a361a3a0837083b263a163875380539243b372637261327032603276a163a140a1a071a761865093a860a872a5a975a47585a361a3a783a183a083b263a163a753b16265326132603263a195808650))).map Grid.toRows)
private def box11439_15_gram20_run0 : Option (Grid 12) := box11439_15_gram20_run0Rows.map Grid.ofRows
private theorem box11439_15_gram20_run0_eq : (box11439_15_gram19_left.bind (run row11439Orientation.signs 32 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b13281326132703276a164a163a140a1a271a071a7618231432186a0713021304210321082a621a6ba76b376b27672a5a47587a361a3a0837083b263a163875380539243b372637261327032603276a163a140a1a071a761865093a860a872a5a975a47585a361a3a783a183a083b263a163a753b16265326132603263a195808650)) = box11439_15_gram20_run0 := by decide +kernel

private def box11439_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram20_run0.bind (run row11439Orientation.signs 32 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b13281326132703276a164a163a140a1a271a071a7618231432186a0713021304210321082a621a6ba76b376b27672a5a47587a361a3a0837083b263a16387538053))).map Grid.toRows)
private def box11439_15_gram20_run32 : Option (Grid 12) := box11439_15_gram20_run32Rows.map Grid.ofRows
private theorem box11439_15_gram20_run32_eq : (box11439_15_gram20_run0.bind (run row11439Orientation.signs 32 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b13281326132703276a164a163a140a1a271a071a7618231432186a0713021304210321082a621a6ba76b376b27672a5a47587a361a3a0837083b263a16387538053)) = box11439_15_gram20_run32 := by decide +kernel

private def box11439_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram20_run32.bind (run row11439Orientation.signs 32 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b132))).map Grid.toRows)
private def box11439_15_gram20_run64 : Option (Grid 12) := box11439_15_gram20_run64Rows.map Grid.ofRows
private theorem box11439_15_gram20_run64_eq : (box11439_15_gram20_run32.bind (run row11439Orientation.signs 32 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b132)) = box11439_15_gram20_run64 := by decide +kernel

private def box11439_15_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram20_run64.bind (run row11439Orientation.signs 12 0x5064649365829382637293428532603263a142a140a19241))).map Grid.toRows)
private def box11439_15_gram20_run96 : Option (Grid 12) := box11439_15_gram20_run96Rows.map Grid.ofRows
private theorem box11439_15_gram20_run96_eq : (box11439_15_gram20_run64.bind (run row11439Orientation.signs 12 0x5064649365829382637293428532603263a142a140a19241)) = box11439_15_gram20_run96 := by decide +kernel

private theorem box11439_15_gram20_run : box11439_15_gram19_left.bind (run row11439Orientation.signs 108 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b13281326132703276a164a163a140a1a271a071a7618231432186a0713021304210321082a621a6ba76b376b27672a5a47587a361a3a0837083b263a163875380539243b372637261327032603276a163a140a1a071a761865093a860a872a5a975a47585a361a3a783a183a083b263a163a753b16265326132603263a195808650) = box11439_15_gram20_run96 :=
  run_from_eq row11439Orientation.signs 32 76 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b13281326132703276a164a163a140a1a271a071a7618231432186a0713021304210321082a621a6ba76b376b27672a5a47587a361a3a0837083b263a163875380539243b372637261327032603276a163a140a1a071a761865093a860a872a5a975a47585a361a3a783a183a083b263a163a753b16265326132603263a195808650 box11439_15_gram20_run0_eq (run_from_eq row11439Orientation.signs 32 44 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b13281326132703276a164a163a140a1a271a071a7618231432186a0713021304210321082a621a6ba76b376b27672a5a47587a361a3a0837083b263a16387538053 box11439_15_gram20_run32_eq (run_from_eq row11439Orientation.signs 32 12 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b132 box11439_15_gram20_run64_eq (box11439_15_gram20_run96_eq)))

def box11439_15_gram20 : Tree 12 := .close 108 0x5064649365829382637293428532603263a142a140a192418231432185a02180723021304210321092b691b682a621a6b27672a5a475b1a361a3a783a08370838073b263a16374539643b1a29382b372637287326432b13281326132703276a164a163a140a1a271a071a7618231432186a0713021304210321082a621a6ba76b376b27672a5a47587a361a3a0837083b263a163875380539243b372637261327032603276a163a140a1a071a761865093a860a872a5a975a47585a361a3a783a183a083b263a163a753b16265326132603263a195808650
private theorem box11439_15_gram20_checked : box11439_15_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram20_run (by decide +kernel)

private def box11439_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram19_right.bind (run row11439Orientation.signs 32 0x936464939382643263a142a1823143212130321092b682a6a4757453964392439382a1527432613263a142a1a761a251432186a021507130421082a661a351837083b263875392436372a15261327032603263a140a1a251a051865093a860a872a5a975a47585a361a3a183a753a05395808650))).map Grid.toRows)
private def box11439_15_gram21_run0 : Option (Grid 12) := box11439_15_gram21_run0Rows.map Grid.ofRows
private theorem box11439_15_gram21_run0_eq : (box11439_15_gram19_right.bind (run row11439Orientation.signs 32 0x936464939382643263a142a1823143212130321092b682a6a4757453964392439382a1527432613263a142a1a761a251432186a021507130421082a661a351837083b263875392436372a15261327032603263a140a1a251a051865093a860a872a5a975a47585a361a3a183a753a05395808650)) = box11439_15_gram21_run0 := by decide +kernel

private def box11439_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram21_run0.bind (run row11439Orientation.signs 26 0x936464939382643263a142a1823143212130321092b682a6a4757453964392439382a1527432613263a142a1a761a251432186a0))).map Grid.toRows)
private def box11439_15_gram21_run32 : Option (Grid 12) := box11439_15_gram21_run32Rows.map Grid.ofRows
private theorem box11439_15_gram21_run32_eq : (box11439_15_gram21_run0.bind (run row11439Orientation.signs 26 0x936464939382643263a142a1823143212130321092b682a6a4757453964392439382a1527432613263a142a1a761a251432186a0)) = box11439_15_gram21_run32 := by decide +kernel

private theorem box11439_15_gram21_run : box11439_15_gram19_right.bind (run row11439Orientation.signs 58 0x936464939382643263a142a1823143212130321092b682a6a4757453964392439382a1527432613263a142a1a761a251432186a021507130421082a661a351837083b263875392436372a15261327032603263a140a1a251a051865093a860a872a5a975a47585a361a3a183a753a05395808650) = box11439_15_gram21_run32 :=
  run_from_eq row11439Orientation.signs 32 26 0x936464939382643263a142a1823143212130321092b682a6a4757453964392439382a1527432613263a142a1a761a251432186a021507130421082a661a351837083b263875392436372a15261327032603263a140a1a251a051865093a860a872a5a975a47585a361a3a183a753a05395808650 box11439_15_gram21_run0_eq (box11439_15_gram21_run32_eq)

def box11439_15_gram21 : Tree 12 := .close 58 0x936464939382643263a142a1823143212130321092b682a6a4757453964392439382a1527432613263a142a1a761a251432186a021507130421082a661a351837083b263875392436372a15261327032603263a140a1a251a051865093a860a872a5a975a47585a361a3a183a753a05395808650
private theorem box11439_15_gram21_checked : box11439_15_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram21_run (by decide +kernel)

def box11439_15_gram19 : Tree 12 := .split 69 0x65326132603263a47453a1526432a071a2519041432142507032403143214250713021305120321040314321402142502130321063a480739143a15287327432643270328231403143214250213051203210a253403143214021928042502130321063a5905482314031432140214250213061203210b2766452a0524031432142502150213065203210 3 10 (-175982141581470) box11439_15_gram20 box11439_15_gram21
private theorem box11439_15_gram19_checked : box11439_15_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram19_run box11439_15_gram19_left_eq box11439_15_gram19_right_eq box11439_15_gram20_checked box11439_15_gram21_checked

private def box11439_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram18_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_15_gram22_run0 : Option (Grid 12) := box11439_15_gram22_run0Rows.map Grid.ofRows
private theorem box11439_15_gram22_run0_eq : (box11439_15_gram18_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_15_gram22_run0 := by decide +kernel

private theorem box11439_15_gram22_run : box11439_15_gram18_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_15_gram22_run0 :=
  box11439_15_gram22_run0_eq

def box11439_15_gram22 : Tree 12 := .close 2 0xa3858530
private theorem box11439_15_gram22_checked : box11439_15_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram22_run (by decide +kernel)

def box11439_15_gram18 : Tree 12 := .split 25 0x40a12150823061a3a183518363726072a0528130213072a570835083a0738753805332708150a27676a585a35183a7537053 0 5 (90441203448413) box11439_15_gram19 box11439_15_gram22
private theorem box11439_15_gram18_checked : box11439_15_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram18_run box11439_15_gram18_left_eq box11439_15_gram18_right_eq box11439_15_gram19_checked box11439_15_gram22_checked

def box11439_15_gram16 : Tree 12 := .split 3 0x708387a385a3 3 5 (-93262376314769) box11439_15_gram17 box11439_15_gram18
private theorem box11439_15_gram16_checked : box11439_15_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram16_run box11439_15_gram16_left_eq box11439_15_gram16_right_eq box11439_15_gram17_checked box11439_15_gram18_checked

def box11439_15_gram10 : Tree 12 := .split 0 0x0 3 10 (-187221046937460) box11439_15_gram11 box11439_15_gram16
private theorem box11439_15_gram10_checked : box11439_15_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram10_run box11439_15_gram10_left_eq box11439_15_gram10_right_eq box11439_15_gram11_checked box11439_15_gram16_checked

def box11439_15_gram6 : Tree 12 := .split 2 0x85a34253 0 5 (71921929329129) box11439_15_gram7 box11439_15_gram10
theorem box11439_15_gram6_checked : box11439_15_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram6_run box11439_15_gram6_left_eq box11439_15_gram6_right_eq box11439_15_gram7_checked box11439_15_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
