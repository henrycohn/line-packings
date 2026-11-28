module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02.Bounds

/-! # Gram checks for row 11439 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_2_gram2_run : box11439_2_gram1_left.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram1_left :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram1_left

private def box11439_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram1_left 0 0 3 5 (-103993731781297) false).map Grid.toRows)
private def box11439_2_gram2_left : Option (Grid 12) := box11439_2_gram2_leftRows.map Grid.ofRows
private theorem box11439_2_gram2_left_eq : splitChild? row11439Orientation.signs box11439_2_gram1_left 0 0 3 5 (-103993731781297) false = box11439_2_gram2_left := by decide +kernel

private def box11439_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram1_left 0 0 3 5 (-103993731781297) true).map Grid.toRows)
private def box11439_2_gram2_right : Option (Grid 12) := box11439_2_gram2_rightRows.map Grid.ofRows
private theorem box11439_2_gram2_right_eq : splitChild? row11439Orientation.signs box11439_2_gram1_left 0 0 3 5 (-103993731781297) true = box11439_2_gram2_right := by decide +kernel

private def box11439_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram2_left.bind (run row11439Orientation.signs 1 0x4253))).map Grid.toRows)
private def box11439_2_gram3_run0 : Option (Grid 12) := box11439_2_gram3_run0Rows.map Grid.ofRows
private theorem box11439_2_gram3_run0_eq : (box11439_2_gram2_left.bind (run row11439Orientation.signs 1 0x4253)) = box11439_2_gram3_run0 := by decide +kernel

private theorem box11439_2_gram3_run : box11439_2_gram2_left.bind (run row11439Orientation.signs 1 0x4253) = box11439_2_gram3_run0 :=
  box11439_2_gram3_run0_eq

private def box11439_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram3_run0 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box11439_2_gram3_left : Option (Grid 12) := box11439_2_gram3_leftRows.map Grid.ofRows
private theorem box11439_2_gram3_left_eq : splitChild? row11439Orientation.signs box11439_2_gram3_run0 0 0 0 5 (63039195157742) false = box11439_2_gram3_left := by decide +kernel

private def box11439_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram3_run0 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box11439_2_gram3_right : Option (Grid 12) := box11439_2_gram3_rightRows.map Grid.ofRows
private theorem box11439_2_gram3_right_eq : splitChild? row11439Orientation.signs box11439_2_gram3_run0 0 0 0 5 (63039195157742) true = box11439_2_gram3_right := by decide +kernel

private def box11439_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram3_left.bind (run row11439Orientation.signs 14 0xa1838150512021303210a15421305120321082302130321021505310))).map Grid.toRows)
private def box11439_2_gram4_run0 : Option (Grid 12) := box11439_2_gram4_run0Rows.map Grid.ofRows
private theorem box11439_2_gram4_run0_eq : (box11439_2_gram3_left.bind (run row11439Orientation.signs 14 0xa1838150512021303210a15421305120321082302130321021505310)) = box11439_2_gram4_run0 := by decide +kernel

private theorem box11439_2_gram4_run : box11439_2_gram3_left.bind (run row11439Orientation.signs 14 0xa1838150512021303210a15421305120321082302130321021505310) = box11439_2_gram4_run0 :=
  box11439_2_gram4_run0_eq

private def box11439_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram4_run0 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box11439_2_gram4_left : Option (Grid 12) := box11439_2_gram4_leftRows.map Grid.ofRows
private theorem box11439_2_gram4_left_eq : splitChild? row11439Orientation.signs box11439_2_gram4_run0 0 0 3 10 (-157610525625456) false = box11439_2_gram4_left := by decide +kernel

private def box11439_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram4_run0 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box11439_2_gram4_right : Option (Grid 12) := box11439_2_gram4_rightRows.map Grid.ofRows
private theorem box11439_2_gram4_right_eq : splitChild? row11439Orientation.signs box11439_2_gram4_run0 0 0 3 10 (-157610525625456) true = box11439_2_gram4_right := by decide +kernel

private def box11439_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram4_left.bind (run row11439Orientation.signs 3 0xa183815085a3))).map Grid.toRows)
private def box11439_2_gram5_run0 : Option (Grid 12) := box11439_2_gram5_run0Rows.map Grid.ofRows
private theorem box11439_2_gram5_run0_eq : (box11439_2_gram4_left.bind (run row11439Orientation.signs 3 0xa183815085a3)) = box11439_2_gram5_run0 := by decide +kernel

private theorem box11439_2_gram5_run : box11439_2_gram4_left.bind (run row11439Orientation.signs 3 0xa183815085a3) = box11439_2_gram5_run0 :=
  box11439_2_gram5_run0_eq

private def box11439_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram5_run0 0 0 3 5 (-140793578988716) false).map Grid.toRows)
private def box11439_2_gram5_left : Option (Grid 12) := box11439_2_gram5_leftRows.map Grid.ofRows
private theorem box11439_2_gram5_left_eq : splitChild? row11439Orientation.signs box11439_2_gram5_run0 0 0 3 5 (-140793578988716) false = box11439_2_gram5_left := by decide +kernel

private def box11439_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram5_run0 0 0 3 5 (-140793578988716) true).map Grid.toRows)
private def box11439_2_gram5_right : Option (Grid 12) := box11439_2_gram5_rightRows.map Grid.ofRows
private theorem box11439_2_gram5_right_eq : splitChild? row11439Orientation.signs box11439_2_gram5_run0 0 0 3 5 (-140793578988716) true = box11439_2_gram5_right := by decide +kernel

private def box11439_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram5_left.bind (run row11439Orientation.signs 10 0x538787a585a3a783875387328231815085305130))).map Grid.toRows)
private def box11439_2_gram6_run0 : Option (Grid 12) := box11439_2_gram6_run0Rows.map Grid.ofRows
private theorem box11439_2_gram6_run0_eq : (box11439_2_gram5_left.bind (run row11439Orientation.signs 10 0x538787a585a3a783875387328231815085305130)) = box11439_2_gram6_run0 := by decide +kernel

private theorem box11439_2_gram6_run : box11439_2_gram5_left.bind (run row11439Orientation.signs 10 0x538787a585a3a783875387328231815085305130) = box11439_2_gram6_run0 :=
  box11439_2_gram6_run0_eq

def box11439_2_gram6 : Tree 12 := .close 10 0x538787a585a3a783875387328231815085305130
private theorem box11439_2_gram6_checked : box11439_2_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram6_run (by decide +kernel)

private def box11439_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram5_right.bind (run row11439Orientation.signs 32 0x82a58532823185a021303210218782a572a5a783a08380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a072a5a783a083807387538732853270328271a071813072a5a783a07380738753a1528732853270328271a783a183708387538732a2718231815085a3a753))).map Grid.toRows)
private def box11439_2_gram7_run0 : Option (Grid 12) := box11439_2_gram7_run0Rows.map Grid.ofRows
private theorem box11439_2_gram7_run0_eq : (box11439_2_gram5_right.bind (run row11439Orientation.signs 32 0x82a58532823185a021303210218782a572a5a783a08380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a072a5a783a083807387538732853270328271a071813072a5a783a07380738753a1528732853270328271a783a183708387538732a2718231815085a3a753)) = box11439_2_gram7_run0 := by decide +kernel

private def box11439_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram7_run0.bind (run row11439Orientation.signs 32 0x82a58532823185a021303210218782a572a5a783a08380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a071))).map Grid.toRows)
private def box11439_2_gram7_run32 : Option (Grid 12) := box11439_2_gram7_run32Rows.map Grid.ofRows
private theorem box11439_2_gram7_run32_eq : (box11439_2_gram7_run0.bind (run row11439Orientation.signs 32 0x82a58532823185a021303210218782a572a5a783a08380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a071)) = box11439_2_gram7_run32 := by decide +kernel

private theorem box11439_2_gram7_run : box11439_2_gram5_right.bind (run row11439Orientation.signs 64 0x82a58532823185a021303210218782a572a5a783a08380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a072a5a783a083807387538732853270328271a071813072a5a783a07380738753a1528732853270328271a783a183708387538732a2718231815085a3a753) = box11439_2_gram7_run32 :=
  run_from_eq row11439Orientation.signs 32 32 0x82a58532823185a021303210218782a572a5a783a08380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a072a5a783a083807387538732853270328271a071813072a5a783a07380738753a1528732853270328271a783a183708387538732a2718231815085a3a753 box11439_2_gram7_run0_eq (box11439_2_gram7_run32_eq)

def box11439_2_gram7 : Tree 12 := .close 64 0x82a58532823185a021303210218782a572a5a783a08380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a072a5a783a083807387538732853270328271a071813072a5a783a07380738753a1528732853270328271a783a183708387538732a2718231815085a3a753
private theorem box11439_2_gram7_checked : box11439_2_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram7_run (by decide +kernel)

def box11439_2_gram5 : Tree 12 := .split 3 0xa183815085a3 3 5 (-140793578988716) box11439_2_gram6 box11439_2_gram7
private theorem box11439_2_gram5_checked : box11439_2_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram5_run box11439_2_gram5_left_eq box11439_2_gram5_right_eq box11439_2_gram6_checked box11439_2_gram7_checked

private def box11439_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram4_right.bind (run row11439Orientation.signs 28 0xa183a152a271a751a72121305120321081a772a5a375a152a271a751a7212130321021a5a183a152a271815087a385a3a183a753a152a271))).map Grid.toRows)
private def box11439_2_gram8_run0 : Option (Grid 12) := box11439_2_gram8_run0Rows.map Grid.ofRows
private theorem box11439_2_gram8_run0_eq : (box11439_2_gram4_right.bind (run row11439Orientation.signs 28 0xa183a152a271a751a72121305120321081a772a5a375a152a271a751a7212130321021a5a183a152a271815087a385a3a183a753a152a271)) = box11439_2_gram8_run0 := by decide +kernel

private theorem box11439_2_gram8_run : box11439_2_gram4_right.bind (run row11439Orientation.signs 28 0xa183a152a271a751a72121305120321081a772a5a375a152a271a751a7212130321021a5a183a152a271815087a385a3a183a753a152a271) = box11439_2_gram8_run0 :=
  box11439_2_gram8_run0_eq

def box11439_2_gram8 : Tree 12 := .close 28 0xa183a152a271a751a72121305120321081a772a5a375a152a271a751a7212130321021a5a183a152a271815087a385a3a183a753a152a271
private theorem box11439_2_gram8_checked : box11439_2_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram8_run (by decide +kernel)

def box11439_2_gram4 : Tree 12 := .split 14 0xa1838150512021303210a15421305120321082302130321021505310 3 10 (-157610525625456) box11439_2_gram5 box11439_2_gram8
private theorem box11439_2_gram4_checked : box11439_2_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram4_run box11439_2_gram4_left_eq box11439_2_gram4_right_eq box11439_2_gram5_checked box11439_2_gram8_checked

private def box11439_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram3_right.bind (run row11439Orientation.signs 25 0x8172213082a5a243425082403240431040318450425082304310403132404310403142504310875340534031435085305310))).map Grid.toRows)
private def box11439_2_gram9_run0 : Option (Grid 12) := box11439_2_gram9_run0Rows.map Grid.ofRows
private theorem box11439_2_gram9_run0_eq : (box11439_2_gram3_right.bind (run row11439Orientation.signs 25 0x8172213082a5a243425082403240431040318450425082304310403132404310403142504310875340534031435085305310)) = box11439_2_gram9_run0 := by decide +kernel

private theorem box11439_2_gram9_run : box11439_2_gram3_right.bind (run row11439Orientation.signs 25 0x8172213082a5a243425082403240431040318450425082304310403132404310403142504310875340534031435085305310) = box11439_2_gram9_run0 :=
  box11439_2_gram9_run0_eq

private def box11439_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram9_run0 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box11439_2_gram9_left : Option (Grid 12) := box11439_2_gram9_leftRows.map Grid.ofRows
private theorem box11439_2_gram9_left_eq : splitChild? row11439Orientation.signs box11439_2_gram9_run0 0 0 3 10 (-157610525625456) false = box11439_2_gram9_left := by decide +kernel

private def box11439_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram9_run0 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box11439_2_gram9_right : Option (Grid 12) := box11439_2_gram9_rightRows.map Grid.ofRows
private theorem box11439_2_gram9_right_eq : splitChild? row11439Orientation.signs box11439_2_gram9_run0 0 0 3 10 (-157610525625456) true = box11439_2_gram9_right := by decide +kernel

private def box11439_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram9_left.bind (run row11439Orientation.signs 2 0x513053a8))).map Grid.toRows)
private def box11439_2_gram10_run0 : Option (Grid 12) := box11439_2_gram10_run0Rows.map Grid.ofRows
private theorem box11439_2_gram10_run0_eq : (box11439_2_gram9_left.bind (run row11439Orientation.signs 2 0x513053a8)) = box11439_2_gram10_run0 := by decide +kernel

private theorem box11439_2_gram10_run : box11439_2_gram9_left.bind (run row11439Orientation.signs 2 0x513053a8) = box11439_2_gram10_run0 :=
  box11439_2_gram10_run0_eq

def box11439_2_gram10 : Tree 12 := .close 2 0x513053a8
private theorem box11439_2_gram10_checked : box11439_2_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram10_run (by decide +kernel)

private def box11439_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram9_right.bind (run row11439Orientation.signs 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243823132402140))).map Grid.toRows)
private def box11439_2_gram11_run0 : Option (Grid 12) := box11439_2_gram11_run0Rows.map Grid.ofRows
private theorem box11439_2_gram11_run0_eq : (box11439_2_gram9_right.bind (run row11439Orientation.signs 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243823132402140)) = box11439_2_gram11_run0 := by decide +kernel

private theorem box11439_2_gram11_run : box11439_2_gram9_right.bind (run row11439Orientation.signs 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243823132402140) = box11439_2_gram11_run0 :=
  box11439_2_gram11_run0_eq

def box11439_2_gram11 : Tree 12 := .close 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243823132402140
private theorem box11439_2_gram11_checked : box11439_2_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram11_run (by decide +kernel)

def box11439_2_gram9 : Tree 12 := .split 25 0x8172213082a5a243425082403240431040318450425082304310403132404310403142504310875340534031435085305310 3 10 (-157610525625456) box11439_2_gram10 box11439_2_gram11
private theorem box11439_2_gram9_checked : box11439_2_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram9_run box11439_2_gram9_left_eq box11439_2_gram9_right_eq box11439_2_gram10_checked box11439_2_gram11_checked

def box11439_2_gram3 : Tree 12 := .split 1 0x4253 0 5 (63039195157742) box11439_2_gram4 box11439_2_gram9
private theorem box11439_2_gram3_checked : box11439_2_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram3_run box11439_2_gram3_left_eq box11439_2_gram3_right_eq box11439_2_gram4_checked box11439_2_gram9_checked

private theorem box11439_2_gram12_run : box11439_2_gram2_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram2_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram2_right

private def box11439_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram2_right 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box11439_2_gram12_left : Option (Grid 12) := box11439_2_gram12_leftRows.map Grid.ofRows
private theorem box11439_2_gram12_left_eq : splitChild? row11439Orientation.signs box11439_2_gram2_right 0 0 0 5 (63039195157742) false = box11439_2_gram12_left := by decide +kernel

private def box11439_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram2_right 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box11439_2_gram12_right : Option (Grid 12) := box11439_2_gram12_rightRows.map Grid.ofRows
private theorem box11439_2_gram12_right_eq : splitChild? row11439Orientation.signs box11439_2_gram2_right 0 0 0 5 (63039195157742) true = box11439_2_gram12_right := by decide +kernel

private def box11439_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram12_left.bind (run row11439Orientation.signs 32 0x80a585a3a043a342a04285324351425140518231432150218150215051302130512053104310321085a38273a0735073a753705370327051405121305320512032102130321021505130))).map Grid.toRows)
private def box11439_2_gram13_run0 : Option (Grid 12) := box11439_2_gram13_run0Rows.map Grid.ofRows
private theorem box11439_2_gram13_run0_eq : (box11439_2_gram12_left.bind (run row11439Orientation.signs 32 0x80a585a3a043a342a04285324351425140518231432150218150215051302130512053104310321085a38273a0735073a753705370327051405121305320512032102130321021505130)) = box11439_2_gram13_run0 := by decide +kernel

private def box11439_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram13_run0.bind (run row11439Orientation.signs 5 0x80a585a3a043a342a042))).map Grid.toRows)
private def box11439_2_gram13_run32 : Option (Grid 12) := box11439_2_gram13_run32Rows.map Grid.ofRows
private theorem box11439_2_gram13_run32_eq : (box11439_2_gram13_run0.bind (run row11439Orientation.signs 5 0x80a585a3a043a342a042)) = box11439_2_gram13_run32 := by decide +kernel

private theorem box11439_2_gram13_run : box11439_2_gram12_left.bind (run row11439Orientation.signs 37 0x80a585a3a043a342a04285324351425140518231432150218150215051302130512053104310321085a38273a0735073a753705370327051405121305320512032102130321021505130) = box11439_2_gram13_run32 :=
  run_from_eq row11439Orientation.signs 32 5 0x80a585a3a043a342a04285324351425140518231432150218150215051302130512053104310321085a38273a0735073a753705370327051405121305320512032102130321021505130 box11439_2_gram13_run0_eq (box11439_2_gram13_run32_eq)

def box11439_2_gram13 : Tree 12 := .close 37 0x80a585a3a043a342a04285324351425140518231432150218150215051302130512053104310321085a38273a0735073a753705370327051405121305320512032102130321021505130
private theorem box11439_2_gram13_checked : box11439_2_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram13_run (by decide +kernel)

private theorem box11439_2_gram14_run : box11439_2_gram12_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram12_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram12_right

private def box11439_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram12_right 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box11439_2_gram14_left : Option (Grid 12) := box11439_2_gram14_leftRows.map Grid.ofRows
private theorem box11439_2_gram14_left_eq : splitChild? row11439Orientation.signs box11439_2_gram12_right 0 0 3 10 (-157610525625456) false = box11439_2_gram14_left := by decide +kernel

private def box11439_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram12_right 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box11439_2_gram14_right : Option (Grid 12) := box11439_2_gram14_rightRows.map Grid.ofRows
private theorem box11439_2_gram14_right_eq : splitChild? row11439Orientation.signs box11439_2_gram12_right 0 0 3 10 (-157610525625456) true = box11439_2_gram14_right := by decide +kernel

private def box11439_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753))).map Grid.toRows)
private def box11439_2_gram15_run0 : Option (Grid 12) := box11439_2_gram15_run0Rows.map Grid.ofRows
private theorem box11439_2_gram15_run0_eq : (box11439_2_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753)) = box11439_2_gram15_run0 := by decide +kernel

private theorem box11439_2_gram15_run : box11439_2_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753) = box11439_2_gram15_run0 :=
  box11439_2_gram15_run0_eq

private def box11439_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram15_run0 0 0 3 5 (-59873630852592) false).map Grid.toRows)
private def box11439_2_gram15_left : Option (Grid 12) := box11439_2_gram15_leftRows.map Grid.ofRows
private theorem box11439_2_gram15_left_eq : splitChild? row11439Orientation.signs box11439_2_gram15_run0 0 0 3 5 (-59873630852592) false = box11439_2_gram15_left := by decide +kernel

private def box11439_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram15_run0 0 0 3 5 (-59873630852592) true).map Grid.toRows)
private def box11439_2_gram15_right : Option (Grid 12) := box11439_2_gram15_rightRows.map Grid.ofRows
private theorem box11439_2_gram15_right_eq : splitChild? row11439Orientation.signs box11439_2_gram15_run0 0 0 3 5 (-59873630852592) true = box11439_2_gram15_right := by decide +kernel

private def box11439_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253))).map Grid.toRows)
private def box11439_2_gram16_run0 : Option (Grid 12) := box11439_2_gram16_run0Rows.map Grid.ofRows
private theorem box11439_2_gram16_run0_eq : (box11439_2_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253)) = box11439_2_gram16_run0 := by decide +kernel

private theorem box11439_2_gram16_run : box11439_2_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253) = box11439_2_gram16_run0 :=
  box11439_2_gram16_run0_eq

private def box11439_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram16_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box11439_2_gram16_left : Option (Grid 12) := box11439_2_gram16_leftRows.map Grid.ofRows
private theorem box11439_2_gram16_left_eq : splitChild? row11439Orientation.signs box11439_2_gram16_run0 0 0 0 5 (86682027774670) false = box11439_2_gram16_left := by decide +kernel

private def box11439_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram16_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box11439_2_gram16_right : Option (Grid 12) := box11439_2_gram16_rightRows.map Grid.ofRows
private theorem box11439_2_gram16_right_eq : splitChild? row11439Orientation.signs box11439_2_gram16_run0 0 0 0 5 (86682027774670) true = box11439_2_gram16_right := by decide +kernel

private def box11439_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram16_left.bind (run row11439Orientation.signs 11 0xa1835120815021305120321082302130321021505130))).map Grid.toRows)
private def box11439_2_gram17_run0 : Option (Grid 12) := box11439_2_gram17_run0Rows.map Grid.ofRows
private theorem box11439_2_gram17_run0_eq : (box11439_2_gram16_left.bind (run row11439Orientation.signs 11 0xa1835120815021305120321082302130321021505130)) = box11439_2_gram17_run0 := by decide +kernel

private theorem box11439_2_gram17_run : box11439_2_gram16_left.bind (run row11439Orientation.signs 11 0xa1835120815021305120321082302130321021505130) = box11439_2_gram17_run0 :=
  box11439_2_gram17_run0_eq

private def box11439_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram17_run0 0 0 3 10 (-181253358242384) false).map Grid.toRows)
private def box11439_2_gram17_left : Option (Grid 12) := box11439_2_gram17_leftRows.map Grid.ofRows
private theorem box11439_2_gram17_left_eq : splitChild? row11439Orientation.signs box11439_2_gram17_run0 0 0 3 10 (-181253358242384) false = box11439_2_gram17_left := by decide +kernel

private def box11439_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram17_run0 0 0 3 10 (-181253358242384) true).map Grid.toRows)
private def box11439_2_gram17_right : Option (Grid 12) := box11439_2_gram17_rightRows.map Grid.ofRows
private theorem box11439_2_gram17_right_eq : splitChild? row11439Orientation.signs box11439_2_gram17_run0 0 0 3 10 (-181253358242384) true = box11439_2_gram17_right := by decide +kernel

private def box11439_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram17_left.bind (run row11439Orientation.signs 25 0x71327032425021303210a783873240a1823121303210a183a0736072215051837083817282a5708587a385a3a753a052a271))).map Grid.toRows)
private def box11439_2_gram18_run0 : Option (Grid 12) := box11439_2_gram18_run0Rows.map Grid.ofRows
private theorem box11439_2_gram18_run0_eq : (box11439_2_gram17_left.bind (run row11439Orientation.signs 25 0x71327032425021303210a783873240a1823121303210a183a0736072215051837083817282a5708587a385a3a753a052a271)) = box11439_2_gram18_run0 := by decide +kernel

private theorem box11439_2_gram18_run : box11439_2_gram17_left.bind (run row11439Orientation.signs 25 0x71327032425021303210a783873240a1823121303210a183a0736072215051837083817282a5708587a385a3a753a052a271) = box11439_2_gram18_run0 :=
  box11439_2_gram18_run0_eq

private def box11439_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram18_run0 0 0 3 5 (-81933681316945) false).map Grid.toRows)
private def box11439_2_gram18_left : Option (Grid 12) := box11439_2_gram18_leftRows.map Grid.ofRows
private theorem box11439_2_gram18_left_eq : splitChild? row11439Orientation.signs box11439_2_gram18_run0 0 0 3 5 (-81933681316945) false = box11439_2_gram18_left := by decide +kernel

private def box11439_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram18_run0 0 0 3 5 (-81933681316945) true).map Grid.toRows)
private def box11439_2_gram18_right : Option (Grid 12) := box11439_2_gram18_rightRows.map Grid.ofRows
private theorem box11439_2_gram18_right_eq : splitChild? row11439Orientation.signs box11439_2_gram18_run0 0 0 3 5 (-81933681316945) true = box11439_2_gram18_right := by decide +kernel

private def box11439_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram18_left.bind (run row11439Orientation.signs 6 0x8530852053a882a585a38530))).map Grid.toRows)
private def box11439_2_gram19_run0 : Option (Grid 12) := box11439_2_gram19_run0Rows.map Grid.ofRows
private theorem box11439_2_gram19_run0_eq : (box11439_2_gram18_left.bind (run row11439Orientation.signs 6 0x8530852053a882a585a38530)) = box11439_2_gram19_run0 := by decide +kernel

private theorem box11439_2_gram19_run : box11439_2_gram18_left.bind (run row11439Orientation.signs 6 0x8530852053a882a585a38530) = box11439_2_gram19_run0 :=
  box11439_2_gram19_run0_eq

def box11439_2_gram19 : Tree 12 := .close 6 0x8530852053a882a585a38530
private theorem box11439_2_gram19_checked : box11439_2_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram19_run (by decide +kernel)

private def box11439_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram18_right.bind (run row11439Orientation.signs 32 0x926396539543924393826382863295419241512092b682a6b27663a563854253914365828672653276a182314321713021306120321082a563a485a3a7534253705365a26172a2714321215051306420))).map Grid.toRows)
private def box11439_2_gram20_run0 : Option (Grid 12) := box11439_2_gram20_run0Rows.map Grid.ofRows
private theorem box11439_2_gram20_run0_eq : (box11439_2_gram18_right.bind (run row11439Orientation.signs 32 0x926396539543924393826382863295419241512092b682a6b27663a563854253914365828672653276a182314321713021306120321082a563a485a3a7534253705365a26172a2714321215051306420)) = box11439_2_gram20_run0 := by decide +kernel

private def box11439_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram20_run0.bind (run row11439Orientation.signs 8 0x92639653954392439382638286329541))).map Grid.toRows)
private def box11439_2_gram20_run32 : Option (Grid 12) := box11439_2_gram20_run32Rows.map Grid.ofRows
private theorem box11439_2_gram20_run32_eq : (box11439_2_gram20_run0.bind (run row11439Orientation.signs 8 0x92639653954392439382638286329541)) = box11439_2_gram20_run32 := by decide +kernel

private theorem box11439_2_gram20_run : box11439_2_gram18_right.bind (run row11439Orientation.signs 40 0x926396539543924393826382863295419241512092b682a6b27663a563854253914365828672653276a182314321713021306120321082a563a485a3a7534253705365a26172a2714321215051306420) = box11439_2_gram20_run32 :=
  run_from_eq row11439Orientation.signs 32 8 0x926396539543924393826382863295419241512092b682a6b27663a563854253914365828672653276a182314321713021306120321082a563a485a3a7534253705365a26172a2714321215051306420 box11439_2_gram20_run0_eq (box11439_2_gram20_run32_eq)

def box11439_2_gram20 : Tree 12 := .close 40 0x926396539543924393826382863295419241512092b682a6b27663a563854253914365828672653276a182314321713021306120321082a563a485a3a7534253705365a26172a2714321215051306420
private theorem box11439_2_gram20_checked : box11439_2_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram20_run (by decide +kernel)

def box11439_2_gram18 : Tree 12 := .split 25 0x71327032425021303210a783873240a1823121303210a183a0736072215051837083817282a5708587a385a3a753a052a271 3 5 (-81933681316945) box11439_2_gram19 box11439_2_gram20
private theorem box11439_2_gram18_checked : box11439_2_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram18_run box11439_2_gram18_left_eq box11439_2_gram18_right_eq box11439_2_gram19_checked box11439_2_gram20_checked

private def box11439_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram17_right.bind (run row11439Orientation.signs 32 0x52a1a25121305120321021a5a152a24151a0a45021305120321021a542a1a051a24151a0a15021502130512042103210a04340a1432151a0425021303210a04340a1432142502150a183518340a140314350815085a3a183a073a052a271))).map Grid.toRows)
private def box11439_2_gram21_run0 : Option (Grid 12) := box11439_2_gram21_run0Rows.map Grid.ofRows
private theorem box11439_2_gram21_run0_eq : (box11439_2_gram17_right.bind (run row11439Orientation.signs 32 0x52a1a25121305120321021a5a152a24151a0a45021305120321021a542a1a051a24151a0a15021502130512042103210a04340a1432151a0425021303210a04340a1432142502150a183518340a140314350815085a3a183a073a052a271)) = box11439_2_gram21_run0 := by decide +kernel

private def box11439_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram21_run0.bind (run row11439Orientation.signs 15 0x52a1a25121305120321021a5a152a24151a0a45021305120321021a542a1))).map Grid.toRows)
private def box11439_2_gram21_run32 : Option (Grid 12) := box11439_2_gram21_run32Rows.map Grid.ofRows
private theorem box11439_2_gram21_run32_eq : (box11439_2_gram21_run0.bind (run row11439Orientation.signs 15 0x52a1a25121305120321021a5a152a24151a0a45021305120321021a542a1)) = box11439_2_gram21_run32 := by decide +kernel

private theorem box11439_2_gram21_run : box11439_2_gram17_right.bind (run row11439Orientation.signs 47 0x52a1a25121305120321021a5a152a24151a0a45021305120321021a542a1a051a24151a0a15021502130512042103210a04340a1432151a0425021303210a04340a1432142502150a183518340a140314350815085a3a183a073a052a271) = box11439_2_gram21_run32 :=
  run_from_eq row11439Orientation.signs 32 15 0x52a1a25121305120321021a5a152a24151a0a45021305120321021a542a1a051a24151a0a15021502130512042103210a04340a1432151a0425021303210a04340a1432142502150a183518340a140314350815085a3a183a073a052a271 box11439_2_gram21_run0_eq (box11439_2_gram21_run32_eq)

def box11439_2_gram21 : Tree 12 := .close 47 0x52a1a25121305120321021a5a152a24151a0a45021305120321021a542a1a051a24151a0a15021502130512042103210a04340a1432151a0425021303210a04340a1432142502150a183518340a140314350815085a3a183a073a052a271
private theorem box11439_2_gram21_checked : box11439_2_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram21_run (by decide +kernel)

def box11439_2_gram17 : Tree 12 := .split 11 0xa1835120815021305120321082302130321021505130 3 10 (-181253358242384) box11439_2_gram18 box11439_2_gram21
private theorem box11439_2_gram17_checked : box11439_2_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram17_run box11439_2_gram17_left_eq box11439_2_gram17_right_eq box11439_2_gram18_checked box11439_2_gram21_checked

private def box11439_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18370534053815021505130))).map Grid.toRows)
private def box11439_2_gram22_run0 : Option (Grid 12) := box11439_2_gram22_run0Rows.map Grid.ofRows
private theorem box11439_2_gram22_run0_eq : (box11439_2_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18370534053815021505130)) = box11439_2_gram22_run0 := by decide +kernel

private theorem box11439_2_gram22_run : box11439_2_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18370534053815021505130) = box11439_2_gram22_run0 :=
  box11439_2_gram22_run0_eq

private def box11439_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram22_run0 0 0 3 10 (-181253358242384) false).map Grid.toRows)
private def box11439_2_gram22_left : Option (Grid 12) := box11439_2_gram22_leftRows.map Grid.ofRows
private theorem box11439_2_gram22_left_eq : splitChild? row11439Orientation.signs box11439_2_gram22_run0 0 0 3 10 (-181253358242384) false = box11439_2_gram22_left := by decide +kernel

private def box11439_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram22_run0 0 0 3 10 (-181253358242384) true).map Grid.toRows)
private def box11439_2_gram22_right : Option (Grid 12) := box11439_2_gram22_rightRows.map Grid.ofRows
private theorem box11439_2_gram22_right_eq : splitChild? row11439Orientation.signs box11439_2_gram22_run0 0 0 3 10 (-181253358242384) true = box11439_2_gram22_right := by decide +kernel

private def box11439_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram22_left.bind (run row11439Orientation.signs 32 0x63a44321425040a1213064203210a07321303210a78387328250425040a18271823021303210a0736072215061a3a18351837083a052a271815087a385a3a183))).map Grid.toRows)
private def box11439_2_gram23_run0 : Option (Grid 12) := box11439_2_gram23_run0Rows.map Grid.ofRows
private theorem box11439_2_gram23_run0_eq : (box11439_2_gram22_left.bind (run row11439Orientation.signs 32 0x63a44321425040a1213064203210a07321303210a78387328250425040a18271823021303210a0736072215061a3a18351837083a052a271815087a385a3a183)) = box11439_2_gram23_run0 := by decide +kernel

private theorem box11439_2_gram23_run : box11439_2_gram22_left.bind (run row11439Orientation.signs 32 0x63a44321425040a1213064203210a07321303210a78387328250425040a18271823021303210a0736072215061a3a18351837083a052a271815087a385a3a183) = box11439_2_gram23_run0 :=
  box11439_2_gram23_run0_eq

private def box11439_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram23_run0 0 0 3 5 (-81933681316945) false).map Grid.toRows)
private def box11439_2_gram23_left : Option (Grid 12) := box11439_2_gram23_leftRows.map Grid.ofRows
private theorem box11439_2_gram23_left_eq : splitChild? row11439Orientation.signs box11439_2_gram23_run0 0 0 3 5 (-81933681316945) false = box11439_2_gram23_left := by decide +kernel

private def box11439_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram23_run0 0 0 3 5 (-81933681316945) true).map Grid.toRows)
private def box11439_2_gram23_right : Option (Grid 12) := box11439_2_gram23_rightRows.map Grid.ofRows
private theorem box11439_2_gram23_right_eq : splitChild? row11439Orientation.signs box11439_2_gram23_run0 0 0 3 5 (-81933681316945) true = box11439_2_gram23_right := by decide +kernel

private def box11439_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530))).map Grid.toRows)
private def box11439_2_gram24_run0 : Option (Grid 12) := box11439_2_gram24_run0Rows.map Grid.ofRows
private theorem box11439_2_gram24_run0_eq : (box11439_2_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530)) = box11439_2_gram24_run0 := by decide +kernel

private theorem box11439_2_gram24_run : box11439_2_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530) = box11439_2_gram24_run0 :=
  box11439_2_gram24_run0_eq

def box11439_2_gram24 : Tree 12 := .close 6 0xa87585a3a783a75387538530
private theorem box11439_2_gram24_checked : box11439_2_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram24_run (by decide +kernel)

private def box11439_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram23_right.bind (run row11439Orientation.signs 32 0x805282a686536582653282a663a48672643276a16420321060a8a0738672617276a1432186708250215063a45183875380538172617276a1215021306420612082a585a35183a7537032603232503240))).map Grid.toRows)
private def box11439_2_gram25_run0 : Option (Grid 12) := box11439_2_gram25_run0Rows.map Grid.ofRows
private theorem box11439_2_gram25_run0_eq : (box11439_2_gram23_right.bind (run row11439Orientation.signs 32 0x805282a686536582653282a663a48672643276a16420321060a8a0738672617276a1432186708250215063a45183875380538172617276a1215021306420612082a585a35183a7537032603232503240)) = box11439_2_gram25_run0 := by decide +kernel

private def box11439_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram25_run0.bind (run row11439Orientation.signs 8 0x805282a686536582653282a663a48672))).map Grid.toRows)
private def box11439_2_gram25_run32 : Option (Grid 12) := box11439_2_gram25_run32Rows.map Grid.ofRows
private theorem box11439_2_gram25_run32_eq : (box11439_2_gram25_run0.bind (run row11439Orientation.signs 8 0x805282a686536582653282a663a48672)) = box11439_2_gram25_run32 := by decide +kernel

private theorem box11439_2_gram25_run : box11439_2_gram23_right.bind (run row11439Orientation.signs 40 0x805282a686536582653282a663a48672643276a16420321060a8a0738672617276a1432186708250215063a45183875380538172617276a1215021306420612082a585a35183a7537032603232503240) = box11439_2_gram25_run32 :=
  run_from_eq row11439Orientation.signs 32 8 0x805282a686536582653282a663a48672643276a16420321060a8a0738672617276a1432186708250215063a45183875380538172617276a1215021306420612082a585a35183a7537032603232503240 box11439_2_gram25_run0_eq (box11439_2_gram25_run32_eq)

def box11439_2_gram25 : Tree 12 := .close 40 0x805282a686536582653282a663a48672643276a16420321060a8a0738672617276a1432186708250215063a45183875380538172617276a1215021306420612082a585a35183a7537032603232503240
private theorem box11439_2_gram25_checked : box11439_2_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram25_run (by decide +kernel)

def box11439_2_gram23 : Tree 12 := .split 32 0x63a44321425040a1213064203210a07321303210a78387328250425040a18271823021303210a0736072215061a3a18351837083a052a271815087a385a3a183 3 5 (-81933681316945) box11439_2_gram24 box11439_2_gram25
private theorem box11439_2_gram23_checked : box11439_2_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram23_run box11439_2_gram23_left_eq box11439_2_gram23_right_eq box11439_2_gram24_checked box11439_2_gram25_checked

private def box11439_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram22_right.bind (run row11439Orientation.signs 32 0x852082a6805386a085a086506520531060a886a4a04360526432432165a051a02130321063a860a886a421a48053643285a084a0425064205310321063a421a48073a043703240a1a241432151a0425021306420321021a4a04340a1a241432142502130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815087a385a3a183a073))).map Grid.toRows)
private def box11439_2_gram26_run0 : Option (Grid 12) := box11439_2_gram26_run0Rows.map Grid.ofRows
private theorem box11439_2_gram26_run0_eq : (box11439_2_gram22_right.bind (run row11439Orientation.signs 32 0x852082a6805386a085a086506520531060a886a4a04360526432432165a051a02130321063a860a886a421a48053643285a084a0425064205310321063a421a48073a043703240a1a241432151a0425021306420321021a4a04340a1a241432142502130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815087a385a3a183a073)) = box11439_2_gram26_run0 := by decide +kernel

private def box11439_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram26_run0.bind (run row11439Orientation.signs 32 0x852082a6805386a085a086506520531060a886a4a04360526432432165a051a02130321063a860a886a421a48053643285a084a0425064205310321063a421a48073a043703240a1a241432151a04250))).map Grid.toRows)
private def box11439_2_gram26_run32 : Option (Grid 12) := box11439_2_gram26_run32Rows.map Grid.ofRows
private theorem box11439_2_gram26_run32_eq : (box11439_2_gram26_run0.bind (run row11439Orientation.signs 32 0x852082a6805386a085a086506520531060a886a4a04360526432432165a051a02130321063a860a886a421a48053643285a084a0425064205310321063a421a48073a043703240a1a241432151a04250)) = box11439_2_gram26_run32 := by decide +kernel

private def box11439_2_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram26_run32.bind (run row11439Orientation.signs 8 0x852082a6805386a085a0865065205310))).map Grid.toRows)
private def box11439_2_gram26_run64 : Option (Grid 12) := box11439_2_gram26_run64Rows.map Grid.ofRows
private theorem box11439_2_gram26_run64_eq : (box11439_2_gram26_run32.bind (run row11439Orientation.signs 8 0x852082a6805386a085a0865065205310)) = box11439_2_gram26_run64 := by decide +kernel

private theorem box11439_2_gram26_run : box11439_2_gram22_right.bind (run row11439Orientation.signs 72 0x852082a6805386a085a086506520531060a886a4a04360526432432165a051a02130321063a860a886a421a48053643285a084a0425064205310321063a421a48073a043703240a1a241432151a0425021306420321021a4a04340a1a241432142502130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815087a385a3a183a073) = box11439_2_gram26_run64 :=
  run_from_eq row11439Orientation.signs 32 40 0x852082a6805386a085a086506520531060a886a4a04360526432432165a051a02130321063a860a886a421a48053643285a084a0425064205310321063a421a48073a043703240a1a241432151a0425021306420321021a4a04340a1a241432142502130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815087a385a3a183a073 box11439_2_gram26_run0_eq (run_from_eq row11439Orientation.signs 32 8 0x852082a6805386a085a086506520531060a886a4a04360526432432165a051a02130321063a860a886a421a48053643285a084a0425064205310321063a421a48073a043703240a1a241432151a04250 box11439_2_gram26_run32_eq (box11439_2_gram26_run64_eq))

def box11439_2_gram26 : Tree 12 := .close 72 0x852082a6805386a085a086506520531060a886a4a04360526432432165a051a02130321063a860a886a421a48053643285a084a0425064205310321063a421a48073a043703240a1a241432151a0425021306420321021a4a04340a1a241432142502130321021a4a043607240a1a271435042502150a18351837083a05240a1a27140314350815087a385a3a183a073
private theorem box11439_2_gram26_checked : box11439_2_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram26_run (by decide +kernel)

def box11439_2_gram22 : Tree 12 := .split 8 0xa052a271a18370534053815021505130 3 10 (-181253358242384) box11439_2_gram23 box11439_2_gram26
private theorem box11439_2_gram22_checked : box11439_2_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram22_run box11439_2_gram22_left_eq box11439_2_gram22_right_eq box11439_2_gram23_checked box11439_2_gram26_checked

def box11439_2_gram16 : Tree 12 := .split 2 0x85a34253 0 5 (86682027774670) box11439_2_gram17 box11439_2_gram22
private theorem box11439_2_gram16_checked : box11439_2_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram16_run box11439_2_gram16_left_eq box11439_2_gram16_right_eq box11439_2_gram17_checked box11439_2_gram22_checked

private def box11439_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram15_right.bind (run row11439Orientation.signs 12 0x405151202130321082302130321076a58573a75321505130))).map Grid.toRows)
private def box11439_2_gram27_run0 : Option (Grid 12) := box11439_2_gram27_run0Rows.map Grid.ofRows
private theorem box11439_2_gram27_run0_eq : (box11439_2_gram15_right.bind (run row11439Orientation.signs 12 0x405151202130321082302130321076a58573a75321505130)) = box11439_2_gram27_run0 := by decide +kernel

private theorem box11439_2_gram27_run : box11439_2_gram15_right.bind (run row11439Orientation.signs 12 0x405151202130321082302130321076a58573a75321505130) = box11439_2_gram27_run0 :=
  box11439_2_gram27_run0_eq

private def box11439_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram27_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box11439_2_gram27_left : Option (Grid 12) := box11439_2_gram27_leftRows.map Grid.ofRows
private theorem box11439_2_gram27_left_eq : splitChild? row11439Orientation.signs box11439_2_gram27_run0 0 0 0 5 (86682027774670) false = box11439_2_gram27_left := by decide +kernel

private def box11439_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram27_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box11439_2_gram27_right : Option (Grid 12) := box11439_2_gram27_rightRows.map Grid.ofRows
private theorem box11439_2_gram27_right_eq : splitChild? row11439Orientation.signs box11439_2_gram27_run0 0 0 0 5 (86682027774670) true = box11439_2_gram27_right := by decide +kernel

private def box11439_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_2_gram28_run0 : Option (Grid 12) := box11439_2_gram28_run0Rows.map Grid.ofRows
private theorem box11439_2_gram28_run0_eq : (box11439_2_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_2_gram28_run0 := by decide +kernel

private theorem box11439_2_gram28_run : box11439_2_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_2_gram28_run0 :=
  box11439_2_gram28_run0_eq

def box11439_2_gram28 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_2_gram28_checked : box11439_2_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram28_run (by decide +kernel)

private def box11439_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram27_right.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386532130852082a663a4865381436432a271823185a084a063a5a0436452653265715120321053a863a4405361726452a0527132a271432121303210a183425343218170213061203210425370324031432142503250215051304310))).map Grid.toRows)
private def box11439_2_gram29_run0 : Option (Grid 12) := box11439_2_gram29_run0Rows.map Grid.ofRows
private theorem box11439_2_gram29_run0_eq : (box11439_2_gram27_right.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386532130852082a663a4865381436432a271823185a084a063a5a0436452653265715120321053a863a4405361726452a0527132a271432121303210a183425343218170213061203210425370324031432142503250215051304310)) = box11439_2_gram29_run0 := by decide +kernel

private def box11439_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram29_run0.bind (run row11439Orientation.signs 21 0x3182813282312130321082a6218386532130852082a663a4865381436432a271823185a084a063a5a043))).map Grid.toRows)
private def box11439_2_gram29_run32 : Option (Grid 12) := box11439_2_gram29_run32Rows.map Grid.ofRows
private theorem box11439_2_gram29_run32_eq : (box11439_2_gram29_run0.bind (run row11439Orientation.signs 21 0x3182813282312130321082a6218386532130852082a663a4865381436432a271823185a084a063a5a043)) = box11439_2_gram29_run32 := by decide +kernel

private theorem box11439_2_gram29_run : box11439_2_gram27_right.bind (run row11439Orientation.signs 53 0x3182813282312130321082a6218386532130852082a663a4865381436432a271823185a084a063a5a0436452653265715120321053a863a4405361726452a0527132a271432121303210a183425343218170213061203210425370324031432142503250215051304310) = box11439_2_gram29_run32 :=
  run_from_eq row11439Orientation.signs 32 21 0x3182813282312130321082a6218386532130852082a663a4865381436432a271823185a084a063a5a0436452653265715120321053a863a4405361726452a0527132a271432121303210a183425343218170213061203210425370324031432142503250215051304310 box11439_2_gram29_run0_eq (box11439_2_gram29_run32_eq)

def box11439_2_gram29 : Tree 12 := .close 53 0x3182813282312130321082a6218386532130852082a663a4865381436432a271823185a084a063a5a0436452653265715120321053a863a4405361726452a0527132a271432121303210a183425343218170213061203210425370324031432142503250215051304310
private theorem box11439_2_gram29_checked : box11439_2_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram29_run (by decide +kernel)

def box11439_2_gram27 : Tree 12 := .split 12 0x405151202130321082302130321076a58573a75321505130 0 5 (86682027774670) box11439_2_gram28 box11439_2_gram29
private theorem box11439_2_gram27_checked : box11439_2_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram27_run box11439_2_gram27_left_eq box11439_2_gram27_right_eq box11439_2_gram28_checked box11439_2_gram29_checked

def box11439_2_gram15 : Tree 12 := .split 5 0x6072708393a887a3a753 3 5 (-59873630852592) box11439_2_gram16 box11439_2_gram27
private theorem box11439_2_gram15_checked : box11439_2_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram15_run box11439_2_gram15_left_eq box11439_2_gram15_right_eq box11439_2_gram16_checked box11439_2_gram27_checked

private theorem box11439_2_gram30_run : box11439_2_gram14_right.bind (run row11439Orientation.signs 0 0x0) = box11439_2_gram14_right :=
  run_from_zero row11439Orientation.signs 0 box11439_2_gram14_right

private def box11439_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram14_right 0 0 3 5 (-59873630852592) false).map Grid.toRows)
private def box11439_2_gram30_left : Option (Grid 12) := box11439_2_gram30_leftRows.map Grid.ofRows
private theorem box11439_2_gram30_left_eq : splitChild? row11439Orientation.signs box11439_2_gram14_right 0 0 3 5 (-59873630852592) false = box11439_2_gram30_left := by decide +kernel

private def box11439_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram14_right 0 0 3 5 (-59873630852592) true).map Grid.toRows)
private def box11439_2_gram30_right : Option (Grid 12) := box11439_2_gram30_rightRows.map Grid.ofRows
private theorem box11439_2_gram30_right_eq : splitChild? row11439Orientation.signs box11439_2_gram14_right 0 0 3 5 (-59873630852592) true = box11439_2_gram30_right := by decide +kernel

private def box11439_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram30_left.bind (run row11439Orientation.signs 7 0x708387534031435085a3a7534253))).map Grid.toRows)
private def box11439_2_gram31_run0 : Option (Grid 12) := box11439_2_gram31_run0Rows.map Grid.ofRows
private theorem box11439_2_gram31_run0_eq : (box11439_2_gram30_left.bind (run row11439Orientation.signs 7 0x708387534031435085a3a7534253)) = box11439_2_gram31_run0 := by decide +kernel

private theorem box11439_2_gram31_run : box11439_2_gram30_left.bind (run row11439Orientation.signs 7 0x708387534031435085a3a7534253) = box11439_2_gram31_run0 :=
  box11439_2_gram31_run0_eq

private def box11439_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram31_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box11439_2_gram31_left : Option (Grid 12) := box11439_2_gram31_leftRows.map Grid.ofRows
private theorem box11439_2_gram31_left_eq : splitChild? row11439Orientation.signs box11439_2_gram31_run0 0 0 0 5 (86682027774670) false = box11439_2_gram31_left := by decide +kernel

private def box11439_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram31_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box11439_2_gram31_right : Option (Grid 12) := box11439_2_gram31_rightRows.map Grid.ofRows
private theorem box11439_2_gram31_right_eq : splitChild? row11439Orientation.signs box11439_2_gram31_run0 0 0 0 5 (86682027774670) true = box11439_2_gram31_right := by decide +kernel

private def box11439_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram31_left.bind (run row11439Orientation.signs 32 0xa25151a0a150a130213051203210a04340a14321425021505183a073a152a05240a1a27185a0a710a183a073a152a0527032a271a7218150213051203210a183a27381502130512032102130321021505130))).map Grid.toRows)
private def box11439_2_gram32_run0 : Option (Grid 12) := box11439_2_gram32_run0Rows.map Grid.ofRows
private theorem box11439_2_gram32_run0_eq : (box11439_2_gram31_left.bind (run row11439Orientation.signs 32 0xa25151a0a150a130213051203210a04340a14321425021505183a073a152a05240a1a27185a0a710a183a073a152a0527032a271a7218150213051203210a183a27381502130512032102130321021505130)) = box11439_2_gram32_run0 := by decide +kernel

private def box11439_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram32_run0.bind (run row11439Orientation.signs 9 0xa25151a0a150a130213051203210a04340a1))).map Grid.toRows)
private def box11439_2_gram32_run32 : Option (Grid 12) := box11439_2_gram32_run32Rows.map Grid.ofRows
private theorem box11439_2_gram32_run32_eq : (box11439_2_gram32_run0.bind (run row11439Orientation.signs 9 0xa25151a0a150a130213051203210a04340a1)) = box11439_2_gram32_run32 := by decide +kernel

private theorem box11439_2_gram32_run : box11439_2_gram31_left.bind (run row11439Orientation.signs 41 0xa25151a0a150a130213051203210a04340a14321425021505183a073a152a05240a1a27185a0a710a183a073a152a0527032a271a7218150213051203210a183a27381502130512032102130321021505130) = box11439_2_gram32_run32 :=
  run_from_eq row11439Orientation.signs 32 9 0xa25151a0a150a130213051203210a04340a14321425021505183a073a152a05240a1a27185a0a710a183a073a152a0527032a271a7218150213051203210a183a27381502130512032102130321021505130 box11439_2_gram32_run0_eq (box11439_2_gram32_run32_eq)

def box11439_2_gram32 : Tree 12 := .close 41 0xa25151a0a150a130213051203210a04340a14321425021505183a073a152a05240a1a27185a0a710a183a073a152a0527032a271a7218150213051203210a183a27381502130512032102130321021505130
private theorem box11439_2_gram32_checked : box11439_2_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram32_run (by decide +kernel)

private def box11439_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram31_right.bind (run row11439Orientation.signs 17 0xa780a073a052a271a2414250403143502150a1835183705340534031435081505130))).map Grid.toRows)
private def box11439_2_gram33_run0 : Option (Grid 12) := box11439_2_gram33_run0Rows.map Grid.ofRows
private theorem box11439_2_gram33_run0_eq : (box11439_2_gram31_right.bind (run row11439Orientation.signs 17 0xa780a073a052a271a2414250403143502150a1835183705340534031435081505130)) = box11439_2_gram33_run0 := by decide +kernel

private theorem box11439_2_gram33_run : box11439_2_gram31_right.bind (run row11439Orientation.signs 17 0xa780a073a052a271a2414250403143502150a1835183705340534031435081505130) = box11439_2_gram33_run0 :=
  box11439_2_gram33_run0_eq

private def box11439_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram33_run0 0 0 3 10 (-133967693008528) false).map Grid.toRows)
private def box11439_2_gram33_left : Option (Grid 12) := box11439_2_gram33_leftRows.map Grid.ofRows
private theorem box11439_2_gram33_left_eq : splitChild? row11439Orientation.signs box11439_2_gram33_run0 0 0 3 10 (-133967693008528) false = box11439_2_gram33_left := by decide +kernel

private def box11439_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram33_run0 0 0 3 10 (-133967693008528) true).map Grid.toRows)
private def box11439_2_gram33_right : Option (Grid 12) := box11439_2_gram33_rightRows.map Grid.ofRows
private theorem box11439_2_gram33_right_eq : splitChild? row11439Orientation.signs box11439_2_gram33_run0 0 0 3 10 (-133967693008528) true = box11439_2_gram33_right := by decide +kernel

private def box11439_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram33_left.bind (run row11439Orientation.signs 23 0xa05250a1a05151a0a1505140a130a04340a143a04350a183a073a05240a1a271a780815087a385a3a183a073a753))).map Grid.toRows)
private def box11439_2_gram34_run0 : Option (Grid 12) := box11439_2_gram34_run0Rows.map Grid.ofRows
private theorem box11439_2_gram34_run0_eq : (box11439_2_gram33_left.bind (run row11439Orientation.signs 23 0xa05250a1a05151a0a1505140a130a04340a143a04350a183a073a05240a1a271a780815087a385a3a183a073a753)) = box11439_2_gram34_run0 := by decide +kernel

private theorem box11439_2_gram34_run : box11439_2_gram33_left.bind (run row11439Orientation.signs 23 0xa05250a1a05151a0a1505140a130a04340a143a04350a183a073a05240a1a271a780815087a385a3a183a073a753) = box11439_2_gram34_run0 :=
  box11439_2_gram34_run0_eq

def box11439_2_gram34 : Tree 12 := .close 23 0xa05250a1a05151a0a1505140a130a04340a143a04350a183a073a05240a1a271a780815087a385a3a183a073a753
private theorem box11439_2_gram34_checked : box11439_2_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram34_run (by decide +kernel)

private def box11439_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram33_right.bind (run row11439Orientation.signs 9 0xa730a71070a870a3a073a753a052a271a130))).map Grid.toRows)
private def box11439_2_gram35_run0 : Option (Grid 12) := box11439_2_gram35_run0Rows.map Grid.ofRows
private theorem box11439_2_gram35_run0_eq : (box11439_2_gram33_right.bind (run row11439Orientation.signs 9 0xa730a71070a870a3a073a753a052a271a130)) = box11439_2_gram35_run0 := by decide +kernel

private theorem box11439_2_gram35_run : box11439_2_gram33_right.bind (run row11439Orientation.signs 9 0xa730a71070a870a3a073a753a052a271a130) = box11439_2_gram35_run0 :=
  box11439_2_gram35_run0_eq

def box11439_2_gram35 : Tree 12 := .close 9 0xa730a71070a870a3a073a753a052a271a130
private theorem box11439_2_gram35_checked : box11439_2_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram35_run (by decide +kernel)

def box11439_2_gram33 : Tree 12 := .split 17 0xa780a073a052a271a2414250403143502150a1835183705340534031435081505130 3 10 (-133967693008528) box11439_2_gram34 box11439_2_gram35
private theorem box11439_2_gram33_checked : box11439_2_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram33_run box11439_2_gram33_left_eq box11439_2_gram33_right_eq box11439_2_gram34_checked box11439_2_gram35_checked

def box11439_2_gram31 : Tree 12 := .split 7 0x708387534031435085a3a7534253 0 5 (86682027774670) box11439_2_gram32 box11439_2_gram33
private theorem box11439_2_gram31_checked : box11439_2_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram31_run box11439_2_gram31_left_eq box11439_2_gram31_right_eq box11439_2_gram32_checked box11439_2_gram33_checked

private def box11439_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram30_right.bind (run row11439Orientation.signs 8 0x40515120213032102130321021505130))).map Grid.toRows)
private def box11439_2_gram36_run0 : Option (Grid 12) := box11439_2_gram36_run0Rows.map Grid.ofRows
private theorem box11439_2_gram36_run0_eq : (box11439_2_gram30_right.bind (run row11439Orientation.signs 8 0x40515120213032102130321021505130)) = box11439_2_gram36_run0 := by decide +kernel

private theorem box11439_2_gram36_run : box11439_2_gram30_right.bind (run row11439Orientation.signs 8 0x40515120213032102130321021505130) = box11439_2_gram36_run0 :=
  box11439_2_gram36_run0_eq

private def box11439_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram36_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box11439_2_gram36_left : Option (Grid 12) := box11439_2_gram36_leftRows.map Grid.ofRows
private theorem box11439_2_gram36_left_eq : splitChild? row11439Orientation.signs box11439_2_gram36_run0 0 0 0 5 (86682027774670) false = box11439_2_gram36_left := by decide +kernel

private def box11439_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_2_gram36_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box11439_2_gram36_right : Option (Grid 12) := box11439_2_gram36_rightRows.map Grid.ofRows
private theorem box11439_2_gram36_right_eq : splitChild? row11439Orientation.signs box11439_2_gram36_run0 0 0 0 5 (86682027774670) true = box11439_2_gram36_right := by decide +kernel

private def box11439_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram36_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_2_gram37_run0 : Option (Grid 12) := box11439_2_gram37_run0Rows.map Grid.ofRows
private theorem box11439_2_gram37_run0_eq : (box11439_2_gram36_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_2_gram37_run0 := by decide +kernel

private theorem box11439_2_gram37_run : box11439_2_gram36_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_2_gram37_run0 :=
  box11439_2_gram37_run0_eq

def box11439_2_gram37 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_2_gram37_checked : box11439_2_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box11439_2_gram37_run (by decide +kernel)

private def box11439_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_2_gram36_right.bind (run row11439Orientation.signs 25 0x10a3a14242a1a150a130a183a0538143a043a352a152a052432121303210a2534253a2434051432142503250215051304310))).map Grid.toRows)
private def box11439_2_gram38_run0 : Option (Grid 12) := box11439_2_gram38_run0Rows.map Grid.ofRows
private theorem box11439_2_gram38_run0_eq : (box11439_2_gram36_right.bind (run row11439Orientation.signs 25 0x10a3a14242a1a150a130a183a0538143a043a352a152a052432121303210a2534253a2434051432142503250215051304310)) = box11439_2_gram38_run0 := by decide +kernel

private theorem box11439_2_gram38_run : box11439_2_gram36_right.bind (run row11439Orientation.signs 25 0x10a3a14242a1a150a130a183a0538143a043a352a152a052432121303210a2534253a2434051432142503250215051304310) = box11439_2_gram38_run0 :=
  box11439_2_gram38_run0_eq

def box11439_2_gram38 : Tree 12 := .close 25 0x10a3a14242a1a150a130a183a0538143a043a352a152a052432121303210a2534253a2434051432142503250215051304310
private theorem box11439_2_gram38_checked : box11439_2_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box11439_2_gram38_run (by decide +kernel)

def box11439_2_gram36 : Tree 12 := .split 8 0x40515120213032102130321021505130 0 5 (86682027774670) box11439_2_gram37 box11439_2_gram38
private theorem box11439_2_gram36_checked : box11439_2_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram36_run box11439_2_gram36_left_eq box11439_2_gram36_right_eq box11439_2_gram37_checked box11439_2_gram38_checked

def box11439_2_gram30 : Tree 12 := .split 0 0x0 3 5 (-59873630852592) box11439_2_gram31 box11439_2_gram36
private theorem box11439_2_gram30_checked : box11439_2_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram30_run box11439_2_gram30_left_eq box11439_2_gram30_right_eq box11439_2_gram31_checked box11439_2_gram36_checked

def box11439_2_gram14 : Tree 12 := .split 0 0x0 3 10 (-157610525625456) box11439_2_gram15 box11439_2_gram30
private theorem box11439_2_gram14_checked : box11439_2_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram14_run box11439_2_gram14_left_eq box11439_2_gram14_right_eq box11439_2_gram15_checked box11439_2_gram30_checked

def box11439_2_gram12 : Tree 12 := .split 0 0x0 0 5 (63039195157742) box11439_2_gram13 box11439_2_gram14
private theorem box11439_2_gram12_checked : box11439_2_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11439_2_gram12_run box11439_2_gram12_left_eq box11439_2_gram12_right_eq box11439_2_gram13_checked box11439_2_gram14_checked

def box11439_2_gram2 : Tree 12 := .split 0 0x0 3 5 (-103993731781297) box11439_2_gram3 box11439_2_gram12
theorem box11439_2_gram2_checked : box11439_2_gram2.checkToFrom row11439Orientation.signs (fun _ => false) box11439_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11439_2_gram2_run box11439_2_gram2_left_eq box11439_2_gram2_right_eq box11439_2_gram3_checked box11439_2_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
