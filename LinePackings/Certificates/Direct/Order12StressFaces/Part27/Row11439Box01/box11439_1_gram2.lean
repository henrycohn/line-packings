module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01.Bounds

/-! # Gram checks for row 11439 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_1_gram2_run : box11439_1_gram1_left.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram1_left :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram1_left

private def box11439_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram1_left 0 0 3 5 (-104140002608186) false).map Grid.toRows)
private def box11439_1_gram2_left : Option (Grid 12) := box11439_1_gram2_leftRows.map Grid.ofRows
private theorem box11439_1_gram2_left_eq : splitChild? row11439Orientation.signs box11439_1_gram1_left 0 0 3 5 (-104140002608186) false = box11439_1_gram2_left := by decide +kernel

private def box11439_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram1_left 0 0 3 5 (-104140002608186) true).map Grid.toRows)
private def box11439_1_gram2_right : Option (Grid 12) := box11439_1_gram2_rightRows.map Grid.ofRows
private theorem box11439_1_gram2_right_eq : splitChild? row11439Orientation.signs box11439_1_gram1_left 0 0 3 5 (-104140002608186) true = box11439_1_gram2_right := by decide +kernel

private def box11439_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram2_left.bind (run row11439Orientation.signs 3 0x425340314350))).map Grid.toRows)
private def box11439_1_gram3_run0 : Option (Grid 12) := box11439_1_gram3_run0Rows.map Grid.ofRows
private theorem box11439_1_gram3_run0_eq : (box11439_1_gram2_left.bind (run row11439Orientation.signs 3 0x425340314350)) = box11439_1_gram3_run0 := by decide +kernel

private theorem box11439_1_gram3_run : box11439_1_gram2_left.bind (run row11439Orientation.signs 3 0x425340314350) = box11439_1_gram3_run0 :=
  box11439_1_gram3_run0_eq

private def box11439_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram3_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11439_1_gram3_left : Option (Grid 12) := box11439_1_gram3_leftRows.map Grid.ofRows
private theorem box11439_1_gram3_left_eq : splitChild? row11439Orientation.signs box11439_1_gram3_run0 0 0 0 5 (62142239410324) false = box11439_1_gram3_left := by decide +kernel

private def box11439_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram3_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11439_1_gram3_right : Option (Grid 12) := box11439_1_gram3_rightRows.map Grid.ofRows
private theorem box11439_1_gram3_right_eq : splitChild? row11439Orientation.signs box11439_1_gram3_run0 0 0 0 5 (62142239410324) true = box11439_1_gram3_right := by decide +kernel

private def box11439_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram3_left.bind (run row11439Orientation.signs 18 0x70328150823021305120321021303210a154213051203210213032102130321021505310))).map Grid.toRows)
private def box11439_1_gram4_run0 : Option (Grid 12) := box11439_1_gram4_run0Rows.map Grid.ofRows
private theorem box11439_1_gram4_run0_eq : (box11439_1_gram3_left.bind (run row11439Orientation.signs 18 0x70328150823021305120321021303210a154213051203210213032102130321021505310)) = box11439_1_gram4_run0 := by decide +kernel

private theorem box11439_1_gram4_run : box11439_1_gram3_left.bind (run row11439Orientation.signs 18 0x70328150823021305120321021303210a154213051203210213032102130321021505310) = box11439_1_gram4_run0 :=
  box11439_1_gram4_run0_eq

private def box11439_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram4_run0 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box11439_1_gram4_left : Option (Grid 12) := box11439_1_gram4_leftRows.map Grid.ofRows
private theorem box11439_1_gram4_left_eq : splitChild? row11439Orientation.signs box11439_1_gram4_run0 0 0 3 10 (-157065249771695) false = box11439_1_gram4_left := by decide +kernel

private def box11439_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram4_run0 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box11439_1_gram4_right : Option (Grid 12) := box11439_1_gram4_rightRows.map Grid.ofRows
private theorem box11439_1_gram4_right_eq : splitChild? row11439Orientation.signs box11439_1_gram4_run0 0 0 3 10 (-157065249771695) true = box11439_1_gram4_right := by decide +kernel

private def box11439_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram4_left.bind (run row11439Orientation.signs 11 0xa152a271a783a183a1528732a2718231815085a3a183))).map Grid.toRows)
private def box11439_1_gram5_run0 : Option (Grid 12) := box11439_1_gram5_run0Rows.map Grid.ofRows
private theorem box11439_1_gram5_run0_eq : (box11439_1_gram4_left.bind (run row11439Orientation.signs 11 0xa152a271a783a183a1528732a2718231815085a3a183)) = box11439_1_gram5_run0 := by decide +kernel

private theorem box11439_1_gram5_run : box11439_1_gram4_left.bind (run row11439Orientation.signs 11 0xa152a271a783a183a1528732a2718231815085a3a183) = box11439_1_gram5_run0 :=
  box11439_1_gram5_run0_eq

private def box11439_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram5_run0 0 0 3 5 (-141543404007840) false).map Grid.toRows)
private def box11439_1_gram5_left : Option (Grid 12) := box11439_1_gram5_leftRows.map Grid.ofRows
private theorem box11439_1_gram5_left_eq : splitChild? row11439Orientation.signs box11439_1_gram5_run0 0 0 3 5 (-141543404007840) false = box11439_1_gram5_left := by decide +kernel

private def box11439_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram5_run0 0 0 3 5 (-141543404007840) true).map Grid.toRows)
private def box11439_1_gram5_right : Option (Grid 12) := box11439_1_gram5_rightRows.map Grid.ofRows
private theorem box11439_1_gram5_right_eq : splitChild? row11439Orientation.signs box11439_1_gram5_run0 0 0 3 5 (-141543404007840) true = box11439_1_gram5_right := by decide +kernel

private def box11439_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram5_left.bind (run row11439Orientation.signs 10 0x218787a582a572a5a78585a38753a25185305130))).map Grid.toRows)
private def box11439_1_gram6_run0 : Option (Grid 12) := box11439_1_gram6_run0Rows.map Grid.ofRows
private theorem box11439_1_gram6_run0_eq : (box11439_1_gram5_left.bind (run row11439Orientation.signs 10 0x218787a582a572a5a78585a38753a25185305130)) = box11439_1_gram6_run0 := by decide +kernel

private theorem box11439_1_gram6_run : box11439_1_gram5_left.bind (run row11439Orientation.signs 10 0x218787a582a572a5a78585a38753a25185305130) = box11439_1_gram6_run0 :=
  box11439_1_gram6_run0_eq

def box11439_1_gram6 : Tree 12 := .close 10 0x218787a582a572a5a78585a38753a25185305130
private theorem box11439_1_gram6_checked : box11439_1_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram6_run (by decide +kernel)

private def box11439_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram5_right.bind (run row11439Orientation.signs 32 0x8732728182318721713021303210218782a572a57085a783875381728732853270328271a75185a08130713082a572a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a751a251813072a5a783a183708380738753a152a05287328532a271a7518231815085a3a753))).map Grid.toRows)
private def box11439_1_gram7_run0 : Option (Grid 12) := box11439_1_gram7_run0Rows.map Grid.ofRows
private theorem box11439_1_gram7_run0_eq : (box11439_1_gram5_right.bind (run row11439Orientation.signs 32 0x8732728182318721713021303210218782a572a57085a783875381728732853270328271a75185a08130713082a572a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a751a251813072a5a783a183708380738753a152a05287328532a271a7518231815085a3a753)) = box11439_1_gram7_run0 := by decide +kernel

private def box11439_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram7_run0.bind (run row11439Orientation.signs 32 0x8732728182318721713021303210218782a572a57085a783875381728732853270328271a75185a08130713082a572a5a783a0837083807387538732853270328271a071))).map Grid.toRows)
private def box11439_1_gram7_run32 : Option (Grid 12) := box11439_1_gram7_run32Rows.map Grid.ofRows
private theorem box11439_1_gram7_run32_eq : (box11439_1_gram7_run0.bind (run row11439Orientation.signs 32 0x8732728182318721713021303210218782a572a57085a783875381728732853270328271a75185a08130713082a572a5a783a0837083807387538732853270328271a071)) = box11439_1_gram7_run32 := by decide +kernel

private def box11439_1_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram7_run32.bind (run row11439Orientation.signs 2 0x87327281))).map Grid.toRows)
private def box11439_1_gram7_run64 : Option (Grid 12) := box11439_1_gram7_run64Rows.map Grid.ofRows
private theorem box11439_1_gram7_run64_eq : (box11439_1_gram7_run32.bind (run row11439Orientation.signs 2 0x87327281)) = box11439_1_gram7_run64 := by decide +kernel

private theorem box11439_1_gram7_run : box11439_1_gram5_right.bind (run row11439Orientation.signs 66 0x8732728182318721713021303210218782a572a57085a783875381728732853270328271a75185a08130713082a572a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a751a251813072a5a783a183708380738753a152a05287328532a271a7518231815085a3a753) = box11439_1_gram7_run64 :=
  run_from_eq row11439Orientation.signs 32 34 0x8732728182318721713021303210218782a572a57085a783875381728732853270328271a75185a08130713082a572a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a751a251813072a5a783a183708380738753a152a05287328532a271a7518231815085a3a753 box11439_1_gram7_run0_eq (run_from_eq row11439Orientation.signs 32 2 0x8732728182318721713021303210218782a572a57085a783875381728732853270328271a75185a08130713082a572a5a783a0837083807387538732853270328271a071 box11439_1_gram7_run32_eq (box11439_1_gram7_run64_eq))

def box11439_1_gram7 : Tree 12 := .close 66 0x8732728182318721713021303210218782a572a57085a783875381728732853270328271a75185a08130713082a572a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a751a251813072a5a783a183708380738753a152a05287328532a271a7518231815085a3a753
private theorem box11439_1_gram7_checked : box11439_1_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram7_run (by decide +kernel)

def box11439_1_gram5 : Tree 12 := .split 11 0xa152a271a783a183a1528732a2718231815085a3a183 3 5 (-141543404007840) box11439_1_gram6 box11439_1_gram7
private theorem box11439_1_gram5_checked : box11439_1_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram5_run box11439_1_gram5_left_eq box11439_1_gram5_right_eq box11439_1_gram6_checked box11439_1_gram7_checked

private def box11439_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram4_right.bind (run row11439Orientation.signs 24 0x52a1a271a75121305120321072a521a551a2a1527132a271a751a7212130321021a5a183a152a271815085a3a183a753))).map Grid.toRows)
private def box11439_1_gram8_run0 : Option (Grid 12) := box11439_1_gram8_run0Rows.map Grid.ofRows
private theorem box11439_1_gram8_run0_eq : (box11439_1_gram4_right.bind (run row11439Orientation.signs 24 0x52a1a271a75121305120321072a521a551a2a1527132a271a751a7212130321021a5a183a152a271815085a3a183a753)) = box11439_1_gram8_run0 := by decide +kernel

private theorem box11439_1_gram8_run : box11439_1_gram4_right.bind (run row11439Orientation.signs 24 0x52a1a271a75121305120321072a521a551a2a1527132a271a751a7212130321021a5a183a152a271815085a3a183a753) = box11439_1_gram8_run0 :=
  box11439_1_gram8_run0_eq

def box11439_1_gram8 : Tree 12 := .close 24 0x52a1a271a75121305120321072a521a551a2a1527132a271a751a7212130321021a5a183a152a271815085a3a183a753
private theorem box11439_1_gram8_checked : box11439_1_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram8_run (by decide +kernel)

def box11439_1_gram4 : Tree 12 := .split 18 0x70328150823021305120321021303210a154213051203210213032102130321021505310 3 10 (-157065249771695) box11439_1_gram5 box11439_1_gram8
private theorem box11439_1_gram4_checked : box11439_1_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram4_run box11439_1_gram4_left_eq box11439_1_gram4_right_eq box11439_1_gram5_checked box11439_1_gram8_checked

private def box11439_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram3_right.bind (run row11439Orientation.signs 29 0x82a5a243403184504250324043104031431040314310403143104031823043104031425032404310403142504310875340534031435085305310))).map Grid.toRows)
private def box11439_1_gram9_run0 : Option (Grid 12) := box11439_1_gram9_run0Rows.map Grid.ofRows
private theorem box11439_1_gram9_run0_eq : (box11439_1_gram3_right.bind (run row11439Orientation.signs 29 0x82a5a243403184504250324043104031431040314310403143104031823043104031425032404310403142504310875340534031435085305310)) = box11439_1_gram9_run0 := by decide +kernel

private theorem box11439_1_gram9_run : box11439_1_gram3_right.bind (run row11439Orientation.signs 29 0x82a5a243403184504250324043104031431040314310403143104031823043104031425032404310403142504310875340534031435085305310) = box11439_1_gram9_run0 :=
  box11439_1_gram9_run0_eq

private def box11439_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram9_run0 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box11439_1_gram9_left : Option (Grid 12) := box11439_1_gram9_leftRows.map Grid.ofRows
private theorem box11439_1_gram9_left_eq : splitChild? row11439Orientation.signs box11439_1_gram9_run0 0 0 3 10 (-157065249771695) false = box11439_1_gram9_left := by decide +kernel

private def box11439_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram9_run0 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box11439_1_gram9_right : Option (Grid 12) := box11439_1_gram9_rightRows.map Grid.ofRows
private theorem box11439_1_gram9_right_eq : splitChild? row11439Orientation.signs box11439_1_gram9_run0 0 0 3 10 (-157065249771695) true = box11439_1_gram9_right := by decide +kernel

private def box11439_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram9_left.bind (run row11439Orientation.signs 3 0x513053a885a3))).map Grid.toRows)
private def box11439_1_gram10_run0 : Option (Grid 12) := box11439_1_gram10_run0Rows.map Grid.ofRows
private theorem box11439_1_gram10_run0_eq : (box11439_1_gram9_left.bind (run row11439Orientation.signs 3 0x513053a885a3)) = box11439_1_gram10_run0 := by decide +kernel

private theorem box11439_1_gram10_run : box11439_1_gram9_left.bind (run row11439Orientation.signs 3 0x513053a885a3) = box11439_1_gram10_run0 :=
  box11439_1_gram10_run0_eq

def box11439_1_gram10 : Tree 12 := .close 3 0x513053a885a3
private theorem box11439_1_gram10_checked : box11439_1_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram10_run (by decide +kernel)

private def box11439_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram9_right.bind (run row11439Orientation.signs 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243817282402130))).map Grid.toRows)
private def box11439_1_gram11_run0 : Option (Grid 12) := box11439_1_gram11_run0Rows.map Grid.ofRows
private theorem box11439_1_gram11_run0_eq : (box11439_1_gram9_right.bind (run row11439Orientation.signs 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243817282402130)) = box11439_1_gram11_run0 := by decide +kernel

private theorem box11439_1_gram11_run : box11439_1_gram9_right.bind (run row11439Orientation.signs 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243817282402130) = box11439_1_gram11_run0 :=
  box11439_1_gram11_run0_eq

def box11439_1_gram11 : Tree 12 := .close 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243817282402130
private theorem box11439_1_gram11_checked : box11439_1_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram11_run (by decide +kernel)

def box11439_1_gram9 : Tree 12 := .split 29 0x82a5a243403184504250324043104031431040314310403143104031823043104031425032404310403142504310875340534031435085305310 3 10 (-157065249771695) box11439_1_gram10 box11439_1_gram11
private theorem box11439_1_gram9_checked : box11439_1_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram9_run box11439_1_gram9_left_eq box11439_1_gram9_right_eq box11439_1_gram10_checked box11439_1_gram11_checked

def box11439_1_gram3 : Tree 12 := .split 3 0x425340314350 0 5 (62142239410324) box11439_1_gram4 box11439_1_gram9
private theorem box11439_1_gram3_checked : box11439_1_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram3_run box11439_1_gram3_left_eq box11439_1_gram3_right_eq box11439_1_gram4_checked box11439_1_gram9_checked

private theorem box11439_1_gram12_run : box11439_1_gram2_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram2_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram2_right

private def box11439_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram2_right 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11439_1_gram12_left : Option (Grid 12) := box11439_1_gram12_leftRows.map Grid.ofRows
private theorem box11439_1_gram12_left_eq : splitChild? row11439Orientation.signs box11439_1_gram2_right 0 0 0 5 (62142239410324) false = box11439_1_gram12_left := by decide +kernel

private def box11439_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram2_right 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11439_1_gram12_right : Option (Grid 12) := box11439_1_gram12_rightRows.map Grid.ofRows
private theorem box11439_1_gram12_right_eq : splitChild? row11439Orientation.signs box11439_1_gram2_right 0 0 0 5 (62142239410324) true = box11439_1_gram12_right := by decide +kernel

private def box11439_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram12_left.bind (run row11439Orientation.signs 9 0x105351202130532032102130321021505130))).map Grid.toRows)
private def box11439_1_gram13_run0 : Option (Grid 12) := box11439_1_gram13_run0Rows.map Grid.ofRows
private theorem box11439_1_gram13_run0_eq : (box11439_1_gram12_left.bind (run row11439Orientation.signs 9 0x105351202130532032102130321021505130)) = box11439_1_gram13_run0 := by decide +kernel

private theorem box11439_1_gram13_run : box11439_1_gram12_left.bind (run row11439Orientation.signs 9 0x105351202130532032102130321021505130) = box11439_1_gram13_run0 :=
  box11439_1_gram13_run0_eq

def box11439_1_gram13 : Tree 12 := .close 9 0x105351202130532032102130321021505130
private theorem box11439_1_gram13_checked : box11439_1_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram13_run (by decide +kernel)

private theorem box11439_1_gram14_run : box11439_1_gram12_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram12_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram12_right

private def box11439_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram12_right 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box11439_1_gram14_left : Option (Grid 12) := box11439_1_gram14_leftRows.map Grid.ofRows
private theorem box11439_1_gram14_left_eq : splitChild? row11439Orientation.signs box11439_1_gram12_right 0 0 3 10 (-157065249771695) false = box11439_1_gram14_left := by decide +kernel

private def box11439_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram12_right 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box11439_1_gram14_right : Option (Grid 12) := box11439_1_gram14_rightRows.map Grid.ofRows
private theorem box11439_1_gram14_right_eq : splitChild? row11439Orientation.signs box11439_1_gram12_right 0 0 3 10 (-157065249771695) true = box11439_1_gram14_right := by decide +kernel

private def box11439_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753))).map Grid.toRows)
private def box11439_1_gram15_run0 : Option (Grid 12) := box11439_1_gram15_run0Rows.map Grid.ofRows
private theorem box11439_1_gram15_run0_eq : (box11439_1_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753)) = box11439_1_gram15_run0 := by decide +kernel

private theorem box11439_1_gram15_run : box11439_1_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753) = box11439_1_gram15_run0 :=
  box11439_1_gram15_run0_eq

private def box11439_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram15_run0 0 0 3 5 (-59410368418913) false).map Grid.toRows)
private def box11439_1_gram15_left : Option (Grid 12) := box11439_1_gram15_leftRows.map Grid.ofRows
private theorem box11439_1_gram15_left_eq : splitChild? row11439Orientation.signs box11439_1_gram15_run0 0 0 3 5 (-59410368418913) false = box11439_1_gram15_left := by decide +kernel

private def box11439_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram15_run0 0 0 3 5 (-59410368418913) true).map Grid.toRows)
private def box11439_1_gram15_right : Option (Grid 12) := box11439_1_gram15_rightRows.map Grid.ofRows
private theorem box11439_1_gram15_right_eq : splitChild? row11439Orientation.signs box11439_1_gram15_run0 0 0 3 5 (-59410368418913) true = box11439_1_gram15_right := by decide +kernel

private def box11439_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253))).map Grid.toRows)
private def box11439_1_gram16_run0 : Option (Grid 12) := box11439_1_gram16_run0Rows.map Grid.ofRows
private theorem box11439_1_gram16_run0_eq : (box11439_1_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253)) = box11439_1_gram16_run0 := by decide +kernel

private theorem box11439_1_gram16_run : box11439_1_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253) = box11439_1_gram16_run0 :=
  box11439_1_gram16_run0_eq

private def box11439_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram16_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box11439_1_gram16_left : Option (Grid 12) := box11439_1_gram16_leftRows.map Grid.ofRows
private theorem box11439_1_gram16_left_eq : splitChild? row11439Orientation.signs box11439_1_gram16_run0 0 0 0 5 (85872992000666) false = box11439_1_gram16_left := by decide +kernel

private def box11439_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram16_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box11439_1_gram16_right : Option (Grid 12) := box11439_1_gram16_rightRows.map Grid.ofRows
private theorem box11439_1_gram16_right_eq : splitChild? row11439Orientation.signs box11439_1_gram16_run0 0 0 0 5 (85872992000666) true = box11439_1_gram16_right := by decide +kernel

private def box11439_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram16_left.bind (run row11439Orientation.signs 19 0x8732703282318150213051203210a152a271213051203210a183823021303210815021505130))).map Grid.toRows)
private def box11439_1_gram17_run0 : Option (Grid 12) := box11439_1_gram17_run0Rows.map Grid.ofRows
private theorem box11439_1_gram17_run0_eq : (box11439_1_gram16_left.bind (run row11439Orientation.signs 19 0x8732703282318150213051203210a152a271213051203210a183823021303210815021505130)) = box11439_1_gram17_run0 := by decide +kernel

private theorem box11439_1_gram17_run : box11439_1_gram16_left.bind (run row11439Orientation.signs 19 0x8732703282318150213051203210a152a271213051203210a183823021303210815021505130) = box11439_1_gram17_run0 :=
  box11439_1_gram17_run0_eq

private def box11439_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram17_run0 0 0 3 10 (-180796002362037) false).map Grid.toRows)
private def box11439_1_gram17_left : Option (Grid 12) := box11439_1_gram17_leftRows.map Grid.ofRows
private theorem box11439_1_gram17_left_eq : splitChild? row11439Orientation.signs box11439_1_gram17_run0 0 0 3 10 (-180796002362037) false = box11439_1_gram17_left := by decide +kernel

private def box11439_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram17_run0 0 0 3 10 (-180796002362037) true).map Grid.toRows)
private def box11439_1_gram17_right : Option (Grid 12) := box11439_1_gram17_rightRows.map Grid.ofRows
private theorem box11439_1_gram17_right_eq : splitChild? row11439Orientation.signs box11439_1_gram17_run0 0 0 3 10 (-180796002362037) true = box11439_1_gram17_right := by decide +kernel

private def box11439_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram17_left.bind (run row11439Orientation.signs 12 0x21306120321060722150a18351837083817282a587a385a3))).map Grid.toRows)
private def box11439_1_gram18_run0 : Option (Grid 12) := box11439_1_gram18_run0Rows.map Grid.ofRows
private theorem box11439_1_gram18_run0_eq : (box11439_1_gram17_left.bind (run row11439Orientation.signs 12 0x21306120321060722150a18351837083817282a587a385a3)) = box11439_1_gram18_run0 := by decide +kernel

private theorem box11439_1_gram18_run : box11439_1_gram17_left.bind (run row11439Orientation.signs 12 0x21306120321060722150a18351837083817282a587a385a3) = box11439_1_gram18_run0 :=
  box11439_1_gram18_run0_eq

private def box11439_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram18_run0 0 0 3 5 (-81775185513550) false).map Grid.toRows)
private def box11439_1_gram18_left : Option (Grid 12) := box11439_1_gram18_leftRows.map Grid.ofRows
private theorem box11439_1_gram18_left_eq : splitChild? row11439Orientation.signs box11439_1_gram18_run0 0 0 3 5 (-81775185513550) false = box11439_1_gram18_left := by decide +kernel

private def box11439_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram18_run0 0 0 3 5 (-81775185513550) true).map Grid.toRows)
private def box11439_1_gram18_right : Option (Grid 12) := box11439_1_gram18_rightRows.map Grid.ofRows
private theorem box11439_1_gram18_right_eq : splitChild? row11439Orientation.signs box11439_1_gram18_run0 0 0 3 5 (-81775185513550) true = box11439_1_gram18_right := by decide +kernel

private def box11439_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram18_left.bind (run row11439Orientation.signs 8 0x8530852053a882a585a38073a2718530))).map Grid.toRows)
private def box11439_1_gram19_run0 : Option (Grid 12) := box11439_1_gram19_run0Rows.map Grid.ofRows
private theorem box11439_1_gram19_run0_eq : (box11439_1_gram18_left.bind (run row11439Orientation.signs 8 0x8530852053a882a585a38073a2718530)) = box11439_1_gram19_run0 := by decide +kernel

private theorem box11439_1_gram19_run : box11439_1_gram18_left.bind (run row11439Orientation.signs 8 0x8530852053a882a585a38073a2718530) = box11439_1_gram19_run0 :=
  box11439_1_gram19_run0_eq

def box11439_1_gram19 : Tree 12 := .close 8 0x8530852053a882a585a38073a2718530
private theorem box11439_1_gram19_checked : box11439_1_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram19_run (by decide +kernel)

private def box11439_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram18_right.bind (run row11439Orientation.signs 23 0x31828132823121502130321082a65183a2538672873276a1823171302130321082a585a3a7537053617221505130))).map Grid.toRows)
private def box11439_1_gram20_run0 : Option (Grid 12) := box11439_1_gram20_run0Rows.map Grid.ofRows
private theorem box11439_1_gram20_run0_eq : (box11439_1_gram18_right.bind (run row11439Orientation.signs 23 0x31828132823121502130321082a65183a2538672873276a1823171302130321082a585a3a7537053617221505130)) = box11439_1_gram20_run0 := by decide +kernel

private theorem box11439_1_gram20_run : box11439_1_gram18_right.bind (run row11439Orientation.signs 23 0x31828132823121502130321082a65183a2538672873276a1823171302130321082a585a3a7537053617221505130) = box11439_1_gram20_run0 :=
  box11439_1_gram20_run0_eq

def box11439_1_gram20 : Tree 12 := .close 23 0x31828132823121502130321082a65183a2538672873276a1823171302130321082a585a3a7537053617221505130
private theorem box11439_1_gram20_checked : box11439_1_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram20_run (by decide +kernel)

def box11439_1_gram18 : Tree 12 := .split 12 0x21306120321060722150a18351837083817282a587a385a3 3 5 (-81775185513550) box11439_1_gram19 box11439_1_gram20
private theorem box11439_1_gram18_checked : box11439_1_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram18_run box11439_1_gram18_left_eq box11439_1_gram18_right_eq box11439_1_gram19_checked box11439_1_gram20_checked

private def box11439_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram17_right.bind (run row11439Orientation.signs 32 0x52a1a24151a0a45021305120321021a5a15242a140a1a251a051402151a0a450a150215021305120321021a5a04340a1a241432151a0425021303210a04340a14321425021505183a073a15240a1a271a7808150708587a385a3a183a073a753a052a271))).map Grid.toRows)
private def box11439_1_gram21_run0 : Option (Grid 12) := box11439_1_gram21_run0Rows.map Grid.ofRows
private theorem box11439_1_gram21_run0_eq : (box11439_1_gram17_right.bind (run row11439Orientation.signs 32 0x52a1a24151a0a45021305120321021a5a15242a140a1a251a051402151a0a450a150215021305120321021a5a04340a1a241432151a0425021303210a04340a14321425021505183a073a15240a1a271a7808150708587a385a3a183a073a753a052a271)) = box11439_1_gram21_run0 := by decide +kernel

private def box11439_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram21_run0.bind (run row11439Orientation.signs 18 0x52a1a24151a0a45021305120321021a5a15242a140a1a251a051402151a0a450a1502150))).map Grid.toRows)
private def box11439_1_gram21_run32 : Option (Grid 12) := box11439_1_gram21_run32Rows.map Grid.ofRows
private theorem box11439_1_gram21_run32_eq : (box11439_1_gram21_run0.bind (run row11439Orientation.signs 18 0x52a1a24151a0a45021305120321021a5a15242a140a1a251a051402151a0a450a1502150)) = box11439_1_gram21_run32 := by decide +kernel

private theorem box11439_1_gram21_run : box11439_1_gram17_right.bind (run row11439Orientation.signs 50 0x52a1a24151a0a45021305120321021a5a15242a140a1a251a051402151a0a450a150215021305120321021a5a04340a1a241432151a0425021303210a04340a14321425021505183a073a15240a1a271a7808150708587a385a3a183a073a753a052a271) = box11439_1_gram21_run32 :=
  run_from_eq row11439Orientation.signs 32 18 0x52a1a24151a0a45021305120321021a5a15242a140a1a251a051402151a0a450a150215021305120321021a5a04340a1a241432151a0425021303210a04340a14321425021505183a073a15240a1a271a7808150708587a385a3a183a073a753a052a271 box11439_1_gram21_run0_eq (box11439_1_gram21_run32_eq)

def box11439_1_gram21 : Tree 12 := .close 50 0x52a1a24151a0a45021305120321021a5a15242a140a1a251a051402151a0a450a150215021305120321021a5a04340a1a241432151a0425021303210a04340a14321425021505183a073a15240a1a271a7808150708587a385a3a183a073a753a052a271
private theorem box11439_1_gram21_checked : box11439_1_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram21_run (by decide +kernel)

def box11439_1_gram17 : Tree 12 := .split 19 0x8732703282318150213051203210a152a271213051203210a183823021303210815021505130 3 10 (-180796002362037) box11439_1_gram18 box11439_1_gram21
private theorem box11439_1_gram17_checked : box11439_1_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram17_run box11439_1_gram17_left_eq box11439_1_gram17_right_eq box11439_1_gram18_checked box11439_1_gram21_checked

private def box11439_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18370534053815021505130))).map Grid.toRows)
private def box11439_1_gram22_run0 : Option (Grid 12) := box11439_1_gram22_run0Rows.map Grid.ofRows
private theorem box11439_1_gram22_run0_eq : (box11439_1_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18370534053815021505130)) = box11439_1_gram22_run0 := by decide +kernel

private theorem box11439_1_gram22_run : box11439_1_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18370534053815021505130) = box11439_1_gram22_run0 :=
  box11439_1_gram22_run0_eq

private def box11439_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram22_run0 0 0 3 10 (-180796002362037) false).map Grid.toRows)
private def box11439_1_gram22_left : Option (Grid 12) := box11439_1_gram22_leftRows.map Grid.ofRows
private theorem box11439_1_gram22_left_eq : splitChild? row11439Orientation.signs box11439_1_gram22_run0 0 0 3 10 (-180796002362037) false = box11439_1_gram22_left := by decide +kernel

private def box11439_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram22_run0 0 0 3 10 (-180796002362037) true).map Grid.toRows)
private def box11439_1_gram22_right : Option (Grid 12) := box11439_1_gram22_rightRows.map Grid.ofRows
private theorem box11439_1_gram22_right_eq : splitChild? row11439Orientation.signs box11439_1_gram22_run0 0 0 3 10 (-180796002362037) true = box11439_1_gram22_right := by decide +kernel

private def box11439_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram22_left.bind (run row11439Orientation.signs 26 0x321063a44321425021306420321040a182714250823021303210a073607240a1215061a3a18351837083815087a385a3a073a753))).map Grid.toRows)
private def box11439_1_gram23_run0 : Option (Grid 12) := box11439_1_gram23_run0Rows.map Grid.ofRows
private theorem box11439_1_gram23_run0_eq : (box11439_1_gram22_left.bind (run row11439Orientation.signs 26 0x321063a44321425021306420321040a182714250823021303210a073607240a1215061a3a18351837083815087a385a3a073a753)) = box11439_1_gram23_run0 := by decide +kernel

private theorem box11439_1_gram23_run : box11439_1_gram22_left.bind (run row11439Orientation.signs 26 0x321063a44321425021306420321040a182714250823021303210a073607240a1215061a3a18351837083815087a385a3a073a753) = box11439_1_gram23_run0 :=
  box11439_1_gram23_run0_eq

private def box11439_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram23_run0 0 0 3 5 (-81775185513550) false).map Grid.toRows)
private def box11439_1_gram23_left : Option (Grid 12) := box11439_1_gram23_leftRows.map Grid.ofRows
private theorem box11439_1_gram23_left_eq : splitChild? row11439Orientation.signs box11439_1_gram23_run0 0 0 3 5 (-81775185513550) false = box11439_1_gram23_left := by decide +kernel

private def box11439_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram23_run0 0 0 3 5 (-81775185513550) true).map Grid.toRows)
private def box11439_1_gram23_right : Option (Grid 12) := box11439_1_gram23_rightRows.map Grid.ofRows
private theorem box11439_1_gram23_right_eq : splitChild? row11439Orientation.signs box11439_1_gram23_run0 0 0 3 5 (-81775185513550) true = box11439_1_gram23_right := by decide +kernel

private def box11439_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530))).map Grid.toRows)
private def box11439_1_gram24_run0 : Option (Grid 12) := box11439_1_gram24_run0Rows.map Grid.ofRows
private theorem box11439_1_gram24_run0_eq : (box11439_1_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530)) = box11439_1_gram24_run0 := by decide +kernel

private theorem box11439_1_gram24_run : box11439_1_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530) = box11439_1_gram24_run0 :=
  box11439_1_gram24_run0_eq

def box11439_1_gram24 : Tree 12 := .close 6 0xa87585a3a783a75387538530
private theorem box11439_1_gram24_checked : box11439_1_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram24_run (by decide +kernel)

private def box11439_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram23_right.bind (run row11439Orientation.signs 32 0x852082a686536582805265a082a66385608563a4865365826532643265206420321060a882a663a4867276a1a2714321867082504250215064205183875380538172617276a140a121502130612082a585a35183a073a75370536032325021505130))).map Grid.toRows)
private def box11439_1_gram25_run0 : Option (Grid 12) := box11439_1_gram25_run0Rows.map Grid.ofRows
private theorem box11439_1_gram25_run0_eq : (box11439_1_gram23_right.bind (run row11439Orientation.signs 32 0x852082a686536582805265a082a66385608563a4865365826532643265206420321060a882a663a4867276a1a2714321867082504250215064205183875380538172617276a140a121502130612082a585a35183a073a75370536032325021505130)) = box11439_1_gram25_run0 := by decide +kernel

private def box11439_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram25_run0.bind (run row11439Orientation.signs 17 0x852082a686536582805265a082a66385608563a48653658265326432652064203210))).map Grid.toRows)
private def box11439_1_gram25_run32 : Option (Grid 12) := box11439_1_gram25_run32Rows.map Grid.ofRows
private theorem box11439_1_gram25_run32_eq : (box11439_1_gram25_run0.bind (run row11439Orientation.signs 17 0x852082a686536582805265a082a66385608563a48653658265326432652064203210)) = box11439_1_gram25_run32 := by decide +kernel

private theorem box11439_1_gram25_run : box11439_1_gram23_right.bind (run row11439Orientation.signs 49 0x852082a686536582805265a082a66385608563a4865365826532643265206420321060a882a663a4867276a1a2714321867082504250215064205183875380538172617276a140a121502130612082a585a35183a073a75370536032325021505130) = box11439_1_gram25_run32 :=
  run_from_eq row11439Orientation.signs 32 17 0x852082a686536582805265a082a66385608563a4865365826532643265206420321060a882a663a4867276a1a2714321867082504250215064205183875380538172617276a140a121502130612082a585a35183a073a75370536032325021505130 box11439_1_gram25_run0_eq (box11439_1_gram25_run32_eq)

def box11439_1_gram25 : Tree 12 := .close 49 0x852082a686536582805265a082a66385608563a4865365826532643265206420321060a882a663a4867276a1a2714321867082504250215064205183875380538172617276a140a121502130612082a585a35183a073a75370536032325021505130
private theorem box11439_1_gram25_checked : box11439_1_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram25_run (by decide +kernel)

def box11439_1_gram23 : Tree 12 := .split 26 0x321063a44321425021306420321040a182714250823021303210a073607240a1215061a3a18351837083815087a385a3a073a753 3 5 (-81775185513550) box11439_1_gram24 box11439_1_gram25
private theorem box11439_1_gram23_checked : box11439_1_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram23_run box11439_1_gram23_left_eq box11439_1_gram23_right_eq box11439_1_gram24_checked box11439_1_gram25_checked

private def box11439_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram22_right.bind (run row11439Orientation.signs 32 0x65a065808520652060a882a68053a043865260528231432185a065a0321060a882a686a421a48053a04365a2643242a1432185a084a0213064205310321063a421a4a04342a140a1a241432151a04250a150514021306420321021a4a04340a1a241432142502130321021a4a043607240a1435042502150a183518370838753a05240a1a27140314350815085a3a183a073a753))).map Grid.toRows)
private def box11439_1_gram26_run0 : Option (Grid 12) := box11439_1_gram26_run0Rows.map Grid.ofRows
private theorem box11439_1_gram26_run0_eq : (box11439_1_gram22_right.bind (run row11439Orientation.signs 32 0x65a065808520652060a882a68053a043865260528231432185a065a0321060a882a686a421a48053a04365a2643242a1432185a084a0213064205310321063a421a4a04342a140a1a241432151a04250a150514021306420321021a4a04340a1a241432142502130321021a4a043607240a1435042502150a183518370838753a05240a1a27140314350815085a3a183a073a753)) = box11439_1_gram26_run0 := by decide +kernel

private def box11439_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram26_run0.bind (run row11439Orientation.signs 32 0x65a065808520652060a882a68053a043865260528231432185a065a0321060a882a686a421a48053a04365a2643242a1432185a084a0213064205310321063a421a4a04342a140a1a241432151a04250a1505140))).map Grid.toRows)
private def box11439_1_gram26_run32 : Option (Grid 12) := box11439_1_gram26_run32Rows.map Grid.ofRows
private theorem box11439_1_gram26_run32_eq : (box11439_1_gram26_run0.bind (run row11439Orientation.signs 32 0x65a065808520652060a882a68053a043865260528231432185a065a0321060a882a686a421a48053a04365a2643242a1432185a084a0213064205310321063a421a4a04342a140a1a241432151a04250a1505140)) = box11439_1_gram26_run32 := by decide +kernel

private def box11439_1_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram26_run32.bind (run row11439Orientation.signs 10 0x65a065808520652060a882a68053a04386526052))).map Grid.toRows)
private def box11439_1_gram26_run64 : Option (Grid 12) := box11439_1_gram26_run64Rows.map Grid.ofRows
private theorem box11439_1_gram26_run64_eq : (box11439_1_gram26_run32.bind (run row11439Orientation.signs 10 0x65a065808520652060a882a68053a04386526052)) = box11439_1_gram26_run64 := by decide +kernel

private theorem box11439_1_gram26_run : box11439_1_gram22_right.bind (run row11439Orientation.signs 74 0x65a065808520652060a882a68053a043865260528231432185a065a0321060a882a686a421a48053a04365a2643242a1432185a084a0213064205310321063a421a4a04342a140a1a241432151a04250a150514021306420321021a4a04340a1a241432142502130321021a4a043607240a1435042502150a183518370838753a05240a1a27140314350815085a3a183a073a753) = box11439_1_gram26_run64 :=
  run_from_eq row11439Orientation.signs 32 42 0x65a065808520652060a882a68053a043865260528231432185a065a0321060a882a686a421a48053a04365a2643242a1432185a084a0213064205310321063a421a4a04342a140a1a241432151a04250a150514021306420321021a4a04340a1a241432142502130321021a4a043607240a1435042502150a183518370838753a05240a1a27140314350815085a3a183a073a753 box11439_1_gram26_run0_eq (run_from_eq row11439Orientation.signs 32 10 0x65a065808520652060a882a68053a043865260528231432185a065a0321060a882a686a421a48053a04365a2643242a1432185a084a0213064205310321063a421a4a04342a140a1a241432151a04250a1505140 box11439_1_gram26_run32_eq (box11439_1_gram26_run64_eq))

def box11439_1_gram26 : Tree 12 := .close 74 0x65a065808520652060a882a68053a043865260528231432185a065a0321060a882a686a421a48053a04365a2643242a1432185a084a0213064205310321063a421a4a04342a140a1a241432151a04250a150514021306420321021a4a04340a1a241432142502130321021a4a043607240a1435042502150a183518370838753a05240a1a27140314350815085a3a183a073a753
private theorem box11439_1_gram26_checked : box11439_1_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram26_run (by decide +kernel)

def box11439_1_gram22 : Tree 12 := .split 8 0xa052a271a18370534053815021505130 3 10 (-180796002362037) box11439_1_gram23 box11439_1_gram26
private theorem box11439_1_gram22_checked : box11439_1_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram22_run box11439_1_gram22_left_eq box11439_1_gram22_right_eq box11439_1_gram23_checked box11439_1_gram26_checked

def box11439_1_gram16 : Tree 12 := .split 2 0x85a34253 0 5 (85872992000666) box11439_1_gram17 box11439_1_gram22
private theorem box11439_1_gram16_checked : box11439_1_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram16_run box11439_1_gram16_left_eq box11439_1_gram16_right_eq box11439_1_gram17_checked box11439_1_gram22_checked

private def box11439_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram15_right.bind (run row11439Orientation.signs 12 0x405121305120321076a58230213032108573a75321505130))).map Grid.toRows)
private def box11439_1_gram27_run0 : Option (Grid 12) := box11439_1_gram27_run0Rows.map Grid.ofRows
private theorem box11439_1_gram27_run0_eq : (box11439_1_gram15_right.bind (run row11439Orientation.signs 12 0x405121305120321076a58230213032108573a75321505130)) = box11439_1_gram27_run0 := by decide +kernel

private theorem box11439_1_gram27_run : box11439_1_gram15_right.bind (run row11439Orientation.signs 12 0x405121305120321076a58230213032108573a75321505130) = box11439_1_gram27_run0 :=
  box11439_1_gram27_run0_eq

private def box11439_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram27_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box11439_1_gram27_left : Option (Grid 12) := box11439_1_gram27_leftRows.map Grid.ofRows
private theorem box11439_1_gram27_left_eq : splitChild? row11439Orientation.signs box11439_1_gram27_run0 0 0 0 5 (85872992000666) false = box11439_1_gram27_left := by decide +kernel

private def box11439_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram27_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box11439_1_gram27_right : Option (Grid 12) := box11439_1_gram27_rightRows.map Grid.ofRows
private theorem box11439_1_gram27_right_eq : splitChild? row11439Orientation.signs box11439_1_gram27_run0 0 0 0 5 (85872992000666) true = box11439_1_gram27_right := by decide +kernel

private def box11439_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_1_gram28_run0 : Option (Grid 12) := box11439_1_gram28_run0Rows.map Grid.ofRows
private theorem box11439_1_gram28_run0_eq : (box11439_1_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_1_gram28_run0 := by decide +kernel

private theorem box11439_1_gram28_run : box11439_1_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_1_gram28_run0 :=
  box11439_1_gram28_run0_eq

def box11439_1_gram28 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_1_gram28_checked : box11439_1_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram28_run (by decide +kernel)

private def box11439_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram27_right.bind (run row11439Orientation.signs 32 0x9385936563a4659395436582938264328231852092b682a6b276865353a863a5425392438143645265326571823185a084a02130321063a48143a04361726452a0527132924143212130321042534053a2439143403143212130612032104253432142503250215051304310))).map Grid.toRows)
private def box11439_1_gram29_run0 : Option (Grid 12) := box11439_1_gram29_run0Rows.map Grid.ofRows
private theorem box11439_1_gram29_run0_eq : (box11439_1_gram27_right.bind (run row11439Orientation.signs 32 0x9385936563a4659395436582938264328231852092b682a6b276865353a863a5425392438143645265326571823185a084a02130321063a48143a04361726452a0527132924143212130321042534053a2439143403143212130612032104253432142503250215051304310)) = box11439_1_gram29_run0 := by decide +kernel

private def box11439_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram29_run0.bind (run row11439Orientation.signs 22 0x9385936563a4659395436582938264328231852092b682a6b276865353a863a5425392438143645265326571))).map Grid.toRows)
private def box11439_1_gram29_run32 : Option (Grid 12) := box11439_1_gram29_run32Rows.map Grid.ofRows
private theorem box11439_1_gram29_run32_eq : (box11439_1_gram29_run0.bind (run row11439Orientation.signs 22 0x9385936563a4659395436582938264328231852092b682a6b276865353a863a5425392438143645265326571)) = box11439_1_gram29_run32 := by decide +kernel

private theorem box11439_1_gram29_run : box11439_1_gram27_right.bind (run row11439Orientation.signs 54 0x9385936563a4659395436582938264328231852092b682a6b276865353a863a5425392438143645265326571823185a084a02130321063a48143a04361726452a0527132924143212130321042534053a2439143403143212130612032104253432142503250215051304310) = box11439_1_gram29_run32 :=
  run_from_eq row11439Orientation.signs 32 22 0x9385936563a4659395436582938264328231852092b682a6b276865353a863a5425392438143645265326571823185a084a02130321063a48143a04361726452a0527132924143212130321042534053a2439143403143212130612032104253432142503250215051304310 box11439_1_gram29_run0_eq (box11439_1_gram29_run32_eq)

def box11439_1_gram29 : Tree 12 := .close 54 0x9385936563a4659395436582938264328231852092b682a6b276865353a863a5425392438143645265326571823185a084a02130321063a48143a04361726452a0527132924143212130321042534053a2439143403143212130612032104253432142503250215051304310
private theorem box11439_1_gram29_checked : box11439_1_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram29_run (by decide +kernel)

def box11439_1_gram27 : Tree 12 := .split 12 0x405121305120321076a58230213032108573a75321505130 0 5 (85872992000666) box11439_1_gram28 box11439_1_gram29
private theorem box11439_1_gram27_checked : box11439_1_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram27_run box11439_1_gram27_left_eq box11439_1_gram27_right_eq box11439_1_gram28_checked box11439_1_gram29_checked

def box11439_1_gram15 : Tree 12 := .split 5 0x6072708393a887a3a753 3 5 (-59410368418913) box11439_1_gram16 box11439_1_gram27
private theorem box11439_1_gram15_checked : box11439_1_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram15_run box11439_1_gram15_left_eq box11439_1_gram15_right_eq box11439_1_gram16_checked box11439_1_gram27_checked

private theorem box11439_1_gram30_run : box11439_1_gram14_right.bind (run row11439Orientation.signs 0 0x0) = box11439_1_gram14_right :=
  run_from_zero row11439Orientation.signs 0 box11439_1_gram14_right

private def box11439_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram14_right 0 0 3 5 (-59410368418913) false).map Grid.toRows)
private def box11439_1_gram30_left : Option (Grid 12) := box11439_1_gram30_leftRows.map Grid.ofRows
private theorem box11439_1_gram30_left_eq : splitChild? row11439Orientation.signs box11439_1_gram14_right 0 0 3 5 (-59410368418913) false = box11439_1_gram30_left := by decide +kernel

private def box11439_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram14_right 0 0 3 5 (-59410368418913) true).map Grid.toRows)
private def box11439_1_gram30_right : Option (Grid 12) := box11439_1_gram30_rightRows.map Grid.ofRows
private theorem box11439_1_gram30_right_eq : splitChild? row11439Orientation.signs box11439_1_gram14_right 0 0 3 5 (-59410368418913) true = box11439_1_gram30_right := by decide +kernel

private def box11439_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram30_left.bind (run row11439Orientation.signs 5 0x7083875385a3a7534253))).map Grid.toRows)
private def box11439_1_gram31_run0 : Option (Grid 12) := box11439_1_gram31_run0Rows.map Grid.ofRows
private theorem box11439_1_gram31_run0_eq : (box11439_1_gram30_left.bind (run row11439Orientation.signs 5 0x7083875385a3a7534253)) = box11439_1_gram31_run0 := by decide +kernel

private theorem box11439_1_gram31_run : box11439_1_gram30_left.bind (run row11439Orientation.signs 5 0x7083875385a3a7534253) = box11439_1_gram31_run0 :=
  box11439_1_gram31_run0_eq

private def box11439_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram31_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box11439_1_gram31_left : Option (Grid 12) := box11439_1_gram31_leftRows.map Grid.ofRows
private theorem box11439_1_gram31_left_eq : splitChild? row11439Orientation.signs box11439_1_gram31_run0 0 0 0 5 (85872992000666) false = box11439_1_gram31_left := by decide +kernel

private def box11439_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram31_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box11439_1_gram31_right : Option (Grid 12) := box11439_1_gram31_rightRows.map Grid.ofRows
private theorem box11439_1_gram31_right_eq : splitChild? row11439Orientation.signs box11439_1_gram31_run0 0 0 0 5 (85872992000666) true = box11439_1_gram31_right := by decide +kernel

private def box11439_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram31_left.bind (run row11439Orientation.signs 32 0x10a3a043a052a342a14242a150a140a1a251a2413241432143a051a04250a150a130213051203210a07370a140a1a710a073a152a0527032a271a780213051203210a183a073a152a05287327032a27182508150213051203210a2738271823021303210a183815021505130))).map Grid.toRows)
private def box11439_1_gram32_run0 : Option (Grid 12) := box11439_1_gram32_run0Rows.map Grid.ofRows
private theorem box11439_1_gram32_run0_eq : (box11439_1_gram31_left.bind (run row11439Orientation.signs 32 0x10a3a043a052a342a14242a150a140a1a251a2413241432143a051a04250a150a130213051203210a07370a140a1a710a073a152a0527032a271a780213051203210a183a073a152a05287327032a27182508150213051203210a2738271823021303210a183815021505130)) = box11439_1_gram32_run0 := by decide +kernel

private def box11439_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram32_run0.bind (run row11439Orientation.signs 22 0x10a3a043a052a342a14242a150a140a1a251a2413241432143a051a04250a150a130213051203210a07370a1))).map Grid.toRows)
private def box11439_1_gram32_run32 : Option (Grid 12) := box11439_1_gram32_run32Rows.map Grid.ofRows
private theorem box11439_1_gram32_run32_eq : (box11439_1_gram32_run0.bind (run row11439Orientation.signs 22 0x10a3a043a052a342a14242a150a140a1a251a2413241432143a051a04250a150a130213051203210a07370a1)) = box11439_1_gram32_run32 := by decide +kernel

private theorem box11439_1_gram32_run : box11439_1_gram31_left.bind (run row11439Orientation.signs 54 0x10a3a043a052a342a14242a150a140a1a251a2413241432143a051a04250a150a130213051203210a07370a140a1a710a073a152a0527032a271a780213051203210a183a073a152a05287327032a27182508150213051203210a2738271823021303210a183815021505130) = box11439_1_gram32_run32 :=
  run_from_eq row11439Orientation.signs 32 22 0x10a3a043a052a342a14242a150a140a1a251a2413241432143a051a04250a150a130213051203210a07370a140a1a710a073a152a0527032a271a780213051203210a183a073a152a05287327032a27182508150213051203210a2738271823021303210a183815021505130 box11439_1_gram32_run0_eq (box11439_1_gram32_run32_eq)

def box11439_1_gram32 : Tree 12 := .close 54 0x10a3a043a052a342a14242a150a140a1a251a2413241432143a051a04250a150a130213051203210a07370a140a1a710a073a152a0527032a271a780213051203210a183a073a152a05287327032a27182508150213051203210a2738271823021303210a183815021505130
private theorem box11439_1_gram32_checked : box11439_1_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram32_run (by decide +kernel)

private def box11439_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram31_right.bind (run row11439Orientation.signs 24 0xa780a052a271a780a073a052a271a24142504031435040314350403143502150a1835183705340534031435081505130))).map Grid.toRows)
private def box11439_1_gram33_run0 : Option (Grid 12) := box11439_1_gram33_run0Rows.map Grid.ofRows
private theorem box11439_1_gram33_run0_eq : (box11439_1_gram31_right.bind (run row11439Orientation.signs 24 0xa780a052a271a780a073a052a271a24142504031435040314350403143502150a1835183705340534031435081505130)) = box11439_1_gram33_run0 := by decide +kernel

private theorem box11439_1_gram33_run : box11439_1_gram31_right.bind (run row11439Orientation.signs 24 0xa780a052a271a780a073a052a271a24142504031435040314350403143502150a1835183705340534031435081505130) = box11439_1_gram33_run0 :=
  box11439_1_gram33_run0_eq

private def box11439_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram33_run0 0 0 3 10 (-133334497181353) false).map Grid.toRows)
private def box11439_1_gram33_left : Option (Grid 12) := box11439_1_gram33_leftRows.map Grid.ofRows
private theorem box11439_1_gram33_left_eq : splitChild? row11439Orientation.signs box11439_1_gram33_run0 0 0 3 10 (-133334497181353) false = box11439_1_gram33_left := by decide +kernel

private def box11439_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram33_run0 0 0 3 10 (-133334497181353) true).map Grid.toRows)
private def box11439_1_gram33_right : Option (Grid 12) := box11439_1_gram33_rightRows.map Grid.ofRows
private theorem box11439_1_gram33_right_eq : splitChild? row11439Orientation.signs box11439_1_gram33_run0 0 0 3 10 (-133334497181353) true = box11439_1_gram33_right := by decide +kernel

private def box11439_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram33_left.bind (run row11439Orientation.signs 28 0x432143a042502130321021a440a342534053a043a27143a0435042502150a1835183a073a05240a1a271a780815087a385a3a183a073a753))).map Grid.toRows)
private def box11439_1_gram34_run0 : Option (Grid 12) := box11439_1_gram34_run0Rows.map Grid.ofRows
private theorem box11439_1_gram34_run0_eq : (box11439_1_gram33_left.bind (run row11439Orientation.signs 28 0x432143a042502130321021a440a342534053a043a27143a0435042502150a1835183a073a05240a1a271a780815087a385a3a183a073a753)) = box11439_1_gram34_run0 := by decide +kernel

private theorem box11439_1_gram34_run : box11439_1_gram33_left.bind (run row11439Orientation.signs 28 0x432143a042502130321021a440a342534053a043a27143a0435042502150a1835183a073a05240a1a271a780815087a385a3a183a073a753) = box11439_1_gram34_run0 :=
  box11439_1_gram34_run0_eq

def box11439_1_gram34 : Tree 12 := .close 28 0x432143a042502130321021a440a342534053a043a27143a0435042502150a1835183a073a05240a1a271a780815087a385a3a183a073a753
private theorem box11439_1_gram34_checked : box11439_1_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram34_run (by decide +kernel)

private def box11439_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram33_right.bind (run row11439Orientation.signs 9 0xa71070a870a3a183a073a753a052a271a130))).map Grid.toRows)
private def box11439_1_gram35_run0 : Option (Grid 12) := box11439_1_gram35_run0Rows.map Grid.ofRows
private theorem box11439_1_gram35_run0_eq : (box11439_1_gram33_right.bind (run row11439Orientation.signs 9 0xa71070a870a3a183a073a753a052a271a130)) = box11439_1_gram35_run0 := by decide +kernel

private theorem box11439_1_gram35_run : box11439_1_gram33_right.bind (run row11439Orientation.signs 9 0xa71070a870a3a183a073a753a052a271a130) = box11439_1_gram35_run0 :=
  box11439_1_gram35_run0_eq

def box11439_1_gram35 : Tree 12 := .close 9 0xa71070a870a3a183a073a753a052a271a130
private theorem box11439_1_gram35_checked : box11439_1_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram35_run (by decide +kernel)

def box11439_1_gram33 : Tree 12 := .split 24 0xa780a052a271a780a073a052a271a24142504031435040314350403143502150a1835183705340534031435081505130 3 10 (-133334497181353) box11439_1_gram34 box11439_1_gram35
private theorem box11439_1_gram33_checked : box11439_1_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram33_run box11439_1_gram33_left_eq box11439_1_gram33_right_eq box11439_1_gram34_checked box11439_1_gram35_checked

def box11439_1_gram31 : Tree 12 := .split 5 0x7083875385a3a7534253 0 5 (85872992000666) box11439_1_gram32 box11439_1_gram33
private theorem box11439_1_gram31_checked : box11439_1_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram31_run box11439_1_gram31_left_eq box11439_1_gram31_right_eq box11439_1_gram32_checked box11439_1_gram33_checked

private def box11439_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram30_right.bind (run row11439Orientation.signs 12 0xa273405151203210213032102130321085a3a75321505130))).map Grid.toRows)
private def box11439_1_gram36_run0 : Option (Grid 12) := box11439_1_gram36_run0Rows.map Grid.ofRows
private theorem box11439_1_gram36_run0_eq : (box11439_1_gram30_right.bind (run row11439Orientation.signs 12 0xa273405151203210213032102130321085a3a75321505130)) = box11439_1_gram36_run0 := by decide +kernel

private theorem box11439_1_gram36_run : box11439_1_gram30_right.bind (run row11439Orientation.signs 12 0xa273405151203210213032102130321085a3a75321505130) = box11439_1_gram36_run0 :=
  box11439_1_gram36_run0_eq

private def box11439_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram36_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box11439_1_gram36_left : Option (Grid 12) := box11439_1_gram36_leftRows.map Grid.ofRows
private theorem box11439_1_gram36_left_eq : splitChild? row11439Orientation.signs box11439_1_gram36_run0 0 0 0 5 (85872992000666) false = box11439_1_gram36_left := by decide +kernel

private def box11439_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram36_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box11439_1_gram36_right : Option (Grid 12) := box11439_1_gram36_rightRows.map Grid.ofRows
private theorem box11439_1_gram36_right_eq : splitChild? row11439Orientation.signs box11439_1_gram36_run0 0 0 0 5 (85872992000666) true = box11439_1_gram36_right := by decide +kernel

private def box11439_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram36_left.bind (run row11439Orientation.signs 8 0x312032a5a24343214250215051305320))).map Grid.toRows)
private def box11439_1_gram37_run0 : Option (Grid 12) := box11439_1_gram37_run0Rows.map Grid.ofRows
private theorem box11439_1_gram37_run0_eq : (box11439_1_gram36_left.bind (run row11439Orientation.signs 8 0x312032a5a24343214250215051305320)) = box11439_1_gram37_run0 := by decide +kernel

private theorem box11439_1_gram37_run : box11439_1_gram36_left.bind (run row11439Orientation.signs 8 0x312032a5a24343214250215051305320) = box11439_1_gram37_run0 :=
  box11439_1_gram37_run0_eq

def box11439_1_gram37 : Tree 12 := .close 8 0x312032a5a24343214250215051305320
private theorem box11439_1_gram37_checked : box11439_1_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box11439_1_gram37_run (by decide +kernel)

private def box11439_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram36_right.bind (run row11439Orientation.signs 27 0xa05151a0a150a1305120a043a152a05240a14321a13021303210a1834253a243a043a152a05240514321435042503250815021505130))).map Grid.toRows)
private def box11439_1_gram38_run0 : Option (Grid 12) := box11439_1_gram38_run0Rows.map Grid.ofRows
private theorem box11439_1_gram38_run0_eq : (box11439_1_gram36_right.bind (run row11439Orientation.signs 27 0xa05151a0a150a1305120a043a152a05240a14321a13021303210a1834253a243a043a152a05240514321435042503250815021505130)) = box11439_1_gram38_run0 := by decide +kernel

private theorem box11439_1_gram38_run : box11439_1_gram36_right.bind (run row11439Orientation.signs 27 0xa05151a0a150a1305120a043a152a05240a14321a13021303210a1834253a243a043a152a05240514321435042503250815021505130) = box11439_1_gram38_run0 :=
  box11439_1_gram38_run0_eq

def box11439_1_gram38 : Tree 12 := .close 27 0xa05151a0a150a1305120a043a152a05240a14321a13021303210a1834253a243a043a152a05240514321435042503250815021505130
private theorem box11439_1_gram38_checked : box11439_1_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box11439_1_gram38_run (by decide +kernel)

def box11439_1_gram36 : Tree 12 := .split 12 0xa273405151203210213032102130321085a3a75321505130 0 5 (85872992000666) box11439_1_gram37 box11439_1_gram38
private theorem box11439_1_gram36_checked : box11439_1_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram36_run box11439_1_gram36_left_eq box11439_1_gram36_right_eq box11439_1_gram37_checked box11439_1_gram38_checked

def box11439_1_gram30 : Tree 12 := .split 0 0x0 3 5 (-59410368418913) box11439_1_gram31 box11439_1_gram36
private theorem box11439_1_gram30_checked : box11439_1_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram30_run box11439_1_gram30_left_eq box11439_1_gram30_right_eq box11439_1_gram31_checked box11439_1_gram36_checked

def box11439_1_gram14 : Tree 12 := .split 0 0x0 3 10 (-157065249771695) box11439_1_gram15 box11439_1_gram30
private theorem box11439_1_gram14_checked : box11439_1_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram14_run box11439_1_gram14_left_eq box11439_1_gram14_right_eq box11439_1_gram15_checked box11439_1_gram30_checked

def box11439_1_gram12 : Tree 12 := .split 0 0x0 0 5 (62142239410324) box11439_1_gram13 box11439_1_gram14
private theorem box11439_1_gram12_checked : box11439_1_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11439_1_gram12_run box11439_1_gram12_left_eq box11439_1_gram12_right_eq box11439_1_gram13_checked box11439_1_gram14_checked

def box11439_1_gram2 : Tree 12 := .split 0 0x0 3 5 (-104140002608186) box11439_1_gram3 box11439_1_gram12
theorem box11439_1_gram2_checked : box11439_1_gram2.checkToFrom row11439Orientation.signs (fun _ => false) box11439_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11439_1_gram2_run box11439_1_gram2_left_eq box11439_1_gram2_right_eq box11439_1_gram3_checked box11439_1_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
