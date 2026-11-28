module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.Bounds

/-! # Gram checks for row 11439 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram2_left.bind (run row11439Orientation.signs 9 0x403143204031432040314320425340314350))).map Grid.toRows)
private def box11439_0_gram3_run0 : Option (Grid 12) := box11439_0_gram3_run0Rows.map Grid.ofRows
private theorem box11439_0_gram3_run0_eq : (box11439_0_gram2_left.bind (run row11439Orientation.signs 9 0x403143204031432040314320425340314350)) = box11439_0_gram3_run0 := by decide +kernel

private theorem box11439_0_gram3_run : box11439_0_gram2_left.bind (run row11439Orientation.signs 9 0x403143204031432040314320425340314350) = box11439_0_gram3_run0 :=
  box11439_0_gram3_run0_eq

private def box11439_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram3_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11439_0_gram3_left : Option (Grid 12) := box11439_0_gram3_leftRows.map Grid.ofRows
private theorem box11439_0_gram3_left_eq : splitChild? row11439Orientation.signs box11439_0_gram3_run0 0 0 0 5 (61246738316794) false = box11439_0_gram3_left := by decide +kernel

private def box11439_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram3_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11439_0_gram3_right : Option (Grid 12) := box11439_0_gram3_rightRows.map Grid.ofRows
private theorem box11439_0_gram3_right_eq : splitChild? row11439Orientation.signs box11439_0_gram3_run0 0 0 0 5 (61246738316794) true = box11439_0_gram3_right := by decide +kernel

private def box11439_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram3_left.bind (run row11439Orientation.signs 19 0x512021303210a1838150823021305120321021303210a1542130512032102130321021505310))).map Grid.toRows)
private def box11439_0_gram4_run0 : Option (Grid 12) := box11439_0_gram4_run0Rows.map Grid.ofRows
private theorem box11439_0_gram4_run0_eq : (box11439_0_gram3_left.bind (run row11439Orientation.signs 19 0x512021303210a1838150823021305120321021303210a1542130512032102130321021505310)) = box11439_0_gram4_run0 := by decide +kernel

private theorem box11439_0_gram4_run : box11439_0_gram3_left.bind (run row11439Orientation.signs 19 0x512021303210a1838150823021305120321021303210a1542130512032102130321021505310) = box11439_0_gram4_run0 :=
  box11439_0_gram4_run0_eq

private def box11439_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram4_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box11439_0_gram4_left : Option (Grid 12) := box11439_0_gram4_leftRows.map Grid.ofRows
private theorem box11439_0_gram4_left_eq : splitChild? row11439Orientation.signs box11439_0_gram4_run0 0 0 3 10 (-156520458802562) false = box11439_0_gram4_left := by decide +kernel

private def box11439_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram4_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box11439_0_gram4_right : Option (Grid 12) := box11439_0_gram4_rightRows.map Grid.ofRows
private theorem box11439_0_gram4_right_eq : splitChild? row11439Orientation.signs box11439_0_gram4_run0 0 0 3 10 (-156520458802562) true = box11439_0_gram4_right := by decide +kernel

private def box11439_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram4_left.bind (run row11439Orientation.signs 15 0xa152a271a721a152a271a721a152a183a271815085a3a783a183a152a271))).map Grid.toRows)
private def box11439_0_gram5_run0 : Option (Grid 12) := box11439_0_gram5_run0Rows.map Grid.ofRows
private theorem box11439_0_gram5_run0_eq : (box11439_0_gram4_left.bind (run row11439Orientation.signs 15 0xa152a271a721a152a271a721a152a183a271815085a3a783a183a152a271)) = box11439_0_gram5_run0 := by decide +kernel

private theorem box11439_0_gram5_run : box11439_0_gram4_left.bind (run row11439Orientation.signs 15 0xa152a271a721a152a271a721a152a183a271815085a3a783a183a152a271) = box11439_0_gram5_run0 :=
  box11439_0_gram5_run0_eq

private def box11439_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram5_run0 0 0 3 5 (-142287938624629) false).map Grid.toRows)
private def box11439_0_gram5_left : Option (Grid 12) := box11439_0_gram5_leftRows.map Grid.ofRows
private theorem box11439_0_gram5_left_eq : splitChild? row11439Orientation.signs box11439_0_gram5_run0 0 0 3 5 (-142287938624629) false = box11439_0_gram5_left := by decide +kernel

private def box11439_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram5_run0 0 0 3 5 (-142287938624629) true).map Grid.toRows)
private def box11439_0_gram5_right : Option (Grid 12) := box11439_0_gram5_rightRows.map Grid.ofRows
private theorem box11439_0_gram5_right_eq : splitChild? row11439Orientation.signs box11439_0_gram5_run0 0 0 3 5 (-142287938624629) true = box11439_0_gram5_right := by decide +kernel

private def box11439_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram5_left.bind (run row11439Orientation.signs 8 0x218787a582a572a5a78585a387538530))).map Grid.toRows)
private def box11439_0_gram6_run0 : Option (Grid 12) := box11439_0_gram6_run0Rows.map Grid.ofRows
private theorem box11439_0_gram6_run0_eq : (box11439_0_gram5_left.bind (run row11439Orientation.signs 8 0x218787a582a572a5a78585a387538530)) = box11439_0_gram6_run0 := by decide +kernel

private theorem box11439_0_gram6_run : box11439_0_gram5_left.bind (run row11439Orientation.signs 8 0x218787a582a572a5a78585a387538530) = box11439_0_gram6_run0 :=
  box11439_0_gram6_run0_eq

def box11439_0_gram6 : Tree 12 := .close 8 0x218787a582a572a5a78585a387538530
private theorem box11439_0_gram6_checked : box11439_0_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram6_run (by decide +kernel)

private def box11439_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram5_right.bind (run row11439Orientation.signs 32 0x218782a572a5a785a7838753873285327132823185a0213032102187508782a572a57085a08380738753817287328532713270328271a071a72185a0813082a572a5a08380738753a1528732853270328271a071a751a251a721813072a5a183708380738753a152a052873285327032a271a7518231a721815072a585a3a753))).map Grid.toRows)
private def box11439_0_gram7_run0 : Option (Grid 12) := box11439_0_gram7_run0Rows.map Grid.ofRows
private theorem box11439_0_gram7_run0_eq : (box11439_0_gram5_right.bind (run row11439Orientation.signs 32 0x218782a572a5a785a7838753873285327132823185a0213032102187508782a572a57085a08380738753817287328532713270328271a071a72185a0813082a572a5a08380738753a1528732853270328271a071a751a251a721813072a5a183708380738753a152a052873285327032a271a7518231a721815072a585a3a753)) = box11439_0_gram7_run0 := by decide +kernel

private def box11439_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram7_run0.bind (run row11439Orientation.signs 32 0x218782a572a5a785a7838753873285327132823185a0213032102187508782a572a57085a08380738753817287328532713270328271a071a72185a0813082a5))).map Grid.toRows)
private def box11439_0_gram7_run32 : Option (Grid 12) := box11439_0_gram7_run32Rows.map Grid.ofRows
private theorem box11439_0_gram7_run32_eq : (box11439_0_gram7_run0.bind (run row11439Orientation.signs 32 0x218782a572a5a785a7838753873285327132823185a0213032102187508782a572a57085a08380738753817287328532713270328271a071a72185a0813082a5)) = box11439_0_gram7_run32 := by decide +kernel

private theorem box11439_0_gram7_run : box11439_0_gram5_right.bind (run row11439Orientation.signs 64 0x218782a572a5a785a7838753873285327132823185a0213032102187508782a572a57085a08380738753817287328532713270328271a071a72185a0813082a572a5a08380738753a1528732853270328271a071a751a251a721813072a5a183708380738753a152a052873285327032a271a7518231a721815072a585a3a753) = box11439_0_gram7_run32 :=
  run_from_eq row11439Orientation.signs 32 32 0x218782a572a5a785a7838753873285327132823185a0213032102187508782a572a57085a08380738753817287328532713270328271a071a72185a0813082a572a5a08380738753a1528732853270328271a071a751a251a721813072a5a183708380738753a152a052873285327032a271a7518231a721815072a585a3a753 box11439_0_gram7_run0_eq (box11439_0_gram7_run32_eq)

def box11439_0_gram7 : Tree 12 := .close 64 0x218782a572a5a785a7838753873285327132823185a0213032102187508782a572a57085a08380738753817287328532713270328271a071a72185a0813082a572a5a08380738753a1528732853270328271a071a751a251a721813072a5a183708380738753a152a052873285327032a271a7518231a721815072a585a3a753
private theorem box11439_0_gram7_checked : box11439_0_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram7_run (by decide +kernel)

def box11439_0_gram5 : Tree 12 := .split 15 0xa152a271a721a152a271a721a152a183a271815085a3a783a183a152a271 3 5 (-142287938624629) box11439_0_gram6 box11439_0_gram7
private theorem box11439_0_gram5_checked : box11439_0_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram5_run box11439_0_gram5_left_eq box11439_0_gram5_right_eq box11439_0_gram6_checked box11439_0_gram7_checked

private def box11439_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram4_right.bind (run row11439Orientation.signs 14 0xa375a7212130321021a5a183a152a271815085a3a183a753a152a271))).map Grid.toRows)
private def box11439_0_gram8_run0 : Option (Grid 12) := box11439_0_gram8_run0Rows.map Grid.ofRows
private theorem box11439_0_gram8_run0_eq : (box11439_0_gram4_right.bind (run row11439Orientation.signs 14 0xa375a7212130321021a5a183a152a271815085a3a183a753a152a271)) = box11439_0_gram8_run0 := by decide +kernel

private theorem box11439_0_gram8_run : box11439_0_gram4_right.bind (run row11439Orientation.signs 14 0xa375a7212130321021a5a183a152a271815085a3a183a753a152a271) = box11439_0_gram8_run0 :=
  box11439_0_gram8_run0_eq

def box11439_0_gram8 : Tree 12 := .close 14 0xa375a7212130321021a5a183a152a271815085a3a183a753a152a271
private theorem box11439_0_gram8_checked : box11439_0_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram8_run (by decide +kernel)

def box11439_0_gram4 : Tree 12 := .split 19 0x512021303210a1838150823021305120321021303210a1542130512032102130321021505310 3 10 (-156520458802562) box11439_0_gram5 box11439_0_gram8
private theorem box11439_0_gram4_checked : box11439_0_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram4_run box11439_0_gram4_left_eq box11439_0_gram4_right_eq box11439_0_gram5_checked box11439_0_gram8_checked

private def box11439_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram3_right.bind (run row11439Orientation.signs 23 0x82a5a243403184504250324043104031425082304310403132404310403142504310875340534031435085305310))).map Grid.toRows)
private def box11439_0_gram9_run0 : Option (Grid 12) := box11439_0_gram9_run0Rows.map Grid.ofRows
private theorem box11439_0_gram9_run0_eq : (box11439_0_gram3_right.bind (run row11439Orientation.signs 23 0x82a5a243403184504250324043104031425082304310403132404310403142504310875340534031435085305310)) = box11439_0_gram9_run0 := by decide +kernel

private theorem box11439_0_gram9_run : box11439_0_gram3_right.bind (run row11439Orientation.signs 23 0x82a5a243403184504250324043104031425082304310403132404310403142504310875340534031435085305310) = box11439_0_gram9_run0 :=
  box11439_0_gram9_run0_eq

private def box11439_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram9_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box11439_0_gram9_left : Option (Grid 12) := box11439_0_gram9_leftRows.map Grid.ofRows
private theorem box11439_0_gram9_left_eq : splitChild? row11439Orientation.signs box11439_0_gram9_run0 0 0 3 10 (-156520458802562) false = box11439_0_gram9_left := by decide +kernel

private def box11439_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram9_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box11439_0_gram9_right : Option (Grid 12) := box11439_0_gram9_rightRows.map Grid.ofRows
private theorem box11439_0_gram9_right_eq : splitChild? row11439Orientation.signs box11439_0_gram9_run0 0 0 3 10 (-156520458802562) true = box11439_0_gram9_right := by decide +kernel

private def box11439_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram9_left.bind (run row11439Orientation.signs 4 0x513053a8a38585a3))).map Grid.toRows)
private def box11439_0_gram10_run0 : Option (Grid 12) := box11439_0_gram10_run0Rows.map Grid.ofRows
private theorem box11439_0_gram10_run0_eq : (box11439_0_gram9_left.bind (run row11439Orientation.signs 4 0x513053a8a38585a3)) = box11439_0_gram10_run0 := by decide +kernel

private theorem box11439_0_gram10_run : box11439_0_gram9_left.bind (run row11439Orientation.signs 4 0x513053a8a38585a3) = box11439_0_gram10_run0 :=
  box11439_0_gram10_run0_eq

def box11439_0_gram10 : Tree 12 := .close 4 0x513053a8a38585a3
private theorem box11439_0_gram10_checked : box11439_0_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram10_run (by decide +kernel)

private def box11439_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram9_right.bind (run row11439Orientation.signs 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243817282402130))).map Grid.toRows)
private def box11439_0_gram11_run0 : Option (Grid 12) := box11439_0_gram11_run0Rows.map Grid.ofRows
private theorem box11439_0_gram11_run0_eq : (box11439_0_gram9_right.bind (run row11439Orientation.signs 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243817282402130)) = box11439_0_gram11_run0 := by decide +kernel

private theorem box11439_0_gram11_run : box11439_0_gram9_right.bind (run row11439Orientation.signs 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243817282402130) = box11439_0_gram11_run0 :=
  box11439_0_gram11_run0_eq

def box11439_0_gram11 : Tree 12 := .close 19 0x20a5a083a0435082a05280528231213081203210218782a587a385a3a753a243817282402130
private theorem box11439_0_gram11_checked : box11439_0_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram11_run (by decide +kernel)

def box11439_0_gram9 : Tree 12 := .split 23 0x82a5a243403184504250324043104031425082304310403132404310403142504310875340534031435085305310 3 10 (-156520458802562) box11439_0_gram10 box11439_0_gram11
private theorem box11439_0_gram9_checked : box11439_0_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram9_run box11439_0_gram9_left_eq box11439_0_gram9_right_eq box11439_0_gram10_checked box11439_0_gram11_checked

def box11439_0_gram3 : Tree 12 := .split 9 0x403143204031432040314320425340314350 0 5 (61246738316794) box11439_0_gram4 box11439_0_gram9
theorem box11439_0_gram3_checked : box11439_0_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram3_run box11439_0_gram3_left_eq box11439_0_gram3_right_eq box11439_0_gram4_checked box11439_0_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
