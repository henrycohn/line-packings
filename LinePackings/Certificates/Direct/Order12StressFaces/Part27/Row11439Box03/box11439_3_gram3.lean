module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box03.Bounds

/-! # Gram checks for row 11439 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram2_left.bind (run row11439Orientation.signs 7 0x4031432040314320403143204253))).map Grid.toRows)
private def box11439_3_gram3_run0 : Option (Grid 12) := box11439_3_gram3_run0Rows.map Grid.ofRows
private theorem box11439_3_gram3_run0_eq : (box11439_3_gram2_left.bind (run row11439Orientation.signs 7 0x4031432040314320403143204253)) = box11439_3_gram3_run0 := by decide +kernel

private theorem box11439_3_gram3_run : box11439_3_gram2_left.bind (run row11439Orientation.signs 7 0x4031432040314320403143204253) = box11439_3_gram3_run0 :=
  box11439_3_gram3_run0_eq

private def box11439_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram3_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box11439_3_gram3_left : Option (Grid 12) := box11439_3_gram3_leftRows.map Grid.ofRows
private theorem box11439_3_gram3_left_eq : splitChild? row11439Orientation.signs box11439_3_gram3_run0 0 0 0 5 (63937605559042) false = box11439_3_gram3_left := by decide +kernel

private def box11439_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram3_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box11439_3_gram3_right : Option (Grid 12) := box11439_3_gram3_rightRows.map Grid.ofRows
private theorem box11439_3_gram3_right_eq : splitChild? row11439Orientation.signs box11439_3_gram3_run0 0 0 0 5 (63937605559042) true = box11439_3_gram3_right := by decide +kernel

private def box11439_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram3_left.bind (run row11439Orientation.signs 17 0x705181508230213051203210a1547032213051203210213032102130321021505310))).map Grid.toRows)
private def box11439_3_gram4_run0 : Option (Grid 12) := box11439_3_gram4_run0Rows.map Grid.ofRows
private theorem box11439_3_gram4_run0_eq : (box11439_3_gram3_left.bind (run row11439Orientation.signs 17 0x705181508230213051203210a1547032213051203210213032102130321021505310)) = box11439_3_gram4_run0 := by decide +kernel

private theorem box11439_3_gram4_run : box11439_3_gram3_left.bind (run row11439Orientation.signs 17 0x705181508230213051203210a1547032213051203210213032102130321021505310) = box11439_3_gram4_run0 :=
  box11439_3_gram4_run0_eq

private def box11439_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram4_run0 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box11439_3_gram4_left : Option (Grid 12) := box11439_3_gram4_leftRows.map Grid.ofRows
private theorem box11439_3_gram4_left_eq : splitChild? row11439Orientation.signs box11439_3_gram4_run0 0 0 3 10 (-158156286363845) false = box11439_3_gram4_left := by decide +kernel

private def box11439_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram4_run0 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box11439_3_gram4_right : Option (Grid 12) := box11439_3_gram4_rightRows.map Grid.ofRows
private theorem box11439_3_gram4_right_eq : splitChild? row11439Orientation.signs box11439_3_gram4_run0 0 0 3 10 (-158156286363845) true = box11439_3_gram4_right := by decide +kernel

private def box11439_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram4_left.bind (run row11439Orientation.signs 3 0xa183815085a3))).map Grid.toRows)
private def box11439_3_gram5_run0 : Option (Grid 12) := box11439_3_gram5_run0Rows.map Grid.ofRows
private theorem box11439_3_gram5_run0_eq : (box11439_3_gram4_left.bind (run row11439Orientation.signs 3 0xa183815085a3)) = box11439_3_gram5_run0 := by decide +kernel

private theorem box11439_3_gram5_run : box11439_3_gram4_left.bind (run row11439Orientation.signs 3 0xa183815085a3) = box11439_3_gram5_run0 :=
  box11439_3_gram5_run0_eq

private def box11439_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram5_run0 0 0 3 5 (-140038457971449) false).map Grid.toRows)
private def box11439_3_gram5_left : Option (Grid 12) := box11439_3_gram5_leftRows.map Grid.ofRows
private theorem box11439_3_gram5_left_eq : splitChild? row11439Orientation.signs box11439_3_gram5_run0 0 0 3 5 (-140038457971449) false = box11439_3_gram5_left := by decide +kernel

private def box11439_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram5_run0 0 0 3 5 (-140038457971449) true).map Grid.toRows)
private def box11439_3_gram5_right : Option (Grid 12) := box11439_3_gram5_rightRows.map Grid.ofRows
private theorem box11439_3_gram5_right_eq : splitChild? row11439Orientation.signs box11439_3_gram5_run0 0 0 3 5 (-140038457971449) true = box11439_3_gram5_right := by decide +kernel

private def box11439_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram5_left.bind (run row11439Orientation.signs 10 0x538787a585a3a783875387328231815085305130))).map Grid.toRows)
private def box11439_3_gram6_run0 : Option (Grid 12) := box11439_3_gram6_run0Rows.map Grid.ofRows
private theorem box11439_3_gram6_run0_eq : (box11439_3_gram5_left.bind (run row11439Orientation.signs 10 0x538787a585a3a783875387328231815085305130)) = box11439_3_gram6_run0 := by decide +kernel

private theorem box11439_3_gram6_run : box11439_3_gram5_left.bind (run row11439Orientation.signs 10 0x538787a585a3a783875387328231815085305130) = box11439_3_gram6_run0 :=
  box11439_3_gram6_run0_eq

def box11439_3_gram6 : Tree 12 := .close 10 0x538787a585a3a783875387328231815085305130
private theorem box11439_3_gram6_checked : box11439_3_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram6_run (by decide +kernel)

private def box11439_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram5_right.bind (run row11439Orientation.signs 32 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783a083708380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a25172a5a783a0738753a152873285327032a2718231813072a5a783a183708380738753a15287328532a2718231815085a38073a7538753))).map Grid.toRows)
private def box11439_3_gram7_run0 : Option (Grid 12) := box11439_3_gram7_run0Rows.map Grid.ofRows
private theorem box11439_3_gram7_run0_eq : (box11439_3_gram5_right.bind (run row11439Orientation.signs 32 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783a083708380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a25172a5a783a0738753a152873285327032a2718231813072a5a783a183708380738753a15287328532a2718231815085a38073a7538753)) = box11439_3_gram7_run0 := by decide +kernel

private def box11439_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram7_run0.bind (run row11439Orientation.signs 32 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783a083708380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732))).map Grid.toRows)
private def box11439_3_gram7_run32 : Option (Grid 12) := box11439_3_gram7_run32Rows.map Grid.ofRows
private theorem box11439_3_gram7_run32_eq : (box11439_3_gram7_run0.bind (run row11439Orientation.signs 32 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783a083708380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732)) = box11439_3_gram7_run32 := by decide +kernel

private def box11439_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram7_run32.bind (run row11439Orientation.signs 24 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783))).map Grid.toRows)
private def box11439_3_gram7_run64 : Option (Grid 12) := box11439_3_gram7_run64Rows.map Grid.ofRows
private theorem box11439_3_gram7_run64_eq : (box11439_3_gram7_run32.bind (run row11439Orientation.signs 24 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783)) = box11439_3_gram7_run64 := by decide +kernel

private theorem box11439_3_gram7_run : box11439_3_gram5_right.bind (run row11439Orientation.signs 88 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783a083708380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a25172a5a783a0738753a152873285327032a2718231813072a5a783a183708380738753a15287328532a2718231815085a38073a7538753) = box11439_3_gram7_run64 :=
  run_from_eq row11439Orientation.signs 32 56 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783a083708380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a25172a5a783a0738753a152873285327032a2718231813072a5a783a183708380738753a15287328532a2718231815085a38073a7538753 box11439_3_gram7_run0_eq (run_from_eq row11439Orientation.signs 32 24 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783a083708380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732 box11439_3_gram7_run32_eq (box11439_3_gram7_run64_eq))

def box11439_3_gram7 : Tree 12 := .close 88 0x8721713021303210218782a572a5a78387538732853281327032a751823185a08130713021303210218782a572a5a783a083708380738753873285328271a071a75185a08130713072a5a783a0837083807387538732853270328271a07185a0813072a5a783a08380738753a1528732853270328271a071a25172a5a783a0738753a152873285327032a2718231813072a5a783a183708380738753a15287328532a2718231815085a38073a7538753
private theorem box11439_3_gram7_checked : box11439_3_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram7_run (by decide +kernel)

def box11439_3_gram5 : Tree 12 := .split 3 0xa183815085a3 3 5 (-140038457971449) box11439_3_gram6 box11439_3_gram7
private theorem box11439_3_gram5_checked : box11439_3_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram5_run box11439_3_gram5_left_eq box11439_3_gram5_right_eq box11439_3_gram6_checked box11439_3_gram7_checked

private def box11439_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram4_right.bind (run row11439Orientation.signs 32 0xa751a721713021305120321072a521a570a5a183a251a031a72121305120321081a7a37587a3a15287327032a271a7518231a7212130321021a5a183a152a271815085a3a183a073a753))).map Grid.toRows)
private def box11439_3_gram8_run0 : Option (Grid 12) := box11439_3_gram8_run0Rows.map Grid.ofRows
private theorem box11439_3_gram8_run0_eq : (box11439_3_gram4_right.bind (run row11439Orientation.signs 32 0xa751a721713021305120321072a521a570a5a183a251a031a72121305120321081a7a37587a3a15287327032a271a7518231a7212130321021a5a183a152a271815085a3a183a073a753)) = box11439_3_gram8_run0 := by decide +kernel

private def box11439_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram8_run0.bind (run row11439Orientation.signs 5 0xa751a721713021305120))).map Grid.toRows)
private def box11439_3_gram8_run32 : Option (Grid 12) := box11439_3_gram8_run32Rows.map Grid.ofRows
private theorem box11439_3_gram8_run32_eq : (box11439_3_gram8_run0.bind (run row11439Orientation.signs 5 0xa751a721713021305120)) = box11439_3_gram8_run32 := by decide +kernel

private theorem box11439_3_gram8_run : box11439_3_gram4_right.bind (run row11439Orientation.signs 37 0xa751a721713021305120321072a521a570a5a183a251a031a72121305120321081a7a37587a3a15287327032a271a7518231a7212130321021a5a183a152a271815085a3a183a073a753) = box11439_3_gram8_run32 :=
  run_from_eq row11439Orientation.signs 32 5 0xa751a721713021305120321072a521a570a5a183a251a031a72121305120321081a7a37587a3a15287327032a271a7518231a7212130321021a5a183a152a271815085a3a183a073a753 box11439_3_gram8_run0_eq (box11439_3_gram8_run32_eq)

def box11439_3_gram8 : Tree 12 := .close 37 0xa751a721713021305120321072a521a570a5a183a251a031a72121305120321081a7a37587a3a15287327032a271a7518231a7212130321021a5a183a152a271815085a3a183a073a753
private theorem box11439_3_gram8_checked : box11439_3_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram8_run (by decide +kernel)

def box11439_3_gram4 : Tree 12 := .split 17 0x705181508230213051203210a1547032213051203210213032102130321021505310 3 10 (-158156286363845) box11439_3_gram5 box11439_3_gram8
private theorem box11439_3_gram4_checked : box11439_3_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram4_run box11439_3_gram4_left_eq box11439_3_gram4_right_eq box11439_3_gram5_checked box11439_3_gram8_checked

private def box11439_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram3_right.bind (run row11439Orientation.signs 31 0x817242503240213082a5a2434031425032404310403142504310403182404310403184504250823043104031324043108753405340314350425085305310))).map Grid.toRows)
private def box11439_3_gram9_run0 : Option (Grid 12) := box11439_3_gram9_run0Rows.map Grid.ofRows
private theorem box11439_3_gram9_run0_eq : (box11439_3_gram3_right.bind (run row11439Orientation.signs 31 0x817242503240213082a5a2434031425032404310403142504310403182404310403184504250823043104031324043108753405340314350425085305310)) = box11439_3_gram9_run0 := by decide +kernel

private theorem box11439_3_gram9_run : box11439_3_gram3_right.bind (run row11439Orientation.signs 31 0x817242503240213082a5a2434031425032404310403142504310403182404310403184504250823043104031324043108753405340314350425085305310) = box11439_3_gram9_run0 :=
  box11439_3_gram9_run0_eq

private def box11439_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram9_run0 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box11439_3_gram9_left : Option (Grid 12) := box11439_3_gram9_leftRows.map Grid.ofRows
private theorem box11439_3_gram9_left_eq : splitChild? row11439Orientation.signs box11439_3_gram9_run0 0 0 3 10 (-158156286363845) false = box11439_3_gram9_left := by decide +kernel

private def box11439_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_3_gram9_run0 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box11439_3_gram9_right : Option (Grid 12) := box11439_3_gram9_rightRows.map Grid.ofRows
private theorem box11439_3_gram9_right_eq : splitChild? row11439Orientation.signs box11439_3_gram9_run0 0 0 3 10 (-158156286363845) true = box11439_3_gram9_right := by decide +kernel

private def box11439_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram9_left.bind (run row11439Orientation.signs 3 0x53a8a38585a3))).map Grid.toRows)
private def box11439_3_gram10_run0 : Option (Grid 12) := box11439_3_gram10_run0Rows.map Grid.ofRows
private theorem box11439_3_gram10_run0_eq : (box11439_3_gram9_left.bind (run row11439Orientation.signs 3 0x53a8a38585a3)) = box11439_3_gram10_run0 := by decide +kernel

private theorem box11439_3_gram10_run : box11439_3_gram9_left.bind (run row11439Orientation.signs 3 0x53a8a38585a3) = box11439_3_gram10_run0 :=
  box11439_3_gram10_run0_eq

def box11439_3_gram10 : Tree 12 := .close 3 0x53a8a38585a3
private theorem box11439_3_gram10_checked : box11439_3_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box11439_3_gram10_run (by decide +kernel)

private def box11439_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_3_gram9_right.bind (run row11439Orientation.signs 16 0x805282312130852081203210218782a587a385a3a753a2438231324021402130))).map Grid.toRows)
private def box11439_3_gram11_run0 : Option (Grid 12) := box11439_3_gram11_run0Rows.map Grid.ofRows
private theorem box11439_3_gram11_run0_eq : (box11439_3_gram9_right.bind (run row11439Orientation.signs 16 0x805282312130852081203210218782a587a385a3a753a2438231324021402130)) = box11439_3_gram11_run0 := by decide +kernel

private theorem box11439_3_gram11_run : box11439_3_gram9_right.bind (run row11439Orientation.signs 16 0x805282312130852081203210218782a587a385a3a753a2438231324021402130) = box11439_3_gram11_run0 :=
  box11439_3_gram11_run0_eq

def box11439_3_gram11 : Tree 12 := .close 16 0x805282312130852081203210218782a587a385a3a753a2438231324021402130
private theorem box11439_3_gram11_checked : box11439_3_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box11439_3_gram11_run (by decide +kernel)

def box11439_3_gram9 : Tree 12 := .split 31 0x817242503240213082a5a2434031425032404310403142504310403182404310403184504250823043104031324043108753405340314350425085305310 3 10 (-158156286363845) box11439_3_gram10 box11439_3_gram11
private theorem box11439_3_gram9_checked : box11439_3_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_3_gram9_run box11439_3_gram9_left_eq box11439_3_gram9_right_eq box11439_3_gram10_checked box11439_3_gram11_checked

def box11439_3_gram3 : Tree 12 := .split 7 0x4031432040314320403143204253 0 5 (63937605559042) box11439_3_gram4 box11439_3_gram9
theorem box11439_3_gram3_checked : box11439_3_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11439_3_gram3_run box11439_3_gram3_left_eq box11439_3_gram3_right_eq box11439_3_gram4_checked box11439_3_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
