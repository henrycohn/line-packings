module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.Bounds

/-! # Gram checks for row 11439 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram2_left.bind (run row11439Orientation.signs 7 0x3241213043203241403143204253))).map Grid.toRows)
private def box11439_4_gram3_run0 : Option (Grid 12) := box11439_4_gram3_run0Rows.map Grid.ofRows
private theorem box11439_4_gram3_run0_eq : (box11439_4_gram2_left.bind (run row11439Orientation.signs 7 0x3241213043203241403143204253)) = box11439_4_gram3_run0 := by decide +kernel

private theorem box11439_4_gram3_run : box11439_4_gram2_left.bind (run row11439Orientation.signs 7 0x3241213043203241403143204253) = box11439_4_gram3_run0 :=
  box11439_4_gram3_run0_eq

private def box11439_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram3_run0 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box11439_4_gram3_left : Option (Grid 12) := box11439_4_gram3_leftRows.map Grid.ofRows
private theorem box11439_4_gram3_left_eq : splitChild? row11439Orientation.signs box11439_4_gram3_run0 0 0 0 5 (64837470614226) false = box11439_4_gram3_left := by decide +kernel

private def box11439_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram3_run0 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box11439_4_gram3_right : Option (Grid 12) := box11439_4_gram3_rightRows.map Grid.ofRows
private theorem box11439_4_gram3_right_eq : splitChild? row11439Orientation.signs box11439_4_gram3_run0 0 0 0 5 (64837470614226) true = box11439_4_gram3_right := by decide +kernel

private def box11439_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram3_left.bind (run row11439Orientation.signs 32 0x403143204031213043205120321040318230213043203210403121304320321040312130432032104031213043203210403121304320321040312130432032414031215021305310))).map Grid.toRows)
private def box11439_4_gram4_run0 : Option (Grid 12) := box11439_4_gram4_run0Rows.map Grid.ofRows
private theorem box11439_4_gram4_run0_eq : (box11439_4_gram3_left.bind (run row11439Orientation.signs 32 0x403143204031213043205120321040318230213043203210403121304320321040312130432032104031213043203210403121304320321040312130432032414031215021305310)) = box11439_4_gram4_run0 := by decide +kernel

private def box11439_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram4_run0.bind (run row11439Orientation.signs 4 0x4031432040312130))).map Grid.toRows)
private def box11439_4_gram4_run32 : Option (Grid 12) := box11439_4_gram4_run32Rows.map Grid.ofRows
private theorem box11439_4_gram4_run32_eq : (box11439_4_gram4_run0.bind (run row11439Orientation.signs 4 0x4031432040312130)) = box11439_4_gram4_run32 := by decide +kernel

private theorem box11439_4_gram4_run : box11439_4_gram3_left.bind (run row11439Orientation.signs 36 0x403143204031213043205120321040318230213043203210403121304320321040312130432032104031213043203210403121304320321040312130432032414031215021305310) = box11439_4_gram4_run32 :=
  run_from_eq row11439Orientation.signs 32 4 0x403143204031213043205120321040318230213043203210403121304320321040312130432032104031213043203210403121304320321040312130432032414031215021305310 box11439_4_gram4_run0_eq (box11439_4_gram4_run32_eq)

private def box11439_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram4_run32 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box11439_4_gram4_left : Option (Grid 12) := box11439_4_gram4_leftRows.map Grid.ofRows
private theorem box11439_4_gram4_left_eq : splitChild? row11439Orientation.signs box11439_4_gram4_run32 0 0 3 10 (-158702531986861) false = box11439_4_gram4_left := by decide +kernel

private def box11439_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram4_run32 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box11439_4_gram4_right : Option (Grid 12) := box11439_4_gram4_rightRows.map Grid.ofRows
private theorem box11439_4_gram4_right_eq : splitChild? row11439Orientation.signs box11439_4_gram4_run32 0 0 3 10 (-158702531986861) true = box11439_4_gram4_right := by decide +kernel

private def box11439_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram4_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_4_gram5_run0 : Option (Grid 12) := box11439_4_gram5_run0Rows.map Grid.ofRows
private theorem box11439_4_gram5_run0_eq : (box11439_4_gram4_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_4_gram5_run0 := by decide +kernel

private theorem box11439_4_gram5_run : box11439_4_gram4_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_4_gram5_run0 :=
  box11439_4_gram5_run0_eq

private def box11439_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram5_run0 0 0 3 5 (-139278035364633) false).map Grid.toRows)
private def box11439_4_gram5_left : Option (Grid 12) := box11439_4_gram5_leftRows.map Grid.ofRows
private theorem box11439_4_gram5_left_eq : splitChild? row11439Orientation.signs box11439_4_gram5_run0 0 0 3 5 (-139278035364633) false = box11439_4_gram5_left := by decide +kernel

private def box11439_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram5_run0 0 0 3 5 (-139278035364633) true).map Grid.toRows)
private def box11439_4_gram5_right : Option (Grid 12) := box11439_4_gram5_rightRows.map Grid.ofRows
private theorem box11439_4_gram5_right_eq : splitChild? row11439Orientation.signs box11439_4_gram5_run0 0 0 3 5 (-139278035364633) true = box11439_4_gram5_right := by decide +kernel

private def box11439_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram5_left.bind (run row11439Orientation.signs 9 0x538787a585a3a78387538732823181508530))).map Grid.toRows)
private def box11439_4_gram6_run0 : Option (Grid 12) := box11439_4_gram6_run0Rows.map Grid.ofRows
private theorem box11439_4_gram6_run0_eq : (box11439_4_gram5_left.bind (run row11439Orientation.signs 9 0x538787a585a3a78387538732823181508530)) = box11439_4_gram6_run0 := by decide +kernel

private theorem box11439_4_gram6_run : box11439_4_gram5_left.bind (run row11439Orientation.signs 9 0x538787a585a3a78387538732823181508530) = box11439_4_gram6_run0 :=
  box11439_4_gram6_run0_eq

def box11439_4_gram6 : Tree 12 := .close 9 0x538787a585a3a78387538732823181508530
private theorem box11439_4_gram6_checked : box11439_4_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram6_run (by decide +kernel)

private def box11439_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram5_right.bind (run row11439Orientation.signs 32 0x82a58532823185a021303210218782a572a5a783a083807387538172873285327032827185a08130713021303210218782a572a5a783a0837083807387538732853270328271a07185a08130713072a5a783a083708380738753a07185a0873285327032a0718231813072a5a083a0738073a1527032a271a783a1837083875387328231815085a3a753))).map Grid.toRows)
private def box11439_4_gram7_run0 : Option (Grid 12) := box11439_4_gram7_run0Rows.map Grid.ofRows
private theorem box11439_4_gram7_run0_eq : (box11439_4_gram5_right.bind (run row11439Orientation.signs 32 0x82a58532823185a021303210218782a572a5a783a083807387538172873285327032827185a08130713021303210218782a572a5a783a0837083807387538732853270328271a07185a08130713072a5a783a083708380738753a07185a0873285327032a0718231813072a5a083a0738073a1527032a271a783a1837083875387328231815085a3a753)) = box11439_4_gram7_run0 := by decide +kernel

private def box11439_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram7_run0.bind (run row11439Orientation.signs 32 0x82a58532823185a021303210218782a572a5a783a083807387538172873285327032827185a08130713021303210218782a572a5a783a0837083807387538732853270328271a07185a0))).map Grid.toRows)
private def box11439_4_gram7_run32 : Option (Grid 12) := box11439_4_gram7_run32Rows.map Grid.ofRows
private theorem box11439_4_gram7_run32_eq : (box11439_4_gram7_run0.bind (run row11439Orientation.signs 32 0x82a58532823185a021303210218782a572a5a783a083807387538172873285327032827185a08130713021303210218782a572a5a783a0837083807387538732853270328271a07185a0)) = box11439_4_gram7_run32 := by decide +kernel

private def box11439_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram7_run32.bind (run row11439Orientation.signs 5 0x82a58532823185a02130))).map Grid.toRows)
private def box11439_4_gram7_run64 : Option (Grid 12) := box11439_4_gram7_run64Rows.map Grid.ofRows
private theorem box11439_4_gram7_run64_eq : (box11439_4_gram7_run32.bind (run row11439Orientation.signs 5 0x82a58532823185a02130)) = box11439_4_gram7_run64 := by decide +kernel

private theorem box11439_4_gram7_run : box11439_4_gram5_right.bind (run row11439Orientation.signs 69 0x82a58532823185a021303210218782a572a5a783a083807387538172873285327032827185a08130713021303210218782a572a5a783a0837083807387538732853270328271a07185a08130713072a5a783a083708380738753a07185a0873285327032a0718231813072a5a083a0738073a1527032a271a783a1837083875387328231815085a3a753) = box11439_4_gram7_run64 :=
  run_from_eq row11439Orientation.signs 32 37 0x82a58532823185a021303210218782a572a5a783a083807387538172873285327032827185a08130713021303210218782a572a5a783a0837083807387538732853270328271a07185a08130713072a5a783a083708380738753a07185a0873285327032a0718231813072a5a083a0738073a1527032a271a783a1837083875387328231815085a3a753 box11439_4_gram7_run0_eq (run_from_eq row11439Orientation.signs 32 5 0x82a58532823185a021303210218782a572a5a783a083807387538172873285327032827185a08130713021303210218782a572a5a783a0837083807387538732853270328271a07185a0 box11439_4_gram7_run32_eq (box11439_4_gram7_run64_eq))

def box11439_4_gram7 : Tree 12 := .close 69 0x82a58532823185a021303210218782a572a5a783a083807387538172873285327032827185a08130713021303210218782a572a5a783a0837083807387538732853270328271a07185a08130713072a5a783a083708380738753a07185a0873285327032a0718231813072a5a083a0738073a1527032a271a783a1837083875387328231815085a3a753
private theorem box11439_4_gram7_checked : box11439_4_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram7_run (by decide +kernel)

def box11439_4_gram5 : Tree 12 := .split 1 0x85a3 3 5 (-139278035364633) box11439_4_gram6 box11439_4_gram7
private theorem box11439_4_gram5_checked : box11439_4_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram5_run box11439_4_gram5_left_eq box11439_4_gram5_right_eq box11439_4_gram6_checked box11439_4_gram7_checked

private def box11439_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram4_right.bind (run row11439Orientation.signs 32 0xa375a7212130321072a521a5a183a1527132a751a251a721815021305120321072a5a375a152a271a751a7212130321021a5a183a152815085a3a753a24343204210))).map Grid.toRows)
private def box11439_4_gram8_run0 : Option (Grid 12) := box11439_4_gram8_run0Rows.map Grid.ofRows
private theorem box11439_4_gram8_run0_eq : (box11439_4_gram4_right.bind (run row11439Orientation.signs 32 0xa375a7212130321072a521a5a183a1527132a751a251a721815021305120321072a5a375a152a271a751a7212130321021a5a183a152815085a3a753a24343204210)) = box11439_4_gram8_run0 := by decide +kernel

private def box11439_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram8_run0.bind (run row11439Orientation.signs 1 0xa375))).map Grid.toRows)
private def box11439_4_gram8_run32 : Option (Grid 12) := box11439_4_gram8_run32Rows.map Grid.ofRows
private theorem box11439_4_gram8_run32_eq : (box11439_4_gram8_run0.bind (run row11439Orientation.signs 1 0xa375)) = box11439_4_gram8_run32 := by decide +kernel

private theorem box11439_4_gram8_run : box11439_4_gram4_right.bind (run row11439Orientation.signs 33 0xa375a7212130321072a521a5a183a1527132a751a251a721815021305120321072a5a375a152a271a751a7212130321021a5a183a152815085a3a753a24343204210) = box11439_4_gram8_run32 :=
  run_from_eq row11439Orientation.signs 32 1 0xa375a7212130321072a521a5a183a1527132a751a251a721815021305120321072a5a375a152a271a751a7212130321021a5a183a152815085a3a753a24343204210 box11439_4_gram8_run0_eq (box11439_4_gram8_run32_eq)

def box11439_4_gram8 : Tree 12 := .close 33 0xa375a7212130321072a521a5a183a1527132a751a251a721815021305120321072a5a375a152a271a751a7212130321021a5a183a152815085a3a753a24343204210
private theorem box11439_4_gram8_checked : box11439_4_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram8_run (by decide +kernel)

def box11439_4_gram4 : Tree 12 := .split 36 0x403143204031213043205120321040318230213043203210403121304320321040312130432032104031213043203210403121304320321040312130432032414031215021305310 3 10 (-158702531986861) box11439_4_gram5 box11439_4_gram8
private theorem box11439_4_gram4_checked : box11439_4_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram4_run box11439_4_gram4_left_eq box11439_4_gram4_right_eq box11439_4_gram5_checked box11439_4_gram8_checked

private def box11439_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram3_right.bind (run row11439Orientation.signs 32 0xa1838172a152a2714031213082a58753a152a271a1838172a15251323240214021305310431082a587534031425082403240514053104310a24340318450425032404310403142504310403182304310405332414031435085302130))).map Grid.toRows)
private def box11439_4_gram9_run0 : Option (Grid 12) := box11439_4_gram9_run0Rows.map Grid.ofRows
private theorem box11439_4_gram9_run0_eq : (box11439_4_gram3_right.bind (run row11439Orientation.signs 32 0xa1838172a152a2714031213082a58753a152a271a1838172a15251323240214021305310431082a587534031425082403240514053104310a24340318450425032404310403142504310403182304310405332414031435085302130)) = box11439_4_gram9_run0 := by decide +kernel

private def box11439_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram9_run0.bind (run row11439Orientation.signs 14 0xa1838172a152a2714031213082a58753a152a271a1838172a1525132))).map Grid.toRows)
private def box11439_4_gram9_run32 : Option (Grid 12) := box11439_4_gram9_run32Rows.map Grid.ofRows
private theorem box11439_4_gram9_run32_eq : (box11439_4_gram9_run0.bind (run row11439Orientation.signs 14 0xa1838172a152a2714031213082a58753a152a271a1838172a1525132)) = box11439_4_gram9_run32 := by decide +kernel

private theorem box11439_4_gram9_run : box11439_4_gram3_right.bind (run row11439Orientation.signs 46 0xa1838172a152a2714031213082a58753a152a271a1838172a15251323240214021305310431082a587534031425082403240514053104310a24340318450425032404310403142504310403182304310405332414031435085302130) = box11439_4_gram9_run32 :=
  run_from_eq row11439Orientation.signs 32 14 0xa1838172a152a2714031213082a58753a152a271a1838172a15251323240214021305310431082a587534031425082403240514053104310a24340318450425032404310403142504310403182304310405332414031435085302130 box11439_4_gram9_run0_eq (box11439_4_gram9_run32_eq)

private def box11439_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram9_run32 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box11439_4_gram9_left : Option (Grid 12) := box11439_4_gram9_leftRows.map Grid.ofRows
private theorem box11439_4_gram9_left_eq : splitChild? row11439Orientation.signs box11439_4_gram9_run32 0 0 3 10 (-158702531986861) false = box11439_4_gram9_left := by decide +kernel

private def box11439_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram9_run32 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box11439_4_gram9_right : Option (Grid 12) := box11439_4_gram9_rightRows.map Grid.ofRows
private theorem box11439_4_gram9_right_eq : splitChild? row11439Orientation.signs box11439_4_gram9_run32 0 0 3 10 (-158702531986861) true = box11439_4_gram9_right := by decide +kernel

private def box11439_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram9_left.bind (run row11439Orientation.signs 3 0x53a8a38585a3))).map Grid.toRows)
private def box11439_4_gram10_run0 : Option (Grid 12) := box11439_4_gram10_run0Rows.map Grid.ofRows
private theorem box11439_4_gram10_run0_eq : (box11439_4_gram9_left.bind (run row11439Orientation.signs 3 0x53a8a38585a3)) = box11439_4_gram10_run0 := by decide +kernel

private theorem box11439_4_gram10_run : box11439_4_gram9_left.bind (run row11439Orientation.signs 3 0x53a8a38585a3) = box11439_4_gram10_run0 :=
  box11439_4_gram10_run0_eq

def box11439_4_gram10 : Tree 12 := .close 3 0x53a8a38585a3
private theorem box11439_4_gram10_checked : box11439_4_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram10_run (by decide +kernel)

private def box11439_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram9_right.bind (run row11439Orientation.signs 7 0x50a880a585a3a043a052a2714310))).map Grid.toRows)
private def box11439_4_gram11_run0 : Option (Grid 12) := box11439_4_gram11_run0Rows.map Grid.ofRows
private theorem box11439_4_gram11_run0_eq : (box11439_4_gram9_right.bind (run row11439Orientation.signs 7 0x50a880a585a3a043a052a2714310)) = box11439_4_gram11_run0 := by decide +kernel

private theorem box11439_4_gram11_run : box11439_4_gram9_right.bind (run row11439Orientation.signs 7 0x50a880a585a3a043a052a2714310) = box11439_4_gram11_run0 :=
  box11439_4_gram11_run0_eq

def box11439_4_gram11 : Tree 12 := .close 7 0x50a880a585a3a043a052a2714310
private theorem box11439_4_gram11_checked : box11439_4_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram11_run (by decide +kernel)

def box11439_4_gram9 : Tree 12 := .split 46 0xa1838172a152a2714031213082a58753a152a271a1838172a15251323240214021305310431082a587534031425082403240514053104310a24340318450425032404310403142504310403182304310405332414031435085302130 3 10 (-158702531986861) box11439_4_gram10 box11439_4_gram11
private theorem box11439_4_gram9_checked : box11439_4_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram9_run box11439_4_gram9_left_eq box11439_4_gram9_right_eq box11439_4_gram10_checked box11439_4_gram11_checked

def box11439_4_gram3 : Tree 12 := .split 7 0x3241213043203241403143204253 0 5 (64837470614226) box11439_4_gram4 box11439_4_gram9
theorem box11439_4_gram3_checked : box11439_4_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram3_run box11439_4_gram3_left_eq box11439_4_gram3_right_eq box11439_4_gram4_checked box11439_4_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
