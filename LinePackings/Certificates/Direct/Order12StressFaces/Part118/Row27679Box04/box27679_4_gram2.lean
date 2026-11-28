module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram1_left.bind (run row27679Orientation.signs 4 0x9753854175415431))).map Grid.toRows)
private def box27679_4_gram2_run0 : Option (Grid 12) := box27679_4_gram2_run0Rows.map Grid.ofRows
private theorem box27679_4_gram2_run0_eq : (box27679_4_gram1_left.bind (run row27679Orientation.signs 4 0x9753854175415431)) = box27679_4_gram2_run0 := by decide +kernel

private theorem box27679_4_gram2_run : box27679_4_gram1_left.bind (run row27679Orientation.signs 4 0x9753854175415431) = box27679_4_gram2_run0 :=
  box27679_4_gram2_run0_eq

private def box27679_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram2_run0 0 0 1 7 (-142554671436187) false).map Grid.toRows)
private def box27679_4_gram2_left : Option (Grid 12) := box27679_4_gram2_leftRows.map Grid.ofRows
private theorem box27679_4_gram2_left_eq : splitChild? row27679Orientation.signs box27679_4_gram2_run0 0 0 1 7 (-142554671436187) false = box27679_4_gram2_left := by decide +kernel

private def box27679_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram2_run0 0 0 1 7 (-142554671436187) true).map Grid.toRows)
private def box27679_4_gram2_right : Option (Grid 12) := box27679_4_gram2_rightRows.map Grid.ofRows
private theorem box27679_4_gram2_right_eq : splitChild? row27679Orientation.signs box27679_4_gram2_run0 0 0 1 7 (-142554671436187) true = box27679_4_gram2_right := by decide +kernel

private def box27679_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram2_left.bind (run row27679Orientation.signs 11 0x21a771a5a172a1522130321052a721a7a17532717541))).map Grid.toRows)
private def box27679_4_gram3_run0 : Option (Grid 12) := box27679_4_gram3_run0Rows.map Grid.ofRows
private theorem box27679_4_gram3_run0_eq : (box27679_4_gram2_left.bind (run row27679Orientation.signs 11 0x21a771a5a172a1522130321052a721a7a17532717541)) = box27679_4_gram3_run0 := by decide +kernel

private theorem box27679_4_gram3_run : box27679_4_gram2_left.bind (run row27679Orientation.signs 11 0x21a771a5a172a1522130321052a721a7a17532717541) = box27679_4_gram3_run0 :=
  box27679_4_gram3_run0_eq

def box27679_4_gram3 : Tree 12 := .close 11 0x21a771a5a172a1522130321052a721a7a17532717541
private theorem box27679_4_gram3_checked : box27679_4_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram3_run (by decide +kernel)

private theorem box27679_4_gram4_run : box27679_4_gram2_right.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram2_right :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram2_right

private def box27679_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram2_right 0 0 3 4 (84221221598420) false).map Grid.toRows)
private def box27679_4_gram4_left : Option (Grid 12) := box27679_4_gram4_leftRows.map Grid.ofRows
private theorem box27679_4_gram4_left_eq : splitChild? row27679Orientation.signs box27679_4_gram2_right 0 0 3 4 (84221221598420) false = box27679_4_gram4_left := by decide +kernel

private def box27679_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram2_right 0 0 3 4 (84221221598420) true).map Grid.toRows)
private def box27679_4_gram4_right : Option (Grid 12) := box27679_4_gram4_rightRows.map Grid.ofRows
private theorem box27679_4_gram4_right_eq : splitChild? row27679Orientation.signs box27679_4_gram2_right 0 0 3 4 (84221221598420) true = box27679_4_gram4_right := by decide +kernel

private def box27679_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_4_gram5_run0 : Option (Grid 12) := box27679_4_gram5_run0Rows.map Grid.ofRows
private theorem box27679_4_gram5_run0_eq : (box27679_4_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_4_gram5_run0 := by decide +kernel

private theorem box27679_4_gram5_run : box27679_4_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_4_gram5_run0 :=
  box27679_4_gram5_run0_eq

def box27679_4_gram5 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_4_gram5_checked : box27679_4_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram5_run (by decide +kernel)

private def box27679_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram4_right.bind (run row27679Orientation.signs 1 0x4031))).map Grid.toRows)
private def box27679_4_gram6_run0 : Option (Grid 12) := box27679_4_gram6_run0Rows.map Grid.ofRows
private theorem box27679_4_gram6_run0_eq : (box27679_4_gram4_right.bind (run row27679Orientation.signs 1 0x4031)) = box27679_4_gram6_run0 := by decide +kernel

private theorem box27679_4_gram6_run : box27679_4_gram4_right.bind (run row27679Orientation.signs 1 0x4031) = box27679_4_gram6_run0 :=
  box27679_4_gram6_run0_eq

private def box27679_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram6_run0 0 0 1 7 (-121779716184808) false).map Grid.toRows)
private def box27679_4_gram6_left : Option (Grid 12) := box27679_4_gram6_leftRows.map Grid.ofRows
private theorem box27679_4_gram6_left_eq : splitChild? row27679Orientation.signs box27679_4_gram6_run0 0 0 1 7 (-121779716184808) false = box27679_4_gram6_left := by decide +kernel

private def box27679_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram6_run0 0 0 1 7 (-121779716184808) true).map Grid.toRows)
private def box27679_4_gram6_right : Option (Grid 12) := box27679_4_gram6_rightRows.map Grid.ofRows
private theorem box27679_4_gram6_right_eq : splitChild? row27679Orientation.signs box27679_4_gram6_run0 0 0 1 7 (-121779716184808) true = box27679_4_gram6_right := by decide +kernel

private def box27679_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram6_left.bind (run row27679Orientation.signs 26 0xa185a8b4a174a854a471a4b8a174a854a4538543548185a7a387a3547563a471a3415341a82121a7a175a4715471827175417341))).map Grid.toRows)
private def box27679_4_gram7_run0 : Option (Grid 12) := box27679_4_gram7_run0Rows.map Grid.ofRows
private theorem box27679_4_gram7_run0_eq : (box27679_4_gram6_left.bind (run row27679Orientation.signs 26 0xa185a8b4a174a854a471a4b8a174a854a4538543548185a7a387a3547563a471a3415341a82121a7a175a4715471827175417341)) = box27679_4_gram7_run0 := by decide +kernel

private theorem box27679_4_gram7_run : box27679_4_gram6_left.bind (run row27679Orientation.signs 26 0xa185a8b4a174a854a471a4b8a174a854a4538543548185a7a387a3547563a471a3415341a82121a7a175a4715471827175417341) = box27679_4_gram7_run0 :=
  box27679_4_gram7_run0_eq

def box27679_4_gram7 : Tree 12 := .close 26 0xa185a8b4a174a854a471a4b8a174a854a4538543548185a7a387a3547563a471a3415341a82121a7a175a4715471827175417341
private theorem box27679_4_gram7_checked : box27679_4_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram7_run (by decide +kernel)

private def box27679_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram6_right.bind (run row27679Orientation.signs 8 0x5471534185a775635471974073417041))).map Grid.toRows)
private def box27679_4_gram8_run0 : Option (Grid 12) := box27679_4_gram8_run0Rows.map Grid.ofRows
private theorem box27679_4_gram8_run0_eq : (box27679_4_gram6_right.bind (run row27679Orientation.signs 8 0x5471534185a775635471974073417041)) = box27679_4_gram8_run0 := by decide +kernel

private theorem box27679_4_gram8_run : box27679_4_gram6_right.bind (run row27679Orientation.signs 8 0x5471534185a775635471974073417041) = box27679_4_gram8_run0 :=
  box27679_4_gram8_run0_eq

private def box27679_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram8_run0 0 0 3 4 (104456861777546) false).map Grid.toRows)
private def box27679_4_gram8_left : Option (Grid 12) := box27679_4_gram8_leftRows.map Grid.ofRows
private theorem box27679_4_gram8_left_eq : splitChild? row27679Orientation.signs box27679_4_gram8_run0 0 0 3 4 (104456861777546) false = box27679_4_gram8_left := by decide +kernel

private def box27679_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram8_run0 0 0 3 4 (104456861777546) true).map Grid.toRows)
private def box27679_4_gram8_right : Option (Grid 12) := box27679_4_gram8_rightRows.map Grid.ofRows
private theorem box27679_4_gram8_right_eq : splitChild? row27679Orientation.signs box27679_4_gram8_run0 0 0 3 4 (104456861777546) true = box27679_4_gram8_right := by decide +kernel

private def box27679_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram8_left.bind (run row27679Orientation.signs 25 0x54a3a453a471a32121303210a3b8a8b721a7a397b7a5a175b584b384b36464937563b5438543327175417341534164315431))).map Grid.toRows)
private def box27679_4_gram9_run0 : Option (Grid 12) := box27679_4_gram9_run0Rows.map Grid.ofRows
private theorem box27679_4_gram9_run0_eq : (box27679_4_gram8_left.bind (run row27679Orientation.signs 25 0x54a3a453a471a32121303210a3b8a8b721a7a397b7a5a175b584b384b36464937563b5438543327175417341534164315431)) = box27679_4_gram9_run0 := by decide +kernel

private theorem box27679_4_gram9_run : box27679_4_gram8_left.bind (run row27679Orientation.signs 25 0x54a3a453a471a32121303210a3b8a8b721a7a397b7a5a175b584b384b36464937563b5438543327175417341534164315431) = box27679_4_gram9_run0 :=
  box27679_4_gram9_run0_eq

def box27679_4_gram9 : Tree 12 := .close 25 0x54a3a453a471a32121303210a3b8a8b721a7a397b7a5a175b584b384b36464937563b5438543327175417341534164315431
private theorem box27679_4_gram9_checked : box27679_4_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram9_run (by decide +kernel)

private def box27679_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram8_right.bind (run row27679Orientation.signs 30 0x53a7a38773a5a854a354548184718541534185a7a397a38781939843a4715471a8219840974021303210a17521737563914390438043327173414031))).map Grid.toRows)
private def box27679_4_gram10_run0 : Option (Grid 12) := box27679_4_gram10_run0Rows.map Grid.ofRows
private theorem box27679_4_gram10_run0_eq : (box27679_4_gram8_right.bind (run row27679Orientation.signs 30 0x53a7a38773a5a854a354548184718541534185a7a397a38781939843a4715471a8219840974021303210a17521737563914390438043327173414031)) = box27679_4_gram10_run0 := by decide +kernel

private theorem box27679_4_gram10_run : box27679_4_gram8_right.bind (run row27679Orientation.signs 30 0x53a7a38773a5a854a354548184718541534185a7a397a38781939843a4715471a8219840974021303210a17521737563914390438043327173414031) = box27679_4_gram10_run0 :=
  box27679_4_gram10_run0_eq

def box27679_4_gram10 : Tree 12 := .close 30 0x53a7a38773a5a854a354548184718541534185a7a397a38781939843a4715471a8219840974021303210a17521737563914390438043327173414031
private theorem box27679_4_gram10_checked : box27679_4_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram10_run (by decide +kernel)

def box27679_4_gram8 : Tree 12 := .split 8 0x5471534185a775635471974073417041 3 4 (104456861777546) box27679_4_gram9 box27679_4_gram10
private theorem box27679_4_gram8_checked : box27679_4_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram8_run box27679_4_gram8_left_eq box27679_4_gram8_right_eq box27679_4_gram9_checked box27679_4_gram10_checked

def box27679_4_gram6 : Tree 12 := .split 1 0x4031 1 7 (-121779716184808) box27679_4_gram7 box27679_4_gram8
private theorem box27679_4_gram6_checked : box27679_4_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram6_run box27679_4_gram6_left_eq box27679_4_gram6_right_eq box27679_4_gram7_checked box27679_4_gram8_checked

def box27679_4_gram4 : Tree 12 := .split 0 0x0 3 4 (84221221598420) box27679_4_gram5 box27679_4_gram6
private theorem box27679_4_gram4_checked : box27679_4_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram4_run box27679_4_gram4_left_eq box27679_4_gram4_right_eq box27679_4_gram5_checked box27679_4_gram6_checked

def box27679_4_gram2 : Tree 12 := .split 4 0x9753854175415431 1 7 (-142554671436187) box27679_4_gram3 box27679_4_gram4
theorem box27679_4_gram2_checked : box27679_4_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram2_run box27679_4_gram2_left_eq box27679_4_gram2_right_eq box27679_4_gram3_checked box27679_4_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
