module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

/-! # Gram checks for row 27679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram1_left.bind (run row27679Orientation.signs 7 0xb19385a7b3949143854175415431))).map Grid.toRows)
private def box27679_1_gram2_run0 : Option (Grid 12) := box27679_1_gram2_run0Rows.map Grid.ofRows
private theorem box27679_1_gram2_run0_eq : (box27679_1_gram1_left.bind (run row27679Orientation.signs 7 0xb19385a7b3949143854175415431)) = box27679_1_gram2_run0 := by decide +kernel

private theorem box27679_1_gram2_run : box27679_1_gram1_left.bind (run row27679Orientation.signs 7 0xb19385a7b3949143854175415431) = box27679_1_gram2_run0 :=
  box27679_1_gram2_run0_eq

private def box27679_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram2_run0 0 0 1 7 (-145370398464542) false).map Grid.toRows)
private def box27679_1_gram2_left : Option (Grid 12) := box27679_1_gram2_leftRows.map Grid.ofRows
private theorem box27679_1_gram2_left_eq : splitChild? row27679Orientation.signs box27679_1_gram2_run0 0 0 1 7 (-145370398464542) false = box27679_1_gram2_left := by decide +kernel

private def box27679_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram2_run0 0 0 1 7 (-145370398464542) true).map Grid.toRows)
private def box27679_1_gram2_right : Option (Grid 12) := box27679_1_gram2_rightRows.map Grid.ofRows
private theorem box27679_1_gram2_right_eq : splitChild? row27679Orientation.signs box27679_1_gram2_run0 0 0 1 7 (-145370398464542) true = box27679_1_gram2_right := by decide +kernel

private def box27679_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram2_left.bind (run row27679Orientation.signs 32 0x218771a581b4b184b19371937563b1a2a172a152b28197415341732121303210b2a752a721a7b7a5b1a5a175b58491745263b5438543a17254718271327197417541))).map Grid.toRows)
private def box27679_1_gram3_run0 : Option (Grid 12) := box27679_1_gram3_run0Rows.map Grid.ofRows
private theorem box27679_1_gram3_run0_eq : (box27679_1_gram2_left.bind (run row27679Orientation.signs 32 0x218771a581b4b184b19371937563b1a2a172a152b28197415341732121303210b2a752a721a7b7a5b1a5a175b58491745263b5438543a17254718271327197417541)) = box27679_1_gram3_run0 := by decide +kernel

private def box27679_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram3_run0.bind (run row27679Orientation.signs 1 0x2187))).map Grid.toRows)
private def box27679_1_gram3_run32 : Option (Grid 12) := box27679_1_gram3_run32Rows.map Grid.ofRows
private theorem box27679_1_gram3_run32_eq : (box27679_1_gram3_run0.bind (run row27679Orientation.signs 1 0x2187)) = box27679_1_gram3_run32 := by decide +kernel

private theorem box27679_1_gram3_run : box27679_1_gram2_left.bind (run row27679Orientation.signs 33 0x218771a581b4b184b19371937563b1a2a172a152b28197415341732121303210b2a752a721a7b7a5b1a5a175b58491745263b5438543a17254718271327197417541) = box27679_1_gram3_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x218771a581b4b184b19371937563b1a2a172a152b28197415341732121303210b2a752a721a7b7a5b1a5a175b58491745263b5438543a17254718271327197417541 box27679_1_gram3_run0_eq (box27679_1_gram3_run32_eq)

def box27679_1_gram3 : Tree 12 := .close 33 0x218771a581b4b184b19371937563b1a2a172a152b28197415341732121303210b2a752a721a7b7a5b1a5a175b58491745263b5438543a17254718271327197417541
private theorem box27679_1_gram3_checked : box27679_1_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram3_run (by decide +kernel)

private def box27679_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram2_right.bind (run row27679Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27679_1_gram4_run0 : Option (Grid 12) := box27679_1_gram4_run0Rows.map Grid.ofRows
private theorem box27679_1_gram4_run0_eq : (box27679_1_gram2_right.bind (run row27679Orientation.signs 1 0x9741)) = box27679_1_gram4_run0 := by decide +kernel

private theorem box27679_1_gram4_run : box27679_1_gram2_right.bind (run row27679Orientation.signs 1 0x9741) = box27679_1_gram4_run0 :=
  box27679_1_gram4_run0_eq

private def box27679_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram4_run0 0 0 3 4 (82262705639213) false).map Grid.toRows)
private def box27679_1_gram4_left : Option (Grid 12) := box27679_1_gram4_leftRows.map Grid.ofRows
private theorem box27679_1_gram4_left_eq : splitChild? row27679Orientation.signs box27679_1_gram4_run0 0 0 3 4 (82262705639213) false = box27679_1_gram4_left := by decide +kernel

private def box27679_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram4_run0 0 0 3 4 (82262705639213) true).map Grid.toRows)
private def box27679_1_gram4_right : Option (Grid 12) := box27679_1_gram4_rightRows.map Grid.ofRows
private theorem box27679_1_gram4_right_eq : splitChild? row27679Orientation.signs box27679_1_gram4_run0 0 0 3 4 (82262705639213) true = box27679_1_gram4_right := by decide +kernel

private def box27679_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b36491436431))).map Grid.toRows)
private def box27679_1_gram5_run0 : Option (Grid 12) := box27679_1_gram5_run0Rows.map Grid.ofRows
private theorem box27679_1_gram5_run0_eq : (box27679_1_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b36491436431)) = box27679_1_gram5_run0 := by decide +kernel

private theorem box27679_1_gram5_run : box27679_1_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b36491436431) = box27679_1_gram5_run0 :=
  box27679_1_gram5_run0_eq

def box27679_1_gram5 : Tree 12 := .close 7 0x319663b46194b384b36491436431
private theorem box27679_1_gram5_checked : box27679_1_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram5_run (by decide +kernel)

private def box27679_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram4_right.bind (run row27679Orientation.signs 4 0x9840914380434031))).map Grid.toRows)
private def box27679_1_gram6_run0 : Option (Grid 12) := box27679_1_gram6_run0Rows.map Grid.ofRows
private theorem box27679_1_gram6_run0_eq : (box27679_1_gram4_right.bind (run row27679Orientation.signs 4 0x9840914380434031)) = box27679_1_gram6_run0 := by decide +kernel

private theorem box27679_1_gram6_run : box27679_1_gram4_right.bind (run row27679Orientation.signs 4 0x9840914380434031) = box27679_1_gram6_run0 :=
  box27679_1_gram6_run0_eq

private def box27679_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram6_run0 0 0 1 7 (-123588787758725) false).map Grid.toRows)
private def box27679_1_gram6_left : Option (Grid 12) := box27679_1_gram6_leftRows.map Grid.ofRows
private theorem box27679_1_gram6_left_eq : splitChild? row27679Orientation.signs box27679_1_gram6_run0 0 0 1 7 (-123588787758725) false = box27679_1_gram6_left := by decide +kernel

private def box27679_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram6_run0 0 0 1 7 (-123588787758725) true).map Grid.toRows)
private def box27679_1_gram6_right : Option (Grid 12) := box27679_1_gram6_rightRows.map Grid.ofRows
private theorem box27679_1_gram6_right_eq : splitChild? row27679Orientation.signs box27679_1_gram6_run0 0 0 1 7 (-123588787758725) true = box27679_1_gram6_right := by decide +kernel

private def box27679_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram6_left.bind (run row27679Orientation.signs 27 0x75a375a1a1b8a387b1a5a175b584b184a854a354b193819375638543a172a471a341a8212130a475a1759174b5435471327175417341))).map Grid.toRows)
private def box27679_1_gram7_run0 : Option (Grid 12) := box27679_1_gram7_run0Rows.map Grid.ofRows
private theorem box27679_1_gram7_run0_eq : (box27679_1_gram6_left.bind (run row27679Orientation.signs 27 0x75a375a1a1b8a387b1a5a175b584b184a854a354b193819375638543a172a471a341a8212130a475a1759174b5435471327175417341)) = box27679_1_gram7_run0 := by decide +kernel

private theorem box27679_1_gram7_run : box27679_1_gram6_left.bind (run row27679Orientation.signs 27 0x75a375a1a1b8a387b1a5a175b584b184a854a354b193819375638543a172a471a341a8212130a475a1759174b5435471327175417341) = box27679_1_gram7_run0 :=
  box27679_1_gram7_run0_eq

def box27679_1_gram7 : Tree 12 := .close 27 0x75a375a1a1b8a387b1a5a175b584b184a854a354b193819375638543a172a471a341a8212130a475a1759174b5435471327175417341
private theorem box27679_1_gram7_checked : box27679_1_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram7_run (by decide +kernel)

private def box27679_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram6_right.bind (run row27679Orientation.signs 8 0x534185a7a89754719740756373417041))).map Grid.toRows)
private def box27679_1_gram8_run0 : Option (Grid 12) := box27679_1_gram8_run0Rows.map Grid.ofRows
private theorem box27679_1_gram8_run0_eq : (box27679_1_gram6_right.bind (run row27679Orientation.signs 8 0x534185a7a89754719740756373417041)) = box27679_1_gram8_run0 := by decide +kernel

private theorem box27679_1_gram8_run : box27679_1_gram6_right.bind (run row27679Orientation.signs 8 0x534185a7a89754719740756373417041) = box27679_1_gram8_run0 :=
  box27679_1_gram8_run0_eq

private def box27679_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram8_run0 0 0 3 4 (102640047191407) false).map Grid.toRows)
private def box27679_1_gram8_left : Option (Grid 12) := box27679_1_gram8_leftRows.map Grid.ofRows
private theorem box27679_1_gram8_left_eq : splitChild? row27679Orientation.signs box27679_1_gram8_run0 0 0 3 4 (102640047191407) false = box27679_1_gram8_left := by decide +kernel

private def box27679_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram8_run0 0 0 3 4 (102640047191407) true).map Grid.toRows)
private def box27679_1_gram8_right : Option (Grid 12) := box27679_1_gram8_rightRows.map Grid.ofRows
private theorem box27679_1_gram8_right_eq : splitChild? row27679Orientation.signs box27679_1_gram8_run0 0 0 3 4 (102640047191407) true = box27679_1_gram8_right := by decide +kernel

private def box27679_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram8_left.bind (run row27679Orientation.signs 22 0xa231a32121303210a3b8a8b721a7a397b7a5a175b584b384b364649375638543327175417341534164315431))).map Grid.toRows)
private def box27679_1_gram9_run0 : Option (Grid 12) := box27679_1_gram9_run0Rows.map Grid.ofRows
private theorem box27679_1_gram9_run0_eq : (box27679_1_gram8_left.bind (run row27679Orientation.signs 22 0xa231a32121303210a3b8a8b721a7a397b7a5a175b584b384b364649375638543327175417341534164315431)) = box27679_1_gram9_run0 := by decide +kernel

private theorem box27679_1_gram9_run : box27679_1_gram8_left.bind (run row27679Orientation.signs 22 0xa231a32121303210a3b8a8b721a7a397b7a5a175b584b384b364649375638543327175417341534164315431) = box27679_1_gram9_run0 :=
  box27679_1_gram9_run0_eq

def box27679_1_gram9 : Tree 12 := .close 22 0xa231a32121303210a3b8a8b721a7a397b7a5a175b584b384b364649375638543327175417341534164315431
private theorem box27679_1_gram9_checked : box27679_1_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram9_run (by decide +kernel)

private def box27679_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram8_right.bind (run row27679Orientation.signs 18 0x53a7a38773a5a854a3545481a471847185a7a897a397a387a17581937563984391437341))).map Grid.toRows)
private def box27679_1_gram10_run0 : Option (Grid 12) := box27679_1_gram10_run0Rows.map Grid.ofRows
private theorem box27679_1_gram10_run0_eq : (box27679_1_gram8_right.bind (run row27679Orientation.signs 18 0x53a7a38773a5a854a3545481a471847185a7a897a397a387a17581937563984391437341)) = box27679_1_gram10_run0 := by decide +kernel

private theorem box27679_1_gram10_run : box27679_1_gram8_right.bind (run row27679Orientation.signs 18 0x53a7a38773a5a854a3545481a471847185a7a897a397a387a17581937563984391437341) = box27679_1_gram10_run0 :=
  box27679_1_gram10_run0_eq

def box27679_1_gram10 : Tree 12 := .close 18 0x53a7a38773a5a854a3545481a471847185a7a897a397a387a17581937563984391437341
private theorem box27679_1_gram10_checked : box27679_1_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram10_run (by decide +kernel)

def box27679_1_gram8 : Tree 12 := .split 8 0x534185a7a89754719740756373417041 3 4 (102640047191407) box27679_1_gram9 box27679_1_gram10
private theorem box27679_1_gram8_checked : box27679_1_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram8_run box27679_1_gram8_left_eq box27679_1_gram8_right_eq box27679_1_gram9_checked box27679_1_gram10_checked

def box27679_1_gram6 : Tree 12 := .split 4 0x9840914380434031 1 7 (-123588787758725) box27679_1_gram7 box27679_1_gram8
private theorem box27679_1_gram6_checked : box27679_1_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram6_run box27679_1_gram6_left_eq box27679_1_gram6_right_eq box27679_1_gram7_checked box27679_1_gram8_checked

def box27679_1_gram4 : Tree 12 := .split 1 0x9741 3 4 (82262705639213) box27679_1_gram5 box27679_1_gram6
private theorem box27679_1_gram4_checked : box27679_1_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram4_run box27679_1_gram4_left_eq box27679_1_gram4_right_eq box27679_1_gram5_checked box27679_1_gram6_checked

def box27679_1_gram2 : Tree 12 := .split 7 0xb19385a7b3949143854175415431 1 7 (-145370398464542) box27679_1_gram3 box27679_1_gram4
theorem box27679_1_gram2_checked : box27679_1_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram2_run box27679_1_gram2_left_eq box27679_1_gram2_right_eq box27679_1_gram3_checked box27679_1_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
