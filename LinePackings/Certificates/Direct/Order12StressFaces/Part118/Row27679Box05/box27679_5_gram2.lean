module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram1_left.bind (run row27679Orientation.signs 2 0x75415431))).map Grid.toRows)
private def box27679_5_gram2_run0 : Option (Grid 12) := box27679_5_gram2_run0Rows.map Grid.ofRows
private theorem box27679_5_gram2_run0_eq : (box27679_5_gram1_left.bind (run row27679Orientation.signs 2 0x75415431)) = box27679_5_gram2_run0 := by decide +kernel

private theorem box27679_5_gram2_run : box27679_5_gram1_left.bind (run row27679Orientation.signs 2 0x75415431) = box27679_5_gram2_run0 :=
  box27679_5_gram2_run0_eq

private def box27679_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram2_run0 0 0 1 7 (-141532085585235) false).map Grid.toRows)
private def box27679_5_gram2_left : Option (Grid 12) := box27679_5_gram2_leftRows.map Grid.ofRows
private theorem box27679_5_gram2_left_eq : splitChild? row27679Orientation.signs box27679_5_gram2_run0 0 0 1 7 (-141532085585235) false = box27679_5_gram2_left := by decide +kernel

private def box27679_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram2_run0 0 0 1 7 (-141532085585235) true).map Grid.toRows)
private def box27679_5_gram2_right : Option (Grid 12) := box27679_5_gram2_rightRows.map Grid.ofRows
private theorem box27679_5_gram2_right_eq : splitChild? row27679Orientation.signs box27679_5_gram2_run0 0 0 1 7 (-141532085585235) true = box27679_5_gram2_right := by decide +kernel

private def box27679_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram2_left.bind (run row27679Orientation.signs 10 0x732121a771a5a1722130321021a7a17532717541))).map Grid.toRows)
private def box27679_5_gram3_run0 : Option (Grid 12) := box27679_5_gram3_run0Rows.map Grid.ofRows
private theorem box27679_5_gram3_run0_eq : (box27679_5_gram2_left.bind (run row27679Orientation.signs 10 0x732121a771a5a1722130321021a7a17532717541)) = box27679_5_gram3_run0 := by decide +kernel

private theorem box27679_5_gram3_run : box27679_5_gram2_left.bind (run row27679Orientation.signs 10 0x732121a771a5a1722130321021a7a17532717541) = box27679_5_gram3_run0 :=
  box27679_5_gram3_run0_eq

def box27679_5_gram3 : Tree 12 := .close 10 0x732121a771a5a1722130321021a7a17532717541
private theorem box27679_5_gram3_checked : box27679_5_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram3_run (by decide +kernel)

private theorem box27679_5_gram4_run : box27679_5_gram2_right.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram2_right :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram2_right

private def box27679_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram2_right 0 0 3 4 (84877869871878) false).map Grid.toRows)
private def box27679_5_gram4_left : Option (Grid 12) := box27679_5_gram4_leftRows.map Grid.ofRows
private theorem box27679_5_gram4_left_eq : splitChild? row27679Orientation.signs box27679_5_gram2_right 0 0 3 4 (84877869871878) false = box27679_5_gram4_left := by decide +kernel

private def box27679_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram2_right 0 0 3 4 (84877869871878) true).map Grid.toRows)
private def box27679_5_gram4_right : Option (Grid 12) := box27679_5_gram4_rightRows.map Grid.ofRows
private theorem box27679_5_gram4_right_eq : splitChild? row27679Orientation.signs box27679_5_gram2_right 0 0 3 4 (84877869871878) true = box27679_5_gram4_right := by decide +kernel

private def box27679_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_5_gram5_run0 : Option (Grid 12) := box27679_5_gram5_run0Rows.map Grid.ofRows
private theorem box27679_5_gram5_run0_eq : (box27679_5_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_5_gram5_run0 := by decide +kernel

private theorem box27679_5_gram5_run : box27679_5_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_5_gram5_run0 :=
  box27679_5_gram5_run0_eq

def box27679_5_gram5 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_5_gram5_checked : box27679_5_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram5_run (by decide +kernel)

private theorem box27679_5_gram6_run : box27679_5_gram4_right.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram4_right :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram4_right

private def box27679_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram4_right 0 0 1 7 (-121107330360644) false).map Grid.toRows)
private def box27679_5_gram6_left : Option (Grid 12) := box27679_5_gram6_leftRows.map Grid.ofRows
private theorem box27679_5_gram6_left_eq : splitChild? row27679Orientation.signs box27679_5_gram4_right 0 0 1 7 (-121107330360644) false = box27679_5_gram6_left := by decide +kernel

private def box27679_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram4_right 0 0 1 7 (-121107330360644) true).map Grid.toRows)
private def box27679_5_gram6_right : Option (Grid 12) := box27679_5_gram6_rightRows.map Grid.ofRows
private theorem box27679_5_gram6_right_eq : splitChild? row27679Orientation.signs box27679_5_gram4_right 0 0 1 7 (-121107330360644) true = box27679_5_gram6_right := by decide +kernel

private def box27679_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram6_left.bind (run row27679Orientation.signs 8 0x85a7a341a8212130a175a47132717541))).map Grid.toRows)
private def box27679_5_gram7_run0 : Option (Grid 12) := box27679_5_gram7_run0Rows.map Grid.ofRows
private theorem box27679_5_gram7_run0_eq : (box27679_5_gram6_left.bind (run row27679Orientation.signs 8 0x85a7a341a8212130a175a47132717541)) = box27679_5_gram7_run0 := by decide +kernel

private theorem box27679_5_gram7_run : box27679_5_gram6_left.bind (run row27679Orientation.signs 8 0x85a7a341a8212130a175a47132717541) = box27679_5_gram7_run0 :=
  box27679_5_gram7_run0_eq

private def box27679_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram7_run0 0 0 3 4 (105065641323250) false).map Grid.toRows)
private def box27679_5_gram7_left : Option (Grid 12) := box27679_5_gram7_leftRows.map Grid.ofRows
private theorem box27679_5_gram7_left_eq : splitChild? row27679Orientation.signs box27679_5_gram7_run0 0 0 3 4 (105065641323250) false = box27679_5_gram7_left := by decide +kernel

private def box27679_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram7_run0 0 0 3 4 (105065641323250) true).map Grid.toRows)
private def box27679_5_gram7_right : Option (Grid 12) := box27679_5_gram7_rightRows.map Grid.ofRows
private theorem box27679_5_gram7_right_eq : splitChild? row27679Orientation.signs box27679_5_gram7_run0 0 0 3 4 (105065641323250) true = box27679_5_gram7_right := by decide +kernel

private def box27679_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram7_left.bind (run row27679Orientation.signs 3 0x548385435471))).map Grid.toRows)
private def box27679_5_gram8_run0 : Option (Grid 12) := box27679_5_gram8_run0Rows.map Grid.ofRows
private theorem box27679_5_gram8_run0_eq : (box27679_5_gram7_left.bind (run row27679Orientation.signs 3 0x548385435471)) = box27679_5_gram8_run0 := by decide +kernel

private theorem box27679_5_gram8_run : box27679_5_gram7_left.bind (run row27679Orientation.signs 3 0x548385435471) = box27679_5_gram8_run0 :=
  box27679_5_gram8_run0_eq

def box27679_5_gram8 : Tree 12 := .close 3 0x548385435471
private theorem box27679_5_gram8_checked : box27679_5_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram8_run (by decide +kernel)

private def box27679_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram7_right.bind (run row27679Orientation.signs 6 0x75a3a387a354a47154717341))).map Grid.toRows)
private def box27679_5_gram9_run0 : Option (Grid 12) := box27679_5_gram9_run0Rows.map Grid.ofRows
private theorem box27679_5_gram9_run0_eq : (box27679_5_gram7_right.bind (run row27679Orientation.signs 6 0x75a3a387a354a47154717341)) = box27679_5_gram9_run0 := by decide +kernel

private theorem box27679_5_gram9_run : box27679_5_gram7_right.bind (run row27679Orientation.signs 6 0x75a3a387a354a47154717341) = box27679_5_gram9_run0 :=
  box27679_5_gram9_run0_eq

def box27679_5_gram9 : Tree 12 := .close 6 0x75a3a387a354a47154717341
private theorem box27679_5_gram9_checked : box27679_5_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram9_run (by decide +kernel)

def box27679_5_gram7 : Tree 12 := .split 8 0x85a7a341a8212130a175a47132717541 3 4 (105065641323250) box27679_5_gram8 box27679_5_gram9
private theorem box27679_5_gram7_checked : box27679_5_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram7_run box27679_5_gram7_left_eq box27679_5_gram7_right_eq box27679_5_gram8_checked box27679_5_gram9_checked

private theorem box27679_5_gram10_run : box27679_5_gram6_right.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram6_right :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram6_right

private def box27679_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram6_right 0 0 3 4 (105065641323250) false).map Grid.toRows)
private def box27679_5_gram10_left : Option (Grid 12) := box27679_5_gram10_leftRows.map Grid.ofRows
private theorem box27679_5_gram10_left_eq : splitChild? row27679Orientation.signs box27679_5_gram6_right 0 0 3 4 (105065641323250) false = box27679_5_gram10_left := by decide +kernel

private def box27679_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram6_right 0 0 3 4 (105065641323250) true).map Grid.toRows)
private def box27679_5_gram10_right : Option (Grid 12) := box27679_5_gram10_rightRows.map Grid.ofRows
private theorem box27679_5_gram10_right_eq : splitChild? row27679Orientation.signs box27679_5_gram6_right 0 0 3 4 (105065641323250) true = box27679_5_gram10_right := by decide +kernel

private def box27679_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram10_left.bind (run row27679Orientation.signs 19 0x51a7a187a854819398438543a4715471a821984085a721a7a175756391438043754173415431))).map Grid.toRows)
private def box27679_5_gram11_run0 : Option (Grid 12) := box27679_5_gram11_run0Rows.map Grid.ofRows
private theorem box27679_5_gram11_run0_eq : (box27679_5_gram10_left.bind (run row27679Orientation.signs 19 0x51a7a187a854819398438543a4715471a821984085a721a7a175756391438043754173415431)) = box27679_5_gram11_run0 := by decide +kernel

private theorem box27679_5_gram11_run : box27679_5_gram10_left.bind (run row27679Orientation.signs 19 0x51a7a187a854819398438543a4715471a821984085a721a7a175756391438043754173415431) = box27679_5_gram11_run0 :=
  box27679_5_gram11_run0_eq

def box27679_5_gram11 : Tree 12 := .close 19 0x51a7a187a854819398438543a4715471a821984085a721a7a175756391438043754173415431
private theorem box27679_5_gram11_checked : box27679_5_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram11_run (by decide +kernel)

private def box27679_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram10_right.bind (run row27679Orientation.signs 30 0x71a5a174a453548185a7a3878193984384715341a82121303210a3978193984354719840974021303210a17521737563914380433271734170414031))).map Grid.toRows)
private def box27679_5_gram12_run0 : Option (Grid 12) := box27679_5_gram12_run0Rows.map Grid.ofRows
private theorem box27679_5_gram12_run0_eq : (box27679_5_gram10_right.bind (run row27679Orientation.signs 30 0x71a5a174a453548185a7a3878193984384715341a82121303210a3978193984354719840974021303210a17521737563914380433271734170414031)) = box27679_5_gram12_run0 := by decide +kernel

private theorem box27679_5_gram12_run : box27679_5_gram10_right.bind (run row27679Orientation.signs 30 0x71a5a174a453548185a7a3878193984384715341a82121303210a3978193984354719840974021303210a17521737563914380433271734170414031) = box27679_5_gram12_run0 :=
  box27679_5_gram12_run0_eq

def box27679_5_gram12 : Tree 12 := .close 30 0x71a5a174a453548185a7a3878193984384715341a82121303210a3978193984354719840974021303210a17521737563914380433271734170414031
private theorem box27679_5_gram12_checked : box27679_5_gram12.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram12_run (by decide +kernel)

def box27679_5_gram10 : Tree 12 := .split 0 0x0 3 4 (105065641323250) box27679_5_gram11 box27679_5_gram12
private theorem box27679_5_gram10_checked : box27679_5_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram10_run box27679_5_gram10_left_eq box27679_5_gram10_right_eq box27679_5_gram11_checked box27679_5_gram12_checked

def box27679_5_gram6 : Tree 12 := .split 0 0x0 1 7 (-121107330360644) box27679_5_gram7 box27679_5_gram10
private theorem box27679_5_gram6_checked : box27679_5_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram6_run box27679_5_gram6_left_eq box27679_5_gram6_right_eq box27679_5_gram7_checked box27679_5_gram10_checked

def box27679_5_gram4 : Tree 12 := .split 0 0x0 3 4 (84877869871878) box27679_5_gram5 box27679_5_gram6
private theorem box27679_5_gram4_checked : box27679_5_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram4_run box27679_5_gram4_left_eq box27679_5_gram4_right_eq box27679_5_gram5_checked box27679_5_gram6_checked

def box27679_5_gram2 : Tree 12 := .split 2 0x75415431 1 7 (-141532085585235) box27679_5_gram3 box27679_5_gram4
theorem box27679_5_gram2_checked : box27679_5_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram2_run box27679_5_gram2_left_eq box27679_5_gram2_right_eq box27679_5_gram3_checked box27679_5_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
