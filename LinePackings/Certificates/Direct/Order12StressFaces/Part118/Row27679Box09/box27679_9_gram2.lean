module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram1_left.bind (run row27679Orientation.signs 2 0x82717541))).map Grid.toRows)
private def box27679_9_gram2_run0 : Option (Grid 12) := box27679_9_gram2_run0Rows.map Grid.ofRows
private theorem box27679_9_gram2_run0_eq : (box27679_9_gram1_left.bind (run row27679Orientation.signs 2 0x82717541)) = box27679_9_gram2_run0 := by decide +kernel

private theorem box27679_9_gram2_run : box27679_9_gram1_left.bind (run row27679Orientation.signs 2 0x82717541) = box27679_9_gram2_run0 :=
  box27679_9_gram2_run0_eq

private def box27679_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram2_run0 0 0 1 7 (-136998954009864) false).map Grid.toRows)
private def box27679_9_gram2_left : Option (Grid 12) := box27679_9_gram2_leftRows.map Grid.ofRows
private theorem box27679_9_gram2_left_eq : splitChild? row27679Orientation.signs box27679_9_gram2_run0 0 0 1 7 (-136998954009864) false = box27679_9_gram2_left := by decide +kernel

private def box27679_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram2_run0 0 0 1 7 (-136998954009864) true).map Grid.toRows)
private def box27679_9_gram2_right : Option (Grid 12) := box27679_9_gram2_rightRows.map Grid.ofRows
private theorem box27679_9_gram2_right_eq : splitChild? row27679Orientation.signs box27679_9_gram2_run0 0 0 1 7 (-136998954009864) true = box27679_9_gram2_right := by decide +kernel

private def box27679_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram2_left.bind (run row27679Orientation.signs 18 0x7321321021a771a5a17575637163a1726172763273212130321021a7a175765332717541))).map Grid.toRows)
private def box27679_9_gram3_run0 : Option (Grid 12) := box27679_9_gram3_run0Rows.map Grid.ofRows
private theorem box27679_9_gram3_run0_eq : (box27679_9_gram2_left.bind (run row27679Orientation.signs 18 0x7321321021a771a5a17575637163a1726172763273212130321021a7a175765332717541)) = box27679_9_gram3_run0 := by decide +kernel

private theorem box27679_9_gram3_run : box27679_9_gram2_left.bind (run row27679Orientation.signs 18 0x7321321021a771a5a17575637163a1726172763273212130321021a7a175765332717541) = box27679_9_gram3_run0 :=
  box27679_9_gram3_run0_eq

def box27679_9_gram3 : Tree 12 := .close 18 0x7321321021a771a5a17575637163a1726172763273212130321021a7a175765332717541
private theorem box27679_9_gram3_checked : box27679_9_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram3_run (by decide +kernel)

private theorem box27679_9_gram4_run : box27679_9_gram2_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram2_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram2_right

private def box27679_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram2_right 0 0 3 4 (90010410399583) false).map Grid.toRows)
private def box27679_9_gram4_left : Option (Grid 12) := box27679_9_gram4_leftRows.map Grid.ofRows
private theorem box27679_9_gram4_left_eq : splitChild? row27679Orientation.signs box27679_9_gram2_right 0 0 3 4 (90010410399583) false = box27679_9_gram4_left := by decide +kernel

private def box27679_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram2_right 0 0 3 4 (90010410399583) true).map Grid.toRows)
private def box27679_9_gram4_right : Option (Grid 12) := box27679_9_gram4_rightRows.map Grid.ofRows
private theorem box27679_9_gram4_right_eq : splitChild? row27679Orientation.signs box27679_9_gram2_right 0 0 3 4 (90010410399583) true = box27679_9_gram4_right := by decide +kernel

private def box27679_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram4_left.bind (run row27679Orientation.signs 9 0x319663b46194b384b3646493b64391436431))).map Grid.toRows)
private def box27679_9_gram5_run0 : Option (Grid 12) := box27679_9_gram5_run0Rows.map Grid.ofRows
private theorem box27679_9_gram5_run0_eq : (box27679_9_gram4_left.bind (run row27679Orientation.signs 9 0x319663b46194b384b3646493b64391436431)) = box27679_9_gram5_run0 := by decide +kernel

private theorem box27679_9_gram5_run : box27679_9_gram4_left.bind (run row27679Orientation.signs 9 0x319663b46194b384b3646493b64391436431) = box27679_9_gram5_run0 :=
  box27679_9_gram5_run0_eq

def box27679_9_gram5 : Tree 12 := .close 9 0x319663b46194b384b3646493b64391436431
private theorem box27679_9_gram5_checked : box27679_9_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram5_run (by decide +kernel)

private theorem box27679_9_gram6_run : box27679_9_gram4_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram4_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram4_right

private def box27679_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram4_right 0 0 1 7 (-118052029485206) false).map Grid.toRows)
private def box27679_9_gram6_left : Option (Grid 12) := box27679_9_gram6_leftRows.map Grid.ofRows
private theorem box27679_9_gram6_left_eq : splitChild? row27679Orientation.signs box27679_9_gram4_right 0 0 1 7 (-118052029485206) false = box27679_9_gram6_left := by decide +kernel

private def box27679_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram4_right 0 0 1 7 (-118052029485206) true).map Grid.toRows)
private def box27679_9_gram6_right : Option (Grid 12) := box27679_9_gram6_rightRows.map Grid.ofRows
private theorem box27679_9_gram6_right_eq : splitChild? row27679Orientation.signs box27679_9_gram4_right 0 0 1 7 (-118052029485206) true = box27679_9_gram6_right := by decide +kernel

private def box27679_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram6_left.bind (run row27679Orientation.signs 14 0x85a77563a3415341a821213032102187a475a1755471327175417341))).map Grid.toRows)
private def box27679_9_gram7_run0 : Option (Grid 12) := box27679_9_gram7_run0Rows.map Grid.ofRows
private theorem box27679_9_gram7_run0_eq : (box27679_9_gram6_left.bind (run row27679Orientation.signs 14 0x85a77563a3415341a821213032102187a475a1755471327175417341)) = box27679_9_gram7_run0 := by decide +kernel

private theorem box27679_9_gram7_run : box27679_9_gram6_left.bind (run row27679Orientation.signs 14 0x85a77563a3415341a821213032102187a475a1755471327175417341) = box27679_9_gram7_run0 :=
  box27679_9_gram7_run0_eq

private def box27679_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram7_run0 0 0 3 4 (108496484275127) false).map Grid.toRows)
private def box27679_9_gram7_left : Option (Grid 12) := box27679_9_gram7_leftRows.map Grid.ofRows
private theorem box27679_9_gram7_left_eq : splitChild? row27679Orientation.signs box27679_9_gram7_run0 0 0 3 4 (108496484275127) false = box27679_9_gram7_left := by decide +kernel

private def box27679_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram7_run0 0 0 3 4 (108496484275127) true).map Grid.toRows)
private def box27679_9_gram7_right : Option (Grid 12) := box27679_9_gram7_rightRows.map Grid.ofRows
private theorem box27679_9_gram7_right_eq : splitChild? row27679Orientation.signs box27679_9_gram7_run0 0 0 3 4 (108496484275127) true = box27679_9_gram7_right := by decide +kernel

private def box27679_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram7_left.bind (run row27679Orientation.signs 3 0x548385435431))).map Grid.toRows)
private def box27679_9_gram8_run0 : Option (Grid 12) := box27679_9_gram8_run0Rows.map Grid.ofRows
private theorem box27679_9_gram8_run0_eq : (box27679_9_gram7_left.bind (run row27679Orientation.signs 3 0x548385435431)) = box27679_9_gram8_run0 := by decide +kernel

private theorem box27679_9_gram8_run : box27679_9_gram7_left.bind (run row27679Orientation.signs 3 0x548385435431) = box27679_9_gram8_run0 :=
  box27679_9_gram8_run0_eq

def box27679_9_gram8 : Tree 12 := .close 3 0x548385435431
private theorem box27679_9_gram8_checked : box27679_9_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram8_run (by decide +kernel)

private def box27679_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram7_right.bind (run row27679Orientation.signs 7 0x75a353a7a387a354a47154717341))).map Grid.toRows)
private def box27679_9_gram9_run0 : Option (Grid 12) := box27679_9_gram9_run0Rows.map Grid.ofRows
private theorem box27679_9_gram9_run0_eq : (box27679_9_gram7_right.bind (run row27679Orientation.signs 7 0x75a353a7a387a354a47154717341)) = box27679_9_gram9_run0 := by decide +kernel

private theorem box27679_9_gram9_run : box27679_9_gram7_right.bind (run row27679Orientation.signs 7 0x75a353a7a387a354a47154717341) = box27679_9_gram9_run0 :=
  box27679_9_gram9_run0_eq

def box27679_9_gram9 : Tree 12 := .close 7 0x75a353a7a387a354a47154717341
private theorem box27679_9_gram9_checked : box27679_9_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram9_run (by decide +kernel)

def box27679_9_gram7 : Tree 12 := .split 14 0x85a77563a3415341a821213032102187a475a1755471327175417341 3 4 (108496484275127) box27679_9_gram8 box27679_9_gram9
private theorem box27679_9_gram7_checked : box27679_9_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram7_run box27679_9_gram7_left_eq box27679_9_gram7_right_eq box27679_9_gram8_checked box27679_9_gram9_checked

private def box27679_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram6_right.bind (run row27679Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27679_9_gram10_run0 : Option (Grid 12) := box27679_9_gram10_run0Rows.map Grid.ofRows
private theorem box27679_9_gram10_run0_eq : (box27679_9_gram6_right.bind (run row27679Orientation.signs 1 0x5471)) = box27679_9_gram10_run0 := by decide +kernel

private theorem box27679_9_gram10_run : box27679_9_gram6_right.bind (run row27679Orientation.signs 1 0x5471) = box27679_9_gram10_run0 :=
  box27679_9_gram10_run0_eq

private def box27679_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram10_run0 0 0 3 4 (108496484275127) false).map Grid.toRows)
private def box27679_9_gram10_left : Option (Grid 12) := box27679_9_gram10_leftRows.map Grid.ofRows
private theorem box27679_9_gram10_left_eq : splitChild? row27679Orientation.signs box27679_9_gram10_run0 0 0 3 4 (108496484275127) false = box27679_9_gram10_left := by decide +kernel

private def box27679_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram10_run0 0 0 3 4 (108496484275127) true).map Grid.toRows)
private def box27679_9_gram10_right : Option (Grid 12) := box27679_9_gram10_rightRows.map Grid.ofRows
private theorem box27679_9_gram10_right_eq : splitChild? row27679Orientation.signs box27679_9_gram10_run0 0 0 3 4 (108496484275127) true = box27679_9_gram10_right := by decide +kernel

private def box27679_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram10_left.bind (run row27679Orientation.signs 21 0x843181a7a187a854819398438543a4715471984085a7a175756391438043854175417341534154314031))).map Grid.toRows)
private def box27679_9_gram11_run0 : Option (Grid 12) := box27679_9_gram11_run0Rows.map Grid.ofRows
private theorem box27679_9_gram11_run0_eq : (box27679_9_gram10_left.bind (run row27679Orientation.signs 21 0x843181a7a187a854819398438543a4715471984085a7a175756391438043854175417341534154314031)) = box27679_9_gram11_run0 := by decide +kernel

private theorem box27679_9_gram11_run : box27679_9_gram10_left.bind (run row27679Orientation.signs 21 0x843181a7a187a854819398438543a4715471984085a7a175756391438043854175417341534154314031) = box27679_9_gram11_run0 :=
  box27679_9_gram11_run0_eq

def box27679_9_gram11 : Tree 12 := .close 21 0x843181a7a187a854819398438543a4715471984085a7a175756391438043854175417341534154314031
private theorem box27679_9_gram11_checked : box27679_9_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram11_run (by decide +kernel)

private def box27679_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram10_right.bind (run row27679Orientation.signs 16 0xa82121303210a1757563534121303210a3975471974121307563914332717341))).map Grid.toRows)
private def box27679_9_gram12_run0 : Option (Grid 12) := box27679_9_gram12_run0Rows.map Grid.ofRows
private theorem box27679_9_gram12_run0_eq : (box27679_9_gram10_right.bind (run row27679Orientation.signs 16 0xa82121303210a1757563534121303210a3975471974121307563914332717341)) = box27679_9_gram12_run0 := by decide +kernel

private theorem box27679_9_gram12_run : box27679_9_gram10_right.bind (run row27679Orientation.signs 16 0xa82121303210a1757563534121303210a3975471974121307563914332717341) = box27679_9_gram12_run0 :=
  box27679_9_gram12_run0_eq

private def box27679_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram12_run0 0 0 1 7 (-108578567222877) false).map Grid.toRows)
private def box27679_9_gram12_left : Option (Grid 12) := box27679_9_gram12_leftRows.map Grid.ofRows
private theorem box27679_9_gram12_left_eq : splitChild? row27679Orientation.signs box27679_9_gram12_run0 0 0 1 7 (-108578567222877) false = box27679_9_gram12_left := by decide +kernel

private def box27679_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram12_run0 0 0 1 7 (-108578567222877) true).map Grid.toRows)
private def box27679_9_gram12_right : Option (Grid 12) := box27679_9_gram12_rightRows.map Grid.ofRows
private theorem box27679_9_gram12_right_eq : splitChild? row27679Orientation.signs box27679_9_gram12_run0 0 0 1 7 (-108578567222877) true = box27679_9_gram12_right := by decide +kernel

private def box27679_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram12_left.bind (run row27679Orientation.signs 8 0x73a5a37575a3a321a387a17575417341))).map Grid.toRows)
private def box27679_9_gram13_run0 : Option (Grid 12) := box27679_9_gram13_run0Rows.map Grid.ofRows
private theorem box27679_9_gram13_run0_eq : (box27679_9_gram12_left.bind (run row27679Orientation.signs 8 0x73a5a37575a3a321a387a17575417341)) = box27679_9_gram13_run0 := by decide +kernel

private theorem box27679_9_gram13_run : box27679_9_gram12_left.bind (run row27679Orientation.signs 8 0x73a5a37575a3a321a387a17575417341) = box27679_9_gram13_run0 :=
  box27679_9_gram13_run0_eq

def box27679_9_gram13 : Tree 12 := .close 8 0x73a5a37575a3a321a387a17575417341
private theorem box27679_9_gram13_checked : box27679_9_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram13_run (by decide +kernel)

private def box27679_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram12_right.bind (run row27679Orientation.signs 15 0xa175a17475a3a453a387a354a4715471a8212130a1758273756332717341))).map Grid.toRows)
private def box27679_9_gram14_run0 : Option (Grid 12) := box27679_9_gram14_run0Rows.map Grid.ofRows
private theorem box27679_9_gram14_run0_eq : (box27679_9_gram12_right.bind (run row27679Orientation.signs 15 0xa175a17475a3a453a387a354a4715471a8212130a1758273756332717341)) = box27679_9_gram14_run0 := by decide +kernel

private theorem box27679_9_gram14_run : box27679_9_gram12_right.bind (run row27679Orientation.signs 15 0xa175a17475a3a453a387a354a4715471a8212130a1758273756332717341) = box27679_9_gram14_run0 :=
  box27679_9_gram14_run0_eq

def box27679_9_gram14 : Tree 12 := .close 15 0xa175a17475a3a453a387a354a4715471a8212130a1758273756332717341
private theorem box27679_9_gram14_checked : box27679_9_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram14_run (by decide +kernel)

def box27679_9_gram12 : Tree 12 := .split 16 0xa82121303210a1757563534121303210a3975471974121307563914332717341 1 7 (-108578567222877) box27679_9_gram13 box27679_9_gram14
private theorem box27679_9_gram12_checked : box27679_9_gram12.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram12_run box27679_9_gram12_left_eq box27679_9_gram12_right_eq box27679_9_gram13_checked box27679_9_gram14_checked

def box27679_9_gram10 : Tree 12 := .split 1 0x5471 3 4 (108496484275127) box27679_9_gram11 box27679_9_gram12
private theorem box27679_9_gram10_checked : box27679_9_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram10_run box27679_9_gram10_left_eq box27679_9_gram10_right_eq box27679_9_gram11_checked box27679_9_gram12_checked

def box27679_9_gram6 : Tree 12 := .split 0 0x0 1 7 (-118052029485206) box27679_9_gram7 box27679_9_gram10
private theorem box27679_9_gram6_checked : box27679_9_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram6_run box27679_9_gram6_left_eq box27679_9_gram6_right_eq box27679_9_gram7_checked box27679_9_gram10_checked

def box27679_9_gram4 : Tree 12 := .split 0 0x0 3 4 (90010410399583) box27679_9_gram5 box27679_9_gram6
private theorem box27679_9_gram4_checked : box27679_9_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram4_run box27679_9_gram4_left_eq box27679_9_gram4_right_eq box27679_9_gram5_checked box27679_9_gram6_checked

def box27679_9_gram2 : Tree 12 := .split 2 0x82717541 1 7 (-136998954009864) box27679_9_gram3 box27679_9_gram4
theorem box27679_9_gram2_checked : box27679_9_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram2_run box27679_9_gram2_left_eq box27679_9_gram2_right_eq box27679_9_gram3_checked box27679_9_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
