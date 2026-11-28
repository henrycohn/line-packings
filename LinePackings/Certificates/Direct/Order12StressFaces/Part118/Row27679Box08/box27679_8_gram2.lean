module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

/-! # Gram checks for row 27679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram1_left.bind (run row27679Orientation.signs 2 0x82717541))).map Grid.toRows)
private def box27679_8_gram2_run0 : Option (Grid 12) := box27679_8_gram2_run0Rows.map Grid.ofRows
private theorem box27679_8_gram2_run0_eq : (box27679_8_gram1_left.bind (run row27679Orientation.signs 2 0x82717541)) = box27679_8_gram2_run0 := by decide +kernel

private theorem box27679_8_gram2_run : box27679_8_gram1_left.bind (run row27679Orientation.signs 2 0x82717541) = box27679_8_gram2_run0 :=
  box27679_8_gram2_run0_eq

private def box27679_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram2_run0 0 0 1 7 (-138200442872082) false).map Grid.toRows)
private def box27679_8_gram2_left : Option (Grid 12) := box27679_8_gram2_leftRows.map Grid.ofRows
private theorem box27679_8_gram2_left_eq : splitChild? row27679Orientation.signs box27679_8_gram2_run0 0 0 1 7 (-138200442872082) false = box27679_8_gram2_left := by decide +kernel

private def box27679_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram2_run0 0 0 1 7 (-138200442872082) true).map Grid.toRows)
private def box27679_8_gram2_right : Option (Grid 12) := box27679_8_gram2_rightRows.map Grid.ofRows
private theorem box27679_8_gram2_right_eq : splitChild? row27679Orientation.signs box27679_8_gram2_run0 0 0 1 7 (-138200442872082) true = box27679_8_gram2_right := by decide +kernel

private def box27679_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram2_left.bind (run row27679Orientation.signs 12 0x73217130321071a5a17270212130321021a7a17532717541))).map Grid.toRows)
private def box27679_8_gram3_run0 : Option (Grid 12) := box27679_8_gram3_run0Rows.map Grid.ofRows
private theorem box27679_8_gram3_run0_eq : (box27679_8_gram2_left.bind (run row27679Orientation.signs 12 0x73217130321071a5a17270212130321021a7a17532717541)) = box27679_8_gram3_run0 := by decide +kernel

private theorem box27679_8_gram3_run : box27679_8_gram2_left.bind (run row27679Orientation.signs 12 0x73217130321071a5a17270212130321021a7a17532717541) = box27679_8_gram3_run0 :=
  box27679_8_gram3_run0_eq

def box27679_8_gram3 : Tree 12 := .close 12 0x73217130321071a5a17270212130321021a7a17532717541
private theorem box27679_8_gram3_checked : box27679_8_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram3_run (by decide +kernel)

private theorem box27679_8_gram4_run : box27679_8_gram2_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram2_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram2_right

private def box27679_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram2_right 0 0 3 4 (88515363582460) false).map Grid.toRows)
private def box27679_8_gram4_left : Option (Grid 12) := box27679_8_gram4_leftRows.map Grid.ofRows
private theorem box27679_8_gram4_left_eq : splitChild? row27679Orientation.signs box27679_8_gram2_right 0 0 3 4 (88515363582460) false = box27679_8_gram4_left := by decide +kernel

private def box27679_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram2_right 0 0 3 4 (88515363582460) true).map Grid.toRows)
private def box27679_8_gram4_right : Option (Grid 12) := box27679_8_gram4_rightRows.map Grid.ofRows
private theorem box27679_8_gram4_right_eq : splitChild? row27679Orientation.signs box27679_8_gram2_right 0 0 3 4 (88515363582460) true = box27679_8_gram4_right := by decide +kernel

private def box27679_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram4_left.bind (run row27679Orientation.signs 8 0x319663b46194b384b364649391436431))).map Grid.toRows)
private def box27679_8_gram5_run0 : Option (Grid 12) := box27679_8_gram5_run0Rows.map Grid.ofRows
private theorem box27679_8_gram5_run0_eq : (box27679_8_gram4_left.bind (run row27679Orientation.signs 8 0x319663b46194b384b364649391436431)) = box27679_8_gram5_run0 := by decide +kernel

private theorem box27679_8_gram5_run : box27679_8_gram4_left.bind (run row27679Orientation.signs 8 0x319663b46194b384b364649391436431) = box27679_8_gram5_run0 :=
  box27679_8_gram5_run0_eq

def box27679_8_gram5 : Tree 12 := .close 8 0x319663b46194b384b364649391436431
private theorem box27679_8_gram5_checked : box27679_8_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram5_run (by decide +kernel)

private theorem box27679_8_gram6_run : box27679_8_gram4_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram4_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram4_right

private def box27679_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram4_right 0 0 1 7 (-118872208126417) false).map Grid.toRows)
private def box27679_8_gram6_left : Option (Grid 12) := box27679_8_gram6_leftRows.map Grid.ofRows
private theorem box27679_8_gram6_left_eq : splitChild? row27679Orientation.signs box27679_8_gram4_right 0 0 1 7 (-118872208126417) false = box27679_8_gram6_left := by decide +kernel

private def box27679_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram4_right 0 0 1 7 (-118872208126417) true).map Grid.toRows)
private def box27679_8_gram6_right : Option (Grid 12) := box27679_8_gram6_rightRows.map Grid.ofRows
private theorem box27679_8_gram6_right_eq : splitChild? row27679Orientation.signs box27679_8_gram4_right 0 0 1 7 (-118872208126417) true = box27679_8_gram6_right := by decide +kernel

private def box27679_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram6_left.bind (run row27679Orientation.signs 10 0x85a75471a341a8212130a175a471327175417341))).map Grid.toRows)
private def box27679_8_gram7_run0 : Option (Grid 12) := box27679_8_gram7_run0Rows.map Grid.ofRows
private theorem box27679_8_gram7_run0_eq : (box27679_8_gram6_left.bind (run row27679Orientation.signs 10 0x85a75471a341a8212130a175a471327175417341)) = box27679_8_gram7_run0 := by decide +kernel

private theorem box27679_8_gram7_run : box27679_8_gram6_left.bind (run row27679Orientation.signs 10 0x85a75471a341a8212130a175a471327175417341) = box27679_8_gram7_run0 :=
  box27679_8_gram7_run0_eq

private def box27679_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram7_run0 0 0 3 4 (107729635097420) false).map Grid.toRows)
private def box27679_8_gram7_left : Option (Grid 12) := box27679_8_gram7_leftRows.map Grid.ofRows
private theorem box27679_8_gram7_left_eq : splitChild? row27679Orientation.signs box27679_8_gram7_run0 0 0 3 4 (107729635097420) false = box27679_8_gram7_left := by decide +kernel

private def box27679_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram7_run0 0 0 3 4 (107729635097420) true).map Grid.toRows)
private def box27679_8_gram7_right : Option (Grid 12) := box27679_8_gram7_rightRows.map Grid.ofRows
private theorem box27679_8_gram7_right_eq : splitChild? row27679Orientation.signs box27679_8_gram7_run0 0 0 3 4 (107729635097420) true = box27679_8_gram7_right := by decide +kernel

private def box27679_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram7_left.bind (run row27679Orientation.signs 4 0x5483854353415431))).map Grid.toRows)
private def box27679_8_gram8_run0 : Option (Grid 12) := box27679_8_gram8_run0Rows.map Grid.ofRows
private theorem box27679_8_gram8_run0_eq : (box27679_8_gram7_left.bind (run row27679Orientation.signs 4 0x5483854353415431)) = box27679_8_gram8_run0 := by decide +kernel

private theorem box27679_8_gram8_run : box27679_8_gram7_left.bind (run row27679Orientation.signs 4 0x5483854353415431) = box27679_8_gram8_run0 :=
  box27679_8_gram8_run0_eq

def box27679_8_gram8 : Tree 12 := .close 4 0x5483854353415431
private theorem box27679_8_gram8_checked : box27679_8_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram8_run (by decide +kernel)

private def box27679_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram7_right.bind (run row27679Orientation.signs 6 0x75a3a387a354a47173415341))).map Grid.toRows)
private def box27679_8_gram9_run0 : Option (Grid 12) := box27679_8_gram9_run0Rows.map Grid.ofRows
private theorem box27679_8_gram9_run0_eq : (box27679_8_gram7_right.bind (run row27679Orientation.signs 6 0x75a3a387a354a47173415341)) = box27679_8_gram9_run0 := by decide +kernel

private theorem box27679_8_gram9_run : box27679_8_gram7_right.bind (run row27679Orientation.signs 6 0x75a3a387a354a47173415341) = box27679_8_gram9_run0 :=
  box27679_8_gram9_run0_eq

def box27679_8_gram9 : Tree 12 := .close 6 0x75a3a387a354a47173415341
private theorem box27679_8_gram9_checked : box27679_8_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram9_run (by decide +kernel)

def box27679_8_gram7 : Tree 12 := .split 10 0x85a75471a341a8212130a175a471327175417341 3 4 (107729635097420) box27679_8_gram8 box27679_8_gram9
private theorem box27679_8_gram7_checked : box27679_8_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram7_run box27679_8_gram7_left_eq box27679_8_gram7_right_eq box27679_8_gram8_checked box27679_8_gram9_checked

private def box27679_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram6_right.bind (run row27679Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27679_8_gram10_run0 : Option (Grid 12) := box27679_8_gram10_run0Rows.map Grid.ofRows
private theorem box27679_8_gram10_run0_eq : (box27679_8_gram6_right.bind (run row27679Orientation.signs 1 0x5471)) = box27679_8_gram10_run0 := by decide +kernel

private theorem box27679_8_gram10_run : box27679_8_gram6_right.bind (run row27679Orientation.signs 1 0x5471) = box27679_8_gram10_run0 :=
  box27679_8_gram10_run0_eq

private def box27679_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram10_run0 0 0 3 4 (107729635097420) false).map Grid.toRows)
private def box27679_8_gram10_left : Option (Grid 12) := box27679_8_gram10_leftRows.map Grid.ofRows
private theorem box27679_8_gram10_left_eq : splitChild? row27679Orientation.signs box27679_8_gram10_run0 0 0 3 4 (107729635097420) false = box27679_8_gram10_left := by decide +kernel

private def box27679_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram10_run0 0 0 3 4 (107729635097420) true).map Grid.toRows)
private def box27679_8_gram10_right : Option (Grid 12) := box27679_8_gram10_rightRows.map Grid.ofRows
private theorem box27679_8_gram10_right_eq : splitChild? row27679Orientation.signs box27679_8_gram10_run0 0 0 3 4 (107729635097420) true = box27679_8_gram10_right := by decide +kernel

private def box27679_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram10_left.bind (run row27679Orientation.signs 19 0x75bab5a7b796b7a5b643b54354719741b384b364649375637653914375417341534164315431))).map Grid.toRows)
private def box27679_8_gram11_run0 : Option (Grid 12) := box27679_8_gram11_run0Rows.map Grid.ofRows
private theorem box27679_8_gram11_run0_eq : (box27679_8_gram10_left.bind (run row27679Orientation.signs 19 0x75bab5a7b796b7a5b643b54354719741b384b364649375637653914375417341534164315431)) = box27679_8_gram11_run0 := by decide +kernel

private theorem box27679_8_gram11_run : box27679_8_gram10_left.bind (run row27679Orientation.signs 19 0x75bab5a7b796b7a5b643b54354719741b384b364649375637653914375417341534164315431) = box27679_8_gram11_run0 :=
  box27679_8_gram11_run0_eq

def box27679_8_gram11 : Tree 12 := .close 19 0x75bab5a7b796b7a5b643b54354719741b384b364649375637653914375417341534164315431
private theorem box27679_8_gram11_checked : box27679_8_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram11_run (by decide +kernel)

private def box27679_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram10_right.bind (run row27679Orientation.signs 23 0xa82121303210a175819375635341984021303210a397804354719741213080737563914390433271734170414031))).map Grid.toRows)
private def box27679_8_gram12_run0 : Option (Grid 12) := box27679_8_gram12_run0Rows.map Grid.ofRows
private theorem box27679_8_gram12_run0_eq : (box27679_8_gram10_right.bind (run row27679Orientation.signs 23 0xa82121303210a175819375635341984021303210a397804354719741213080737563914390433271734170414031)) = box27679_8_gram12_run0 := by decide +kernel

private theorem box27679_8_gram12_run : box27679_8_gram10_right.bind (run row27679Orientation.signs 23 0xa82121303210a175819375635341984021303210a397804354719741213080737563914390433271734170414031) = box27679_8_gram12_run0 :=
  box27679_8_gram12_run0_eq

private def box27679_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram12_run0 0 0 1 7 (-109208090753585) false).map Grid.toRows)
private def box27679_8_gram12_left : Option (Grid 12) := box27679_8_gram12_leftRows.map Grid.ofRows
private theorem box27679_8_gram12_left_eq : splitChild? row27679Orientation.signs box27679_8_gram12_run0 0 0 1 7 (-109208090753585) false = box27679_8_gram12_left := by decide +kernel

private def box27679_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram12_run0 0 0 1 7 (-109208090753585) true).map Grid.toRows)
private def box27679_8_gram12_right : Option (Grid 12) := box27679_8_gram12_rightRows.map Grid.ofRows
private theorem box27679_8_gram12_right_eq : splitChild? row27679Orientation.signs box27679_8_gram12_run0 0 0 1 7 (-109208090753585) true = box27679_8_gram12_right := by decide +kernel

private def box27679_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram12_left.bind (run row27679Orientation.signs 17 0xa175a17475a3a4535471a321213053a7a387a175a3547563a4715471327175417341))).map Grid.toRows)
private def box27679_8_gram13_run0 : Option (Grid 12) := box27679_8_gram13_run0Rows.map Grid.ofRows
private theorem box27679_8_gram13_run0_eq : (box27679_8_gram12_left.bind (run row27679Orientation.signs 17 0xa175a17475a3a4535471a321213053a7a387a175a3547563a4715471327175417341)) = box27679_8_gram13_run0 := by decide +kernel

private theorem box27679_8_gram13_run : box27679_8_gram12_left.bind (run row27679Orientation.signs 17 0xa175a17475a3a4535471a321213053a7a387a175a3547563a4715471327175417341) = box27679_8_gram13_run0 :=
  box27679_8_gram13_run0_eq

def box27679_8_gram13 : Tree 12 := .close 17 0xa175a17475a3a4535471a321213053a7a387a175a3547563a4715471327175417341
private theorem box27679_8_gram13_checked : box27679_8_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram13_run (by decide +kernel)

private def box27679_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram12_right.bind (run row27679Orientation.signs 13 0xa175a17475a3a453a387a821a3212130a1758273756332717341))).map Grid.toRows)
private def box27679_8_gram14_run0 : Option (Grid 12) := box27679_8_gram14_run0Rows.map Grid.ofRows
private theorem box27679_8_gram14_run0_eq : (box27679_8_gram12_right.bind (run row27679Orientation.signs 13 0xa175a17475a3a453a387a821a3212130a1758273756332717341)) = box27679_8_gram14_run0 := by decide +kernel

private theorem box27679_8_gram14_run : box27679_8_gram12_right.bind (run row27679Orientation.signs 13 0xa175a17475a3a453a387a821a3212130a1758273756332717341) = box27679_8_gram14_run0 :=
  box27679_8_gram14_run0_eq

def box27679_8_gram14 : Tree 12 := .close 13 0xa175a17475a3a453a387a821a3212130a1758273756332717341
private theorem box27679_8_gram14_checked : box27679_8_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram14_run (by decide +kernel)

def box27679_8_gram12 : Tree 12 := .split 23 0xa82121303210a175819375635341984021303210a397804354719741213080737563914390433271734170414031 1 7 (-109208090753585) box27679_8_gram13 box27679_8_gram14
private theorem box27679_8_gram12_checked : box27679_8_gram12.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram12_run box27679_8_gram12_left_eq box27679_8_gram12_right_eq box27679_8_gram13_checked box27679_8_gram14_checked

def box27679_8_gram10 : Tree 12 := .split 1 0x5471 3 4 (107729635097420) box27679_8_gram11 box27679_8_gram12
private theorem box27679_8_gram10_checked : box27679_8_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram10_run box27679_8_gram10_left_eq box27679_8_gram10_right_eq box27679_8_gram11_checked box27679_8_gram12_checked

def box27679_8_gram6 : Tree 12 := .split 0 0x0 1 7 (-118872208126417) box27679_8_gram7 box27679_8_gram10
private theorem box27679_8_gram6_checked : box27679_8_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram6_run box27679_8_gram6_left_eq box27679_8_gram6_right_eq box27679_8_gram7_checked box27679_8_gram10_checked

def box27679_8_gram4 : Tree 12 := .split 0 0x0 3 4 (88515363582460) box27679_8_gram5 box27679_8_gram6
private theorem box27679_8_gram4_checked : box27679_8_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram4_run box27679_8_gram4_left_eq box27679_8_gram4_right_eq box27679_8_gram5_checked box27679_8_gram6_checked

def box27679_8_gram2 : Tree 12 := .split 2 0x82717541 1 7 (-138200442872082) box27679_8_gram3 box27679_8_gram4
theorem box27679_8_gram2_checked : box27679_8_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram2_run box27679_8_gram2_left_eq box27679_8_gram2_right_eq box27679_8_gram3_checked box27679_8_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
