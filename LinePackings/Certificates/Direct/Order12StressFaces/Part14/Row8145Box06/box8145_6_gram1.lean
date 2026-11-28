module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box06.Bounds

/-! # Gram checks for row 8145 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_6_gram1_run : box8145_6_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram0_left

private def box8145_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram0_left 0 0 5 6 (111246367474310) false).map Grid.toRows)
private def box8145_6_gram1_left : Option (Grid 12) := box8145_6_gram1_leftRows.map Grid.ofRows
private theorem box8145_6_gram1_left_eq : splitChild? row8145Orientation.signs box8145_6_gram0_left 0 0 5 6 (111246367474310) false = box8145_6_gram1_left := by decide +kernel

private def box8145_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram0_left 0 0 5 6 (111246367474310) true).map Grid.toRows)
private def box8145_6_gram1_right : Option (Grid 12) := box8145_6_gram1_rightRows.map Grid.ofRows
private theorem box8145_6_gram1_right_eq : splitChild? row8145Orientation.signs box8145_6_gram0_left 0 0 5 6 (111246367474310) true = box8145_6_gram1_right := by decide +kernel

private theorem box8145_6_gram2_run : box8145_6_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram1_left

private def box8145_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram1_left 0 0 1 5 (-17117248258379) false).map Grid.toRows)
private def box8145_6_gram2_left : Option (Grid 12) := box8145_6_gram2_leftRows.map Grid.ofRows
private theorem box8145_6_gram2_left_eq : splitChild? row8145Orientation.signs box8145_6_gram1_left 0 0 1 5 (-17117248258379) false = box8145_6_gram2_left := by decide +kernel

private def box8145_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram1_left 0 0 1 5 (-17117248258379) true).map Grid.toRows)
private def box8145_6_gram2_right : Option (Grid 12) := box8145_6_gram2_rightRows.map Grid.ofRows
private theorem box8145_6_gram2_right_eq : splitChild? row8145Orientation.signs box8145_6_gram1_left 0 0 1 5 (-17117248258379) true = box8145_6_gram2_right := by decide +kernel

private def box8145_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram2_left.bind (run row8145Orientation.signs 4 0xa195819491546521))).map Grid.toRows)
private def box8145_6_gram3_run0 : Option (Grid 12) := box8145_6_gram3_run0Rows.map Grid.ofRows
private theorem box8145_6_gram3_run0_eq : (box8145_6_gram2_left.bind (run row8145Orientation.signs 4 0xa195819491546521)) = box8145_6_gram3_run0 := by decide +kernel

private theorem box8145_6_gram3_run : box8145_6_gram2_left.bind (run row8145Orientation.signs 4 0xa195819491546521) = box8145_6_gram3_run0 :=
  box8145_6_gram3_run0_eq

private def box8145_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram3_run0 0 0 5 6 (69609247839110) false).map Grid.toRows)
private def box8145_6_gram3_left : Option (Grid 12) := box8145_6_gram3_leftRows.map Grid.ofRows
private theorem box8145_6_gram3_left_eq : splitChild? row8145Orientation.signs box8145_6_gram3_run0 0 0 5 6 (69609247839110) false = box8145_6_gram3_left := by decide +kernel

private def box8145_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram3_run0 0 0 5 6 (69609247839110) true).map Grid.toRows)
private def box8145_6_gram3_right : Option (Grid 12) := box8145_6_gram3_rightRows.map Grid.ofRows
private theorem box8145_6_gram3_right_eq : splitChild? row8145Orientation.signs box8145_6_gram3_run0 0 0 5 6 (69609247839110) true = box8145_6_gram3_right := by decide +kernel

private def box8145_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram3_left.bind (run row8145Orientation.signs 32 0xa18686a561a5a1848564615486a2a46186518241542182a681a651a6a265a1652165a1842184615465a2a162a45251425461865182a6a26581652184516465a28651824182a6a2658165215454618651))).map Grid.toRows)
private def box8145_6_gram4_run0 : Option (Grid 12) := box8145_6_gram4_run0Rows.map Grid.ofRows
private theorem box8145_6_gram4_run0_eq : (box8145_6_gram3_left.bind (run row8145Orientation.signs 32 0xa18686a561a5a1848564615486a2a46186518241542182a681a651a6a265a1652165a1842184615465a2a162a45251425461865182a6a26581652184516465a28651824182a6a2658165215454618651)) = box8145_6_gram4_run0 := by decide +kernel

private def box8145_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram4_run0.bind (run row8145Orientation.signs 8 0xa18686a561a5a1848564615486a2a461))).map Grid.toRows)
private def box8145_6_gram4_run32 : Option (Grid 12) := box8145_6_gram4_run32Rows.map Grid.ofRows
private theorem box8145_6_gram4_run32_eq : (box8145_6_gram4_run0.bind (run row8145Orientation.signs 8 0xa18686a561a5a1848564615486a2a461)) = box8145_6_gram4_run32 := by decide +kernel

private theorem box8145_6_gram4_run : box8145_6_gram3_left.bind (run row8145Orientation.signs 40 0xa18686a561a5a1848564615486a2a46186518241542182a681a651a6a265a1652165a1842184615465a2a162a45251425461865182a6a26581652184516465a28651824182a6a2658165215454618651) = box8145_6_gram4_run32 :=
  run_from_eq row8145Orientation.signs 32 8 0xa18686a561a5a1848564615486a2a46186518241542182a681a651a6a265a1652165a1842184615465a2a162a45251425461865182a6a26581652184516465a28651824182a6a2658165215454618651 box8145_6_gram4_run0_eq (box8145_6_gram4_run32_eq)

def box8145_6_gram4 : Tree 12 := .close 40 0xa18686a561a5a1848564615486a2a46186518241542182a681a651a6a265a1652165a1842184615465a2a162a45251425461865182a6a26581652184516465a28651824182a6a2658165215454618651
private theorem box8145_6_gram4_checked : box8145_6_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram4_run (by decide +kernel)

private def box8145_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram3_right.bind (run row8145Orientation.signs 9 0x61a5a184a461a16581655164865461545461))).map Grid.toRows)
private def box8145_6_gram5_run0 : Option (Grid 12) := box8145_6_gram5_run0Rows.map Grid.ofRows
private theorem box8145_6_gram5_run0_eq : (box8145_6_gram3_right.bind (run row8145Orientation.signs 9 0x61a5a184a461a16581655164865461545461)) = box8145_6_gram5_run0 := by decide +kernel

private theorem box8145_6_gram5_run : box8145_6_gram3_right.bind (run row8145Orientation.signs 9 0x61a5a184a461a16581655164865461545461) = box8145_6_gram5_run0 :=
  box8145_6_gram5_run0_eq

def box8145_6_gram5 : Tree 12 := .close 9 0x61a5a184a461a16581655164865461545461
private theorem box8145_6_gram5_checked : box8145_6_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram5_run (by decide +kernel)

def box8145_6_gram3 : Tree 12 := .split 4 0xa195819491546521 5 6 (69609247839110) box8145_6_gram4 box8145_6_gram5
private theorem box8145_6_gram3_checked : box8145_6_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram3_run box8145_6_gram3_left_eq box8145_6_gram3_right_eq box8145_6_gram4_checked box8145_6_gram5_checked

private theorem box8145_6_gram6_run : box8145_6_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram2_right

private def box8145_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram2_right 0 0 4 5 (84594702472805) false).map Grid.toRows)
private def box8145_6_gram6_left : Option (Grid 12) := box8145_6_gram6_leftRows.map Grid.ofRows
private theorem box8145_6_gram6_left_eq : splitChild? row8145Orientation.signs box8145_6_gram2_right 0 0 4 5 (84594702472805) false = box8145_6_gram6_left := by decide +kernel

private def box8145_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram2_right 0 0 4 5 (84594702472805) true).map Grid.toRows)
private def box8145_6_gram6_right : Option (Grid 12) := box8145_6_gram6_rightRows.map Grid.ofRows
private theorem box8145_6_gram6_right_eq : splitChild? row8145Orientation.signs box8145_6_gram2_right 0 0 4 5 (84594702472805) true = box8145_6_gram6_right := by decide +kernel

private theorem box8145_6_gram7_run : box8145_6_gram6_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram6_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram6_left

private def box8145_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram6_left 0 0 5 6 (65655237780144) false).map Grid.toRows)
private def box8145_6_gram7_left : Option (Grid 12) := box8145_6_gram7_leftRows.map Grid.ofRows
private theorem box8145_6_gram7_left_eq : splitChild? row8145Orientation.signs box8145_6_gram6_left 0 0 5 6 (65655237780144) false = box8145_6_gram7_left := by decide +kernel

private def box8145_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram6_left 0 0 5 6 (65655237780144) true).map Grid.toRows)
private def box8145_6_gram7_right : Option (Grid 12) := box8145_6_gram7_rightRows.map Grid.ofRows
private theorem box8145_6_gram7_right_eq : splitChild? row8145Orientation.signs box8145_6_gram6_left 0 0 5 6 (65655237780144) true = box8145_6_gram7_right := by decide +kernel

private def box8145_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram7_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265))).map Grid.toRows)
private def box8145_6_gram8_run0 : Option (Grid 12) := box8145_6_gram8_run0Rows.map Grid.ofRows
private theorem box8145_6_gram8_run0_eq : (box8145_6_gram7_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265)) = box8145_6_gram8_run0 := by decide +kernel

private theorem box8145_6_gram8_run : box8145_6_gram7_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265) = box8145_6_gram8_run0 :=
  box8145_6_gram8_run0_eq

def box8145_6_gram8 : Tree 12 := .close 6 0xa652a26565a2a26565a2a265
private theorem box8145_6_gram8_checked : box8145_6_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram8_run (by decide +kernel)

private def box8145_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram7_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_6_gram9_run0 : Option (Grid 12) := box8145_6_gram9_run0Rows.map Grid.ofRows
private theorem box8145_6_gram9_run0_eq : (box8145_6_gram7_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_6_gram9_run0 := by decide +kernel

private theorem box8145_6_gram9_run : box8145_6_gram7_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_6_gram9_run0 :=
  box8145_6_gram9_run0_eq

private def box8145_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram9_run0 0 0 1 5 (20131282199191) false).map Grid.toRows)
private def box8145_6_gram9_left : Option (Grid 12) := box8145_6_gram9_leftRows.map Grid.ofRows
private theorem box8145_6_gram9_left_eq : splitChild? row8145Orientation.signs box8145_6_gram9_run0 0 0 1 5 (20131282199191) false = box8145_6_gram9_left := by decide +kernel

private def box8145_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram9_run0 0 0 1 5 (20131282199191) true).map Grid.toRows)
private def box8145_6_gram9_right : Option (Grid 12) := box8145_6_gram9_rightRows.map Grid.ofRows
private theorem box8145_6_gram9_right_eq : splitChild? row8145Orientation.signs box8145_6_gram9_run0 0 0 1 5 (20131282199191) true = box8145_6_gram9_right := by decide +kernel

private def box8145_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram9_left.bind (run row8145Orientation.signs 1 0xa152))).map Grid.toRows)
private def box8145_6_gram10_run0 : Option (Grid 12) := box8145_6_gram10_run0Rows.map Grid.ofRows
private theorem box8145_6_gram10_run0_eq : (box8145_6_gram9_left.bind (run row8145Orientation.signs 1 0xa152)) = box8145_6_gram10_run0 := by decide +kernel

private theorem box8145_6_gram10_run : box8145_6_gram9_left.bind (run row8145Orientation.signs 1 0xa152) = box8145_6_gram10_run0 :=
  box8145_6_gram10_run0_eq

private def box8145_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram10_run0 0 0 4 5 (52329405279391) false).map Grid.toRows)
private def box8145_6_gram10_left : Option (Grid 12) := box8145_6_gram10_leftRows.map Grid.ofRows
private theorem box8145_6_gram10_left_eq : splitChild? row8145Orientation.signs box8145_6_gram10_run0 0 0 4 5 (52329405279391) false = box8145_6_gram10_left := by decide +kernel

private def box8145_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram10_run0 0 0 4 5 (52329405279391) true).map Grid.toRows)
private def box8145_6_gram10_right : Option (Grid 12) := box8145_6_gram10_rightRows.map Grid.ofRows
private theorem box8145_6_gram10_right_eq : splitChild? row8145Orientation.signs box8145_6_gram10_run0 0 0 4 5 (52329405279391) true = box8145_6_gram10_right := by decide +kernel

private def box8145_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram10_left.bind (run row8145Orientation.signs 32 0x8165a1848654a45185418165a1848654a45185418165a1848654a45185418165a1848654a4518541a184a4518165a1848654a45185418165a1848654a46185418165a1848654a46185418165a1848654a461854181658654854186b9a16581659654865461542154))).map Grid.toRows)
private def box8145_6_gram11_run0 : Option (Grid 12) := box8145_6_gram11_run0Rows.map Grid.ofRows
private theorem box8145_6_gram11_run0_eq : (box8145_6_gram10_left.bind (run row8145Orientation.signs 32 0x8165a1848654a45185418165a1848654a45185418165a1848654a45185418165a1848654a4518541a184a4518165a1848654a45185418165a1848654a46185418165a1848654a46185418165a1848654a461854181658654854186b9a16581659654865461542154)) = box8145_6_gram11_run0 := by decide +kernel

private def box8145_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram11_run0.bind (run row8145Orientation.signs 20 0x8165a1848654a45185418165a1848654a45185418165a1848654a45185418165a1848654a4518541))).map Grid.toRows)
private def box8145_6_gram11_run32 : Option (Grid 12) := box8145_6_gram11_run32Rows.map Grid.ofRows
private theorem box8145_6_gram11_run32_eq : (box8145_6_gram11_run0.bind (run row8145Orientation.signs 20 0x8165a1848654a45185418165a1848654a45185418165a1848654a45185418165a1848654a4518541)) = box8145_6_gram11_run32 := by decide +kernel

private theorem box8145_6_gram11_run : box8145_6_gram10_left.bind (run row8145Orientation.signs 52 0x8165a1848654a45185418165a1848654a45185418165a1848654a45185418165a1848654a4518541a184a4518165a1848654a45185418165a1848654a46185418165a1848654a46185418165a1848654a461854181658654854186b9a16581659654865461542154) = box8145_6_gram11_run32 :=
  run_from_eq row8145Orientation.signs 32 20 0x8165a1848654a45185418165a1848654a45185418165a1848654a45185418165a1848654a4518541a184a4518165a1848654a45185418165a1848654a46185418165a1848654a46185418165a1848654a461854181658654854186b9a16581659654865461542154 box8145_6_gram11_run0_eq (box8145_6_gram11_run32_eq)

private def box8145_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram11_run32 0 0 5 6 (88450802627227) false).map Grid.toRows)
private def box8145_6_gram11_left : Option (Grid 12) := box8145_6_gram11_leftRows.map Grid.ofRows
private theorem box8145_6_gram11_left_eq : splitChild? row8145Orientation.signs box8145_6_gram11_run32 0 0 5 6 (88450802627227) false = box8145_6_gram11_left := by decide +kernel

private def box8145_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram11_run32 0 0 5 6 (88450802627227) true).map Grid.toRows)
private def box8145_6_gram11_right : Option (Grid 12) := box8145_6_gram11_rightRows.map Grid.ofRows
private theorem box8145_6_gram11_right_eq : splitChild? row8145Orientation.signs box8145_6_gram11_run32 0 0 5 6 (88450802627227) true = box8145_6_gram11_right := by decide +kernel

private def box8145_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram11_left.bind (run row8145Orientation.signs 11 0x51a6a18686a561a5a1848651a451854181a6a1658651))).map Grid.toRows)
private def box8145_6_gram12_run0 : Option (Grid 12) := box8145_6_gram12_run0Rows.map Grid.ofRows
private theorem box8145_6_gram12_run0_eq : (box8145_6_gram11_left.bind (run row8145Orientation.signs 11 0x51a6a18686a561a5a1848651a451854181a6a1658651)) = box8145_6_gram12_run0 := by decide +kernel

private theorem box8145_6_gram12_run : box8145_6_gram11_left.bind (run row8145Orientation.signs 11 0x51a6a18686a561a5a1848651a451854181a6a1658651) = box8145_6_gram12_run0 :=
  box8145_6_gram12_run0_eq

def box8145_6_gram12 : Tree 12 := .close 11 0x51a6a18686a561a5a1848651a451854181a6a1658651
private theorem box8145_6_gram12_checked : box8145_6_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram12_run (by decide +kernel)

private def box8145_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram11_right.bind (run row8145Orientation.signs 23 0xa68286a18651a25182412130321061a885a682a642a681a651a621a686a561a5a465a265a165a18486546154a451))).map Grid.toRows)
private def box8145_6_gram13_run0 : Option (Grid 12) := box8145_6_gram13_run0Rows.map Grid.ofRows
private theorem box8145_6_gram13_run0_eq : (box8145_6_gram11_right.bind (run row8145Orientation.signs 23 0xa68286a18651a25182412130321061a885a682a642a681a651a621a686a561a5a465a265a165a18486546154a451)) = box8145_6_gram13_run0 := by decide +kernel

private theorem box8145_6_gram13_run : box8145_6_gram11_right.bind (run row8145Orientation.signs 23 0xa68286a18651a25182412130321061a885a682a642a681a651a621a686a561a5a465a265a165a18486546154a451) = box8145_6_gram13_run0 :=
  box8145_6_gram13_run0_eq

def box8145_6_gram13 : Tree 12 := .close 23 0xa68286a18651a25182412130321061a885a682a642a681a651a621a686a561a5a465a265a165a18486546154a451
private theorem box8145_6_gram13_checked : box8145_6_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram13_run (by decide +kernel)

def box8145_6_gram11 : Tree 12 := .split 52 0x8165a1848654a45185418165a1848654a45185418165a1848654a45185418165a1848654a4518541a184a4518165a1848654a45185418165a1848654a46185418165a1848654a46185418165a1848654a461854181658654854186b9a16581659654865461542154 5 6 (88450802627227) box8145_6_gram12 box8145_6_gram13
private theorem box8145_6_gram11_checked : box8145_6_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram11_run box8145_6_gram11_left_eq box8145_6_gram11_right_eq box8145_6_gram12_checked box8145_6_gram13_checked

private def box8145_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram10_right.bind (run row8145Orientation.signs 12 0x61a8a19881a6a1848691a4619651a1658194915461546541))).map Grid.toRows)
private def box8145_6_gram14_run0 : Option (Grid 12) := box8145_6_gram14_run0Rows.map Grid.ofRows
private theorem box8145_6_gram14_run0_eq : (box8145_6_gram10_right.bind (run row8145Orientation.signs 12 0x61a8a19881a6a1848691a4619651a1658194915461546541)) = box8145_6_gram14_run0 := by decide +kernel

private theorem box8145_6_gram14_run : box8145_6_gram10_right.bind (run row8145Orientation.signs 12 0x61a8a19881a6a1848691a4619651a1658194915461546541) = box8145_6_gram14_run0 :=
  box8145_6_gram14_run0_eq

def box8145_6_gram14 : Tree 12 := .close 12 0x61a8a19881a6a1848691a4619651a1658194915461546541
private theorem box8145_6_gram14_checked : box8145_6_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram14_run (by decide +kernel)

def box8145_6_gram10 : Tree 12 := .split 1 0xa152 4 5 (52329405279391) box8145_6_gram11 box8145_6_gram14
private theorem box8145_6_gram10_checked : box8145_6_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram10_run box8145_6_gram10_left_eq box8145_6_gram10_right_eq box8145_6_gram11_checked box8145_6_gram14_checked

private def box8145_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152))).map Grid.toRows)
private def box8145_6_gram15_run0 : Option (Grid 12) := box8145_6_gram15_run0Rows.map Grid.ofRows
private theorem box8145_6_gram15_run0_eq : (box8145_6_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152)) = box8145_6_gram15_run0 := by decide +kernel

private theorem box8145_6_gram15_run : box8145_6_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152) = box8145_6_gram15_run0 :=
  box8145_6_gram15_run0_eq

private def box8145_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram15_run0 0 0 4 5 (52329405279391) false).map Grid.toRows)
private def box8145_6_gram15_left : Option (Grid 12) := box8145_6_gram15_leftRows.map Grid.ofRows
private theorem box8145_6_gram15_left_eq : splitChild? row8145Orientation.signs box8145_6_gram15_run0 0 0 4 5 (52329405279391) false = box8145_6_gram15_left := by decide +kernel

private def box8145_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram15_run0 0 0 4 5 (52329405279391) true).map Grid.toRows)
private def box8145_6_gram15_right : Option (Grid 12) := box8145_6_gram15_rightRows.map Grid.ofRows
private theorem box8145_6_gram15_right_eq : splitChild? row8145Orientation.signs box8145_6_gram15_run0 0 0 4 5 (52329405279391) true = box8145_6_gram15_right := by decide +kernel

private def box8145_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram15_left.bind (run row8145Orientation.signs 2 0x86b99654))).map Grid.toRows)
private def box8145_6_gram16_run0 : Option (Grid 12) := box8145_6_gram16_run0Rows.map Grid.ofRows
private theorem box8145_6_gram16_run0_eq : (box8145_6_gram15_left.bind (run row8145Orientation.signs 2 0x86b99654)) = box8145_6_gram16_run0 := by decide +kernel

private theorem box8145_6_gram16_run : box8145_6_gram15_left.bind (run row8145Orientation.signs 2 0x86b99654) = box8145_6_gram16_run0 :=
  box8145_6_gram16_run0_eq

private def box8145_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram16_run0 0 0 5 6 (88450802627227) false).map Grid.toRows)
private def box8145_6_gram16_left : Option (Grid 12) := box8145_6_gram16_leftRows.map Grid.ofRows
private theorem box8145_6_gram16_left_eq : splitChild? row8145Orientation.signs box8145_6_gram16_run0 0 0 5 6 (88450802627227) false = box8145_6_gram16_left := by decide +kernel

private def box8145_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram16_run0 0 0 5 6 (88450802627227) true).map Grid.toRows)
private def box8145_6_gram16_right : Option (Grid 12) := box8145_6_gram16_rightRows.map Grid.ofRows
private theorem box8145_6_gram16_right_eq : splitChild? row8145Orientation.signs box8145_6_gram16_run0 0 0 5 6 (88450802627227) true = box8145_6_gram16_right := by decide +kernel

private def box8145_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram16_left.bind (run row8145Orientation.signs 32 0x21a682a58165a1848654504240518541816586545042405185418165865450424051854181658654504240518541a46581658654a4525042402121303210a265a1652165))).map Grid.toRows)
private def box8145_6_gram17_run0 : Option (Grid 12) := box8145_6_gram17_run0Rows.map Grid.ofRows
private theorem box8145_6_gram17_run0_eq : (box8145_6_gram16_left.bind (run row8145Orientation.signs 32 0x21a682a58165a1848654504240518541816586545042405185418165865450424051854181658654504240518541a46581658654a4525042402121303210a265a1652165)) = box8145_6_gram17_run0 := by decide +kernel

private def box8145_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram17_run0.bind (run row8145Orientation.signs 2 0x21a682a5))).map Grid.toRows)
private def box8145_6_gram17_run32 : Option (Grid 12) := box8145_6_gram17_run32Rows.map Grid.ofRows
private theorem box8145_6_gram17_run32_eq : (box8145_6_gram17_run0.bind (run row8145Orientation.signs 2 0x21a682a5)) = box8145_6_gram17_run32 := by decide +kernel

private theorem box8145_6_gram17_run : box8145_6_gram16_left.bind (run row8145Orientation.signs 34 0x21a682a58165a1848654504240518541816586545042405185418165865450424051854181658654504240518541a46581658654a4525042402121303210a265a1652165) = box8145_6_gram17_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x21a682a58165a1848654504240518541816586545042405185418165865450424051854181658654504240518541a46581658654a4525042402121303210a265a1652165 box8145_6_gram17_run0_eq (box8145_6_gram17_run32_eq)

private def box8145_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram17_run32 0 0 1 5 (38755547427976) false).map Grid.toRows)
private def box8145_6_gram17_left : Option (Grid 12) := box8145_6_gram17_leftRows.map Grid.ofRows
private theorem box8145_6_gram17_left_eq : splitChild? row8145Orientation.signs box8145_6_gram17_run32 0 0 1 5 (38755547427976) false = box8145_6_gram17_left := by decide +kernel

private def box8145_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram17_run32 0 0 1 5 (38755547427976) true).map Grid.toRows)
private def box8145_6_gram17_right : Option (Grid 12) := box8145_6_gram17_rightRows.map Grid.ofRows
private theorem box8145_6_gram17_right_eq : splitChild? row8145Orientation.signs box8145_6_gram17_run32 0 0 1 5 (38755547427976) true = box8145_6_gram17_right := by decide +kernel

private def box8145_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram17_left.bind (run row8145Orientation.signs 19 0xa18686a561a5a1848654a15285412130321081a686a521a5a165a18486546154854121303210))).map Grid.toRows)
private def box8145_6_gram18_run0 : Option (Grid 12) := box8145_6_gram18_run0Rows.map Grid.ofRows
private theorem box8145_6_gram18_run0_eq : (box8145_6_gram17_left.bind (run row8145Orientation.signs 19 0xa18686a561a5a1848654a15285412130321081a686a521a5a165a18486546154854121303210)) = box8145_6_gram18_run0 := by decide +kernel

private theorem box8145_6_gram18_run : box8145_6_gram17_left.bind (run row8145Orientation.signs 19 0xa18686a561a5a1848654a15285412130321081a686a521a5a165a18486546154854121303210) = box8145_6_gram18_run0 :=
  box8145_6_gram18_run0_eq

def box8145_6_gram18 : Tree 12 := .close 19 0xa18686a561a5a1848654a15285412130321081a686a521a5a165a18486546154854121303210
private theorem box8145_6_gram18_checked : box8145_6_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram18_run (by decide +kernel)

private def box8145_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram17_right.bind (run row8145Orientation.signs 22 0x40a8a48686a580a5a0848654a0626051405185418041803181a6865461548342504240518541824143103210))).map Grid.toRows)
private def box8145_6_gram19_run0 : Option (Grid 12) := box8145_6_gram19_run0Rows.map Grid.ofRows
private theorem box8145_6_gram19_run0_eq : (box8145_6_gram17_right.bind (run row8145Orientation.signs 22 0x40a8a48686a580a5a0848654a0626051405185418041803181a6865461548342504240518541824143103210)) = box8145_6_gram19_run0 := by decide +kernel

private theorem box8145_6_gram19_run : box8145_6_gram17_right.bind (run row8145Orientation.signs 22 0x40a8a48686a580a5a0848654a0626051405185418041803181a6865461548342504240518541824143103210) = box8145_6_gram19_run0 :=
  box8145_6_gram19_run0_eq

def box8145_6_gram19 : Tree 12 := .close 22 0x40a8a48686a580a5a0848654a0626051405185418041803181a6865461548342504240518541824143103210
private theorem box8145_6_gram19_checked : box8145_6_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram19_run (by decide +kernel)

def box8145_6_gram17 : Tree 12 := .split 34 0x21a682a58165a1848654504240518541816586545042405185418165865450424051854181658654504240518541a46581658654a4525042402121303210a265a1652165 1 5 (38755547427976) box8145_6_gram18 box8145_6_gram19
private theorem box8145_6_gram17_checked : box8145_6_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram17_run box8145_6_gram17_left_eq box8145_6_gram17_right_eq box8145_6_gram18_checked box8145_6_gram19_checked

private def box8145_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram16_right.bind (run row8145Orientation.signs 19 0x21a661a5a18481526152854182412130321082a642a6a4658165a45286b9a265216586949654))).map Grid.toRows)
private def box8145_6_gram20_run0 : Option (Grid 12) := box8145_6_gram20_run0Rows.map Grid.ofRows
private theorem box8145_6_gram20_run0_eq : (box8145_6_gram16_right.bind (run row8145Orientation.signs 19 0x21a661a5a18481526152854182412130321082a642a6a4658165a45286b9a265216586949654)) = box8145_6_gram20_run0 := by decide +kernel

private theorem box8145_6_gram20_run : box8145_6_gram16_right.bind (run row8145Orientation.signs 19 0x21a661a5a18481526152854182412130321082a642a6a4658165a45286b9a265216586949654) = box8145_6_gram20_run0 :=
  box8145_6_gram20_run0_eq

def box8145_6_gram20 : Tree 12 := .close 19 0x21a661a5a18481526152854182412130321082a642a6a4658165a45286b9a265216586949654
private theorem box8145_6_gram20_checked : box8145_6_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram20_run (by decide +kernel)

def box8145_6_gram16 : Tree 12 := .split 2 0x86b99654 5 6 (88450802627227) box8145_6_gram17 box8145_6_gram20
private theorem box8145_6_gram16_checked : box8145_6_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram16_run box8145_6_gram16_left_eq box8145_6_gram16_right_eq box8145_6_gram17_checked box8145_6_gram20_checked

private def box8145_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram15_right.bind (run row8145Orientation.signs 32 0x61a8a19886a5a1848654a15285429142a461854121303210a184618421848654a1528142a46185412130321082a686a5a18421848654a152854281428291a46185412130321082a681a686a5a18421848654a152a46185412130321082a681a6a184a1528691a4612130321081a6a184218481928291a4612130321082a6a1842184819286918291a461964182a6a165819496548654925491546154a452))).map Grid.toRows)
private def box8145_6_gram21_run0 : Option (Grid 12) := box8145_6_gram21_run0Rows.map Grid.ofRows
private theorem box8145_6_gram21_run0_eq : (box8145_6_gram15_right.bind (run row8145Orientation.signs 32 0x61a8a19886a5a1848654a15285429142a461854121303210a184618421848654a1528142a46185412130321082a686a5a18421848654a152854281428291a46185412130321082a681a686a5a18421848654a152a46185412130321082a681a6a184a1528691a4612130321081a6a184218481928291a4612130321082a6a1842184819286918291a461964182a6a165819496548654925491546154a452)) = box8145_6_gram21_run0 := by decide +kernel

private def box8145_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram21_run0.bind (run row8145Orientation.signs 32 0x61a8a19886a5a1848654a15285429142a461854121303210a184618421848654a1528142a46185412130321082a686a5a18421848654a152854281428291a46185412130321082a681a686a5a18421848654a152a46185412130321082a6))).map Grid.toRows)
private def box8145_6_gram21_run32 : Option (Grid 12) := box8145_6_gram21_run32Rows.map Grid.ofRows
private theorem box8145_6_gram21_run32_eq : (box8145_6_gram21_run0.bind (run row8145Orientation.signs 32 0x61a8a19886a5a1848654a15285429142a461854121303210a184618421848654a1528142a46185412130321082a686a5a18421848654a152854281428291a46185412130321082a681a686a5a18421848654a152a46185412130321082a6)) = box8145_6_gram21_run32 := by decide +kernel

private def box8145_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram21_run32.bind (run row8145Orientation.signs 15 0x61a8a19886a5a1848654a15285429142a461854121303210a18461842184))).map Grid.toRows)
private def box8145_6_gram21_run64 : Option (Grid 12) := box8145_6_gram21_run64Rows.map Grid.ofRows
private theorem box8145_6_gram21_run64_eq : (box8145_6_gram21_run32.bind (run row8145Orientation.signs 15 0x61a8a19886a5a1848654a15285429142a461854121303210a18461842184)) = box8145_6_gram21_run64 := by decide +kernel

private theorem box8145_6_gram21_run : box8145_6_gram15_right.bind (run row8145Orientation.signs 79 0x61a8a19886a5a1848654a15285429142a461854121303210a184618421848654a1528142a46185412130321082a686a5a18421848654a152854281428291a46185412130321082a681a686a5a18421848654a152a46185412130321082a681a6a184a1528691a4612130321081a6a184218481928291a4612130321082a6a1842184819286918291a461964182a6a165819496548654925491546154a452) = box8145_6_gram21_run64 :=
  run_from_eq row8145Orientation.signs 32 47 0x61a8a19886a5a1848654a15285429142a461854121303210a184618421848654a1528142a46185412130321082a686a5a18421848654a152854281428291a46185412130321082a681a686a5a18421848654a152a46185412130321082a681a6a184a1528691a4612130321081a6a184218481928291a4612130321082a6a1842184819286918291a461964182a6a165819496548654925491546154a452 box8145_6_gram21_run0_eq (run_from_eq row8145Orientation.signs 32 15 0x61a8a19886a5a1848654a15285429142a461854121303210a184618421848654a1528142a46185412130321082a686a5a18421848654a152854281428291a46185412130321082a681a686a5a18421848654a152a46185412130321082a6 box8145_6_gram21_run32_eq (box8145_6_gram21_run64_eq))

def box8145_6_gram21 : Tree 12 := .close 79 0x61a8a19886a5a1848654a15285429142a461854121303210a184618421848654a1528142a46185412130321082a686a5a18421848654a152854281428291a46185412130321082a681a686a5a18421848654a152a46185412130321082a681a6a184a1528691a4612130321081a6a184218481928291a4612130321082a6a1842184819286918291a461964182a6a165819496548654925491546154a452
private theorem box8145_6_gram21_checked : box8145_6_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram21_run (by decide +kernel)

def box8145_6_gram15 : Tree 12 := .split 4 0x213032102165a152 4 5 (52329405279391) box8145_6_gram16 box8145_6_gram21
private theorem box8145_6_gram15_checked : box8145_6_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram15_run box8145_6_gram15_left_eq box8145_6_gram15_right_eq box8145_6_gram16_checked box8145_6_gram21_checked

def box8145_6_gram9 : Tree 12 := .split 1 0xa265 1 5 (20131282199191) box8145_6_gram10 box8145_6_gram15
private theorem box8145_6_gram9_checked : box8145_6_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram9_run box8145_6_gram9_left_eq box8145_6_gram9_right_eq box8145_6_gram10_checked box8145_6_gram15_checked

def box8145_6_gram7 : Tree 12 := .split 0 0x0 5 6 (65655237780144) box8145_6_gram8 box8145_6_gram9
private theorem box8145_6_gram7_checked : box8145_6_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram7_run box8145_6_gram7_left_eq box8145_6_gram7_right_eq box8145_6_gram8_checked box8145_6_gram9_checked

private def box8145_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram6_right.bind (run row8145Orientation.signs 4 0xa152a26565415164))).map Grid.toRows)
private def box8145_6_gram22_run0 : Option (Grid 12) := box8145_6_gram22_run0Rows.map Grid.ofRows
private theorem box8145_6_gram22_run0_eq : (box8145_6_gram6_right.bind (run row8145Orientation.signs 4 0xa152a26565415164)) = box8145_6_gram22_run0 := by decide +kernel

private theorem box8145_6_gram22_run : box8145_6_gram6_right.bind (run row8145Orientation.signs 4 0xa152a26565415164) = box8145_6_gram22_run0 :=
  box8145_6_gram22_run0_eq

private def box8145_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram22_run0 0 0 5 6 (56923257819104) false).map Grid.toRows)
private def box8145_6_gram22_left : Option (Grid 12) := box8145_6_gram22_leftRows.map Grid.ofRows
private theorem box8145_6_gram22_left_eq : splitChild? row8145Orientation.signs box8145_6_gram22_run0 0 0 5 6 (56923257819104) false = box8145_6_gram22_left := by decide +kernel

private def box8145_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram22_run0 0 0 5 6 (56923257819104) true).map Grid.toRows)
private def box8145_6_gram22_right : Option (Grid 12) := box8145_6_gram22_rightRows.map Grid.ofRows
private theorem box8145_6_gram22_right_eq : splitChild? row8145Orientation.signs box8145_6_gram22_run0 0 0 5 6 (56923257819104) true = box8145_6_gram22_right := by decide +kernel

private def box8145_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram22_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_6_gram23_run0 : Option (Grid 12) := box8145_6_gram23_run0Rows.map Grid.ofRows
private theorem box8145_6_gram23_run0_eq : (box8145_6_gram22_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_6_gram23_run0 := by decide +kernel

private theorem box8145_6_gram23_run : box8145_6_gram22_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_6_gram23_run0 :=
  box8145_6_gram23_run0_eq

def box8145_6_gram23 : Tree 12 := .close 1 0xa652
private theorem box8145_6_gram23_checked : box8145_6_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram23_run (by decide +kernel)

private def box8145_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram22_right.bind (run row8145Orientation.signs 29 0x21737261321071a97298a19821a6a184915461542154a452914281428291a461546182a681a6a265a16581945164865492549154615421545461))).map Grid.toRows)
private def box8145_6_gram24_run0 : Option (Grid 12) := box8145_6_gram24_run0Rows.map Grid.ofRows
private theorem box8145_6_gram24_run0_eq : (box8145_6_gram22_right.bind (run row8145Orientation.signs 29 0x21737261321071a97298a19821a6a184915461542154a452914281428291a461546182a681a6a265a16581945164865492549154615421545461)) = box8145_6_gram24_run0 := by decide +kernel

private theorem box8145_6_gram24_run : box8145_6_gram22_right.bind (run row8145Orientation.signs 29 0x21737261321071a97298a19821a6a184915461542154a452914281428291a461546182a681a6a265a16581945164865492549154615421545461) = box8145_6_gram24_run0 :=
  box8145_6_gram24_run0_eq

def box8145_6_gram24 : Tree 12 := .close 29 0x21737261321071a97298a19821a6a184915461542154a452914281428291a461546182a681a6a265a16581945164865492549154615421545461
private theorem box8145_6_gram24_checked : box8145_6_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram24_run (by decide +kernel)

def box8145_6_gram22 : Tree 12 := .split 4 0xa152a26565415164 5 6 (56923257819104) box8145_6_gram23 box8145_6_gram24
private theorem box8145_6_gram22_checked : box8145_6_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram22_run box8145_6_gram22_left_eq box8145_6_gram22_right_eq box8145_6_gram23_checked box8145_6_gram24_checked

def box8145_6_gram6 : Tree 12 := .split 0 0x0 4 5 (84594702472805) box8145_6_gram7 box8145_6_gram22
private theorem box8145_6_gram6_checked : box8145_6_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram6_run box8145_6_gram6_left_eq box8145_6_gram6_right_eq box8145_6_gram7_checked box8145_6_gram22_checked

def box8145_6_gram2 : Tree 12 := .split 0 0x0 1 5 (-17117248258379) box8145_6_gram3 box8145_6_gram6
private theorem box8145_6_gram2_checked : box8145_6_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram2_run box8145_6_gram2_left_eq box8145_6_gram2_right_eq box8145_6_gram3_checked box8145_6_gram6_checked

private def box8145_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram1_right.bind (run row8145Orientation.signs 8 0xb194a4b8a195b4659164516496545461))).map Grid.toRows)
private def box8145_6_gram25_run0 : Option (Grid 12) := box8145_6_gram25_run0Rows.map Grid.ofRows
private theorem box8145_6_gram25_run0_eq : (box8145_6_gram1_right.bind (run row8145Orientation.signs 8 0xb194a4b8a195b4659164516496545461)) = box8145_6_gram25_run0 := by decide +kernel

private theorem box8145_6_gram25_run : box8145_6_gram1_right.bind (run row8145Orientation.signs 8 0xb194a4b8a195b4659164516496545461) = box8145_6_gram25_run0 :=
  box8145_6_gram25_run0_eq

private def box8145_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram25_run0 0 0 1 5 (20353465474285) false).map Grid.toRows)
private def box8145_6_gram25_left : Option (Grid 12) := box8145_6_gram25_leftRows.map Grid.ofRows
private theorem box8145_6_gram25_left_eq : splitChild? row8145Orientation.signs box8145_6_gram25_run0 0 0 1 5 (20353465474285) false = box8145_6_gram25_left := by decide +kernel

private def box8145_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram25_run0 0 0 1 5 (20353465474285) true).map Grid.toRows)
private def box8145_6_gram25_right : Option (Grid 12) := box8145_6_gram25_rightRows.map Grid.ofRows
private theorem box8145_6_gram25_right_eq : splitChild? row8145Orientation.signs box8145_6_gram25_run0 0 0 1 5 (20353465474285) true = box8145_6_gram25_right := by decide +kernel

private def box8145_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram25_left.bind (run row8145Orientation.signs 10 0x61a5a1846154a461546181b5a165b164b5616541))).map Grid.toRows)
private def box8145_6_gram26_run0 : Option (Grid 12) := box8145_6_gram26_run0Rows.map Grid.ofRows
private theorem box8145_6_gram26_run0_eq : (box8145_6_gram25_left.bind (run row8145Orientation.signs 10 0x61a5a1846154a461546181b5a165b164b5616541)) = box8145_6_gram26_run0 := by decide +kernel

private theorem box8145_6_gram26_run : box8145_6_gram25_left.bind (run row8145Orientation.signs 10 0x61a5a1846154a461546181b5a165b164b5616541) = box8145_6_gram26_run0 :=
  box8145_6_gram26_run0_eq

def box8145_6_gram26 : Tree 12 := .close 10 0x61a5a1846154a461546181b5a165b164b5616541
private theorem box8145_6_gram26_checked : box8145_6_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram26_run (by decide +kernel)

private def box8145_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram25_right.bind (run row8145Orientation.signs 18 0xa18481b585b9b561b154b561b154b561b154b5612140402186b996548654b154b5615461))).map Grid.toRows)
private def box8145_6_gram27_run0 : Option (Grid 12) := box8145_6_gram27_run0Rows.map Grid.ofRows
private theorem box8145_6_gram27_run0_eq : (box8145_6_gram25_right.bind (run row8145Orientation.signs 18 0xa18481b585b9b561b154b561b154b561b154b5612140402186b996548654b154b5615461)) = box8145_6_gram27_run0 := by decide +kernel

private theorem box8145_6_gram27_run : box8145_6_gram25_right.bind (run row8145Orientation.signs 18 0xa18481b585b9b561b154b561b154b561b154b5612140402186b996548654b154b5615461) = box8145_6_gram27_run0 :=
  box8145_6_gram27_run0_eq

private def box8145_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram27_run0 0 0 5 6 (145278734546029) false).map Grid.toRows)
private def box8145_6_gram27_left : Option (Grid 12) := box8145_6_gram27_leftRows.map Grid.ofRows
private theorem box8145_6_gram27_left_eq : splitChild? row8145Orientation.signs box8145_6_gram27_run0 0 0 5 6 (145278734546029) false = box8145_6_gram27_left := by decide +kernel

private def box8145_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram27_run0 0 0 5 6 (145278734546029) true).map Grid.toRows)
private def box8145_6_gram27_right : Option (Grid 12) := box8145_6_gram27_rightRows.map Grid.ofRows
private theorem box8145_6_gram27_right_eq : splitChild? row8145Orientation.signs box8145_6_gram27_run0 0 0 5 6 (145278734546029) true = box8145_6_gram27_right := by decide +kernel

private def box8145_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram27_left.bind (run row8145Orientation.signs 17 0x312021a661a5a265a184516281526152a461824165212130321082a6a265a1652165))).map Grid.toRows)
private def box8145_6_gram28_run0 : Option (Grid 12) := box8145_6_gram28_run0Rows.map Grid.ofRows
private theorem box8145_6_gram28_run0_eq : (box8145_6_gram27_left.bind (run row8145Orientation.signs 17 0x312021a661a5a265a184516281526152a461824165212130321082a6a265a1652165)) = box8145_6_gram28_run0 := by decide +kernel

private theorem box8145_6_gram28_run : box8145_6_gram27_left.bind (run row8145Orientation.signs 17 0x312021a661a5a265a184516281526152a461824165212130321082a6a265a1652165) = box8145_6_gram28_run0 :=
  box8145_6_gram28_run0_eq

def box8145_6_gram28 : Tree 12 := .close 17 0x312021a661a5a265a184516281526152a461824165212130321082a6a265a1652165
private theorem box8145_6_gram28_checked : box8145_6_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram28_run (by decide +kernel)

private def box8145_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram27_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_6_gram29_run0 : Option (Grid 12) := box8145_6_gram29_run0Rows.map Grid.ofRows
private theorem box8145_6_gram29_run0_eq : (box8145_6_gram27_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_6_gram29_run0 := by decide +kernel

private theorem box8145_6_gram29_run : box8145_6_gram27_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_6_gram29_run0 :=
  box8145_6_gram29_run0_eq

def box8145_6_gram29 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_6_gram29_checked : box8145_6_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram29_run (by decide +kernel)

def box8145_6_gram27 : Tree 12 := .split 18 0xa18481b585b9b561b154b561b154b561b154b5612140402186b996548654b154b5615461 5 6 (145278734546029) box8145_6_gram28 box8145_6_gram29
private theorem box8145_6_gram27_checked : box8145_6_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram27_run box8145_6_gram27_left_eq box8145_6_gram27_right_eq box8145_6_gram28_checked box8145_6_gram29_checked

def box8145_6_gram25 : Tree 12 := .split 8 0xb194a4b8a195b4659164516496545461 1 5 (20353465474285) box8145_6_gram26 box8145_6_gram27
private theorem box8145_6_gram25_checked : box8145_6_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram25_run box8145_6_gram25_left_eq box8145_6_gram25_right_eq box8145_6_gram26_checked box8145_6_gram27_checked

def box8145_6_gram1 : Tree 12 := .split 0 0x0 5 6 (111246367474310) box8145_6_gram2 box8145_6_gram25
theorem box8145_6_gram1_checked : box8145_6_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram1_run box8145_6_gram1_left_eq box8145_6_gram1_right_eq box8145_6_gram2_checked box8145_6_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
