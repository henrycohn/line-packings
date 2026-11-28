module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box03.Bounds

/-! # Gram checks for row 8145 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_3_gram1_run : box8145_3_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram0_left

private def box8145_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram0_left 0 0 5 6 (110007169359062) false).map Grid.toRows)
private def box8145_3_gram1_left : Option (Grid 12) := box8145_3_gram1_leftRows.map Grid.ofRows
private theorem box8145_3_gram1_left_eq : splitChild? row8145Orientation.signs box8145_3_gram0_left 0 0 5 6 (110007169359062) false = box8145_3_gram1_left := by decide +kernel

private def box8145_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram0_left 0 0 5 6 (110007169359062) true).map Grid.toRows)
private def box8145_3_gram1_right : Option (Grid 12) := box8145_3_gram1_rightRows.map Grid.ofRows
private theorem box8145_3_gram1_right_eq : splitChild? row8145Orientation.signs box8145_3_gram0_left 0 0 5 6 (110007169359062) true = box8145_3_gram1_right := by decide +kernel

private theorem box8145_3_gram2_run : box8145_3_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram1_left

private def box8145_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram1_left 0 0 1 5 (-24689984003412) false).map Grid.toRows)
private def box8145_3_gram2_left : Option (Grid 12) := box8145_3_gram2_leftRows.map Grid.ofRows
private theorem box8145_3_gram2_left_eq : splitChild? row8145Orientation.signs box8145_3_gram1_left 0 0 1 5 (-24689984003412) false = box8145_3_gram2_left := by decide +kernel

private def box8145_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram1_left 0 0 1 5 (-24689984003412) true).map Grid.toRows)
private def box8145_3_gram2_right : Option (Grid 12) := box8145_3_gram2_rightRows.map Grid.ofRows
private theorem box8145_3_gram2_right_eq : splitChild? row8145Orientation.signs box8145_3_gram1_left 0 0 1 5 (-24689984003412) true = box8145_3_gram2_right := by decide +kernel

private def box8145_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram2_left.bind (run row8145Orientation.signs 7 0x8241a19581949154215454616521))).map Grid.toRows)
private def box8145_3_gram3_run0 : Option (Grid 12) := box8145_3_gram3_run0Rows.map Grid.ofRows
private theorem box8145_3_gram3_run0_eq : (box8145_3_gram2_left.bind (run row8145Orientation.signs 7 0x8241a19581949154215454616521)) = box8145_3_gram3_run0 := by decide +kernel

private theorem box8145_3_gram3_run : box8145_3_gram2_left.bind (run row8145Orientation.signs 7 0x8241a19581949154215454616521) = box8145_3_gram3_run0 :=
  box8145_3_gram3_run0_eq

private def box8145_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram3_run0 0 0 5 6 (67304297977881) false).map Grid.toRows)
private def box8145_3_gram3_left : Option (Grid 12) := box8145_3_gram3_leftRows.map Grid.ofRows
private theorem box8145_3_gram3_left_eq : splitChild? row8145Orientation.signs box8145_3_gram3_run0 0 0 5 6 (67304297977881) false = box8145_3_gram3_left := by decide +kernel

private def box8145_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram3_run0 0 0 5 6 (67304297977881) true).map Grid.toRows)
private def box8145_3_gram3_right : Option (Grid 12) := box8145_3_gram3_rightRows.map Grid.ofRows
private theorem box8145_3_gram3_right_eq : splitChild? row8145Orientation.signs box8145_3_gram3_run0 0 0 5 6 (67304297977881) true = box8145_3_gram3_right := by decide +kernel

private def box8145_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram3_left.bind (run row8145Orientation.signs 32 0x65a1652151a621a661a5a165a184615465a2a461546151a6a265a1658165a1845164615465a2a162a45286425461824182a6a26581652165516465a2864282a6a2658642))).map Grid.toRows)
private def box8145_3_gram4_run0 : Option (Grid 12) := box8145_3_gram4_run0Rows.map Grid.ofRows
private theorem box8145_3_gram4_run0_eq : (box8145_3_gram3_left.bind (run row8145Orientation.signs 32 0x65a1652151a621a661a5a165a184615465a2a461546151a6a265a1658165a1845164615465a2a162a45286425461824182a6a26581652165516465a2864282a6a2658642)) = box8145_3_gram4_run0 := by decide +kernel

private def box8145_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram4_run0.bind (run row8145Orientation.signs 2 0x65a16521))).map Grid.toRows)
private def box8145_3_gram4_run32 : Option (Grid 12) := box8145_3_gram4_run32Rows.map Grid.ofRows
private theorem box8145_3_gram4_run32_eq : (box8145_3_gram4_run0.bind (run row8145Orientation.signs 2 0x65a16521)) = box8145_3_gram4_run32 := by decide +kernel

private theorem box8145_3_gram4_run : box8145_3_gram3_left.bind (run row8145Orientation.signs 34 0x65a1652151a621a661a5a165a184615465a2a461546151a6a265a1658165a1845164615465a2a162a45286425461824182a6a26581652165516465a2864282a6a2658642) = box8145_3_gram4_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x65a1652151a621a661a5a165a184615465a2a461546151a6a265a1658165a1845164615465a2a162a45286425461824182a6a26581652165516465a2864282a6a2658642 box8145_3_gram4_run0_eq (box8145_3_gram4_run32_eq)

def box8145_3_gram4 : Tree 12 := .close 34 0x65a1652151a621a661a5a165a184615465a2a461546151a6a265a1658165a1845164615465a2a162a45286425461824182a6a26581652165516465a2864282a6a2658642
private theorem box8145_3_gram4_checked : box8145_3_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram4_run (by decide +kernel)

private def box8145_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram3_right.bind (run row8145Orientation.signs 7 0x61a5a184a461a165516461545461))).map Grid.toRows)
private def box8145_3_gram5_run0 : Option (Grid 12) := box8145_3_gram5_run0Rows.map Grid.ofRows
private theorem box8145_3_gram5_run0_eq : (box8145_3_gram3_right.bind (run row8145Orientation.signs 7 0x61a5a184a461a165516461545461)) = box8145_3_gram5_run0 := by decide +kernel

private theorem box8145_3_gram5_run : box8145_3_gram3_right.bind (run row8145Orientation.signs 7 0x61a5a184a461a165516461545461) = box8145_3_gram5_run0 :=
  box8145_3_gram5_run0_eq

def box8145_3_gram5 : Tree 12 := .close 7 0x61a5a184a461a165516461545461
private theorem box8145_3_gram5_checked : box8145_3_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram5_run (by decide +kernel)

def box8145_3_gram3 : Tree 12 := .split 7 0x8241a19581949154215454616521 5 6 (67304297977881) box8145_3_gram4 box8145_3_gram5
private theorem box8145_3_gram3_checked : box8145_3_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram3_run box8145_3_gram3_left_eq box8145_3_gram3_right_eq box8145_3_gram4_checked box8145_3_gram5_checked

private theorem box8145_3_gram6_run : box8145_3_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram2_right

private def box8145_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram2_right 0 0 4 5 (82307666793283) false).map Grid.toRows)
private def box8145_3_gram6_left : Option (Grid 12) := box8145_3_gram6_leftRows.map Grid.ofRows
private theorem box8145_3_gram6_left_eq : splitChild? row8145Orientation.signs box8145_3_gram2_right 0 0 4 5 (82307666793283) false = box8145_3_gram6_left := by decide +kernel

private def box8145_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram2_right 0 0 4 5 (82307666793283) true).map Grid.toRows)
private def box8145_3_gram6_right : Option (Grid 12) := box8145_3_gram6_rightRows.map Grid.ofRows
private theorem box8145_3_gram6_right_eq : splitChild? row8145Orientation.signs box8145_3_gram2_right 0 0 4 5 (82307666793283) true = box8145_3_gram6_right := by decide +kernel

private theorem box8145_3_gram7_run : box8145_3_gram6_left.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram6_left :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram6_left

private def box8145_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram6_left 0 0 5 6 (63417717257852) false).map Grid.toRows)
private def box8145_3_gram7_left : Option (Grid 12) := box8145_3_gram7_leftRows.map Grid.ofRows
private theorem box8145_3_gram7_left_eq : splitChild? row8145Orientation.signs box8145_3_gram6_left 0 0 5 6 (63417717257852) false = box8145_3_gram7_left := by decide +kernel

private def box8145_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram6_left 0 0 5 6 (63417717257852) true).map Grid.toRows)
private def box8145_3_gram7_right : Option (Grid 12) := box8145_3_gram7_rightRows.map Grid.ofRows
private theorem box8145_3_gram7_right_eq : splitChild? row8145Orientation.signs box8145_3_gram6_left 0 0 5 6 (63417717257852) true = box8145_3_gram7_right := by decide +kernel

private def box8145_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram7_left.bind (run row8145Orientation.signs 32 0xa86486a2864282412130321082a642a681a621a6a465a18465a2864282412130321082a621a68165a184864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a265a1658165a184865465a221303210a465a26581652165865465a2a452a26565a2a152a26565a2a265))).map Grid.toRows)
private def box8145_3_gram8_run0 : Option (Grid 12) := box8145_3_gram8_run0Rows.map Grid.ofRows
private theorem box8145_3_gram8_run0_eq : (box8145_3_gram7_left.bind (run row8145Orientation.signs 32 0xa86486a2864282412130321082a642a681a621a6a465a18465a2864282412130321082a621a68165a184864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a265a1658165a184865465a221303210a465a26581652165865465a2a452a26565a2a152a26565a2a265)) = box8145_3_gram8_run0 := by decide +kernel

private def box8145_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram8_run0.bind (run row8145Orientation.signs 30 0xa86486a2864282412130321082a642a681a621a6a465a18465a2864282412130321082a621a68165a184864282412130321082a642a621a6a465a265))).map Grid.toRows)
private def box8145_3_gram8_run32 : Option (Grid 12) := box8145_3_gram8_run32Rows.map Grid.ofRows
private theorem box8145_3_gram8_run32_eq : (box8145_3_gram8_run0.bind (run row8145Orientation.signs 30 0xa86486a2864282412130321082a642a681a621a6a465a18465a2864282412130321082a621a68165a184864282412130321082a642a621a6a465a265)) = box8145_3_gram8_run32 := by decide +kernel

private theorem box8145_3_gram8_run : box8145_3_gram7_left.bind (run row8145Orientation.signs 62 0xa86486a2864282412130321082a642a681a621a6a465a18465a2864282412130321082a621a68165a184864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a265a1658165a184865465a221303210a465a26581652165865465a2a452a26565a2a152a26565a2a265) = box8145_3_gram8_run32 :=
  run_from_eq row8145Orientation.signs 32 30 0xa86486a2864282412130321082a642a681a621a6a465a18465a2864282412130321082a621a68165a184864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a265a1658165a184865465a221303210a465a26581652165865465a2a452a26565a2a152a26565a2a265 box8145_3_gram8_run0_eq (box8145_3_gram8_run32_eq)

def box8145_3_gram8 : Tree 12 := .close 62 0xa86486a2864282412130321082a642a681a621a6a465a18465a2864282412130321082a621a68165a184864282412130321082a642a621a6a465a2658165a18465a2864282412130321082a642a621a6a465a265a1658165a184865465a221303210a465a26581652165865465a2a452a26565a2a152a26565a2a265
private theorem box8145_3_gram8_checked : box8145_3_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram8_run (by decide +kernel)

private def box8145_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram7_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_3_gram9_run0 : Option (Grid 12) := box8145_3_gram9_run0Rows.map Grid.ofRows
private theorem box8145_3_gram9_run0_eq : (box8145_3_gram7_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_3_gram9_run0 := by decide +kernel

private theorem box8145_3_gram9_run : box8145_3_gram7_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_3_gram9_run0 :=
  box8145_3_gram9_run0_eq

private def box8145_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram9_run0 0 0 1 5 (13635951124864) false).map Grid.toRows)
private def box8145_3_gram9_left : Option (Grid 12) := box8145_3_gram9_leftRows.map Grid.ofRows
private theorem box8145_3_gram9_left_eq : splitChild? row8145Orientation.signs box8145_3_gram9_run0 0 0 1 5 (13635951124864) false = box8145_3_gram9_left := by decide +kernel

private def box8145_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram9_run0 0 0 1 5 (13635951124864) true).map Grid.toRows)
private def box8145_3_gram9_right : Option (Grid 12) := box8145_3_gram9_rightRows.map Grid.ofRows
private theorem box8145_3_gram9_right_eq : splitChild? row8145Orientation.signs box8145_3_gram9_run0 0 0 1 5 (13635951124864) true = box8145_3_gram9_right := by decide +kernel

private def box8145_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram9_left.bind (run row8145Orientation.signs 5 0xa461a16581949154a152))).map Grid.toRows)
private def box8145_3_gram10_run0 : Option (Grid 12) := box8145_3_gram10_run0Rows.map Grid.ofRows
private theorem box8145_3_gram10_run0_eq : (box8145_3_gram9_left.bind (run row8145Orientation.signs 5 0xa461a16581949154a152)) = box8145_3_gram10_run0 := by decide +kernel

private theorem box8145_3_gram10_run : box8145_3_gram9_left.bind (run row8145Orientation.signs 5 0xa461a16581949154a152) = box8145_3_gram10_run0 :=
  box8145_3_gram10_run0_eq

private def box8145_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram10_run0 0 0 4 5 (49567965974962) false).map Grid.toRows)
private def box8145_3_gram10_left : Option (Grid 12) := box8145_3_gram10_leftRows.map Grid.ofRows
private theorem box8145_3_gram10_left_eq : splitChild? row8145Orientation.signs box8145_3_gram10_run0 0 0 4 5 (49567965974962) false = box8145_3_gram10_left := by decide +kernel

private def box8145_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram10_run0 0 0 4 5 (49567965974962) true).map Grid.toRows)
private def box8145_3_gram10_right : Option (Grid 12) := box8145_3_gram10_rightRows.map Grid.ofRows
private theorem box8145_3_gram10_right_eq : splitChild? row8145Orientation.signs box8145_3_gram10_run0 0 0 4 5 (49567965974962) true = box8145_3_gram10_right := by decide +kernel

private def box8145_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram10_left.bind (run row8145Orientation.signs 5 0x8691965491546154a452))).map Grid.toRows)
private def box8145_3_gram11_run0 : Option (Grid 12) := box8145_3_gram11_run0Rows.map Grid.ofRows
private theorem box8145_3_gram11_run0_eq : (box8145_3_gram10_left.bind (run row8145Orientation.signs 5 0x8691965491546154a452)) = box8145_3_gram11_run0 := by decide +kernel

private theorem box8145_3_gram11_run : box8145_3_gram10_left.bind (run row8145Orientation.signs 5 0x8691965491546154a452) = box8145_3_gram11_run0 :=
  box8145_3_gram11_run0_eq

private def box8145_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram11_run0 0 0 5 6 (86712443308457) false).map Grid.toRows)
private def box8145_3_gram11_left : Option (Grid 12) := box8145_3_gram11_leftRows.map Grid.ofRows
private theorem box8145_3_gram11_left_eq : splitChild? row8145Orientation.signs box8145_3_gram11_run0 0 0 5 6 (86712443308457) false = box8145_3_gram11_left := by decide +kernel

private def box8145_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram11_run0 0 0 5 6 (86712443308457) true).map Grid.toRows)
private def box8145_3_gram11_right : Option (Grid 12) := box8145_3_gram11_rightRows.map Grid.ofRows
private theorem box8145_3_gram11_right_eq : splitChild? row8145Orientation.signs box8145_3_gram11_run0 0 0 5 6 (86712443308457) true = box8145_3_gram11_right := by decide +kernel

private def box8145_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram11_left.bind (run row8145Orientation.signs 25 0x865286a185a165a18651854181a651a682a561a5a165a1848654854151a661a5a4658165a1848654a4528541a26581656154))).map Grid.toRows)
private def box8145_3_gram12_run0 : Option (Grid 12) := box8145_3_gram12_run0Rows.map Grid.ofRows
private theorem box8145_3_gram12_run0_eq : (box8145_3_gram11_left.bind (run row8145Orientation.signs 25 0x865286a185a165a18651854181a651a682a561a5a165a1848654854151a661a5a4658165a1848654a4528541a26581656154)) = box8145_3_gram12_run0 := by decide +kernel

private theorem box8145_3_gram12_run : box8145_3_gram11_left.bind (run row8145Orientation.signs 25 0x865286a185a165a18651854181a651a682a561a5a165a1848654854151a661a5a4658165a1848654a4528541a26581656154) = box8145_3_gram12_run0 :=
  box8145_3_gram12_run0_eq

def box8145_3_gram12 : Tree 12 := .close 25 0x865286a185a165a18651854181a651a682a561a5a165a1848654854151a661a5a4658165a1848654a4528541a26581656154
private theorem box8145_3_gram12_checked : box8145_3_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram12_run (by decide +kernel)

private def box8145_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram11_right.bind (run row8145Orientation.signs 6 0x61a5a184a465816586949654))).map Grid.toRows)
private def box8145_3_gram13_run0 : Option (Grid 12) := box8145_3_gram13_run0Rows.map Grid.ofRows
private theorem box8145_3_gram13_run0_eq : (box8145_3_gram11_right.bind (run row8145Orientation.signs 6 0x61a5a184a465816586949654)) = box8145_3_gram13_run0 := by decide +kernel

private theorem box8145_3_gram13_run : box8145_3_gram11_right.bind (run row8145Orientation.signs 6 0x61a5a184a465816586949654) = box8145_3_gram13_run0 :=
  box8145_3_gram13_run0_eq

def box8145_3_gram13 : Tree 12 := .close 6 0x61a5a184a465816586949654
private theorem box8145_3_gram13_checked : box8145_3_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram13_run (by decide +kernel)

def box8145_3_gram11 : Tree 12 := .split 5 0x8691965491546154a452 5 6 (86712443308457) box8145_3_gram12 box8145_3_gram13
private theorem box8145_3_gram11_checked : box8145_3_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram11_run box8145_3_gram11_left_eq box8145_3_gram11_right_eq box8145_3_gram12_checked box8145_3_gram13_checked

private def box8145_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram10_right.bind (run row8145Orientation.signs 14 0x61a5a1848192a46182a6a165a18486549254915461542154a4526541))).map Grid.toRows)
private def box8145_3_gram14_run0 : Option (Grid 12) := box8145_3_gram14_run0Rows.map Grid.ofRows
private theorem box8145_3_gram14_run0_eq : (box8145_3_gram10_right.bind (run row8145Orientation.signs 14 0x61a5a1848192a46182a6a165a18486549254915461542154a4526541)) = box8145_3_gram14_run0 := by decide +kernel

private theorem box8145_3_gram14_run : box8145_3_gram10_right.bind (run row8145Orientation.signs 14 0x61a5a1848192a46182a6a165a18486549254915461542154a4526541) = box8145_3_gram14_run0 :=
  box8145_3_gram14_run0_eq

def box8145_3_gram14 : Tree 12 := .close 14 0x61a5a1848192a46182a6a165a18486549254915461542154a4526541
private theorem box8145_3_gram14_checked : box8145_3_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram14_run (by decide +kernel)

def box8145_3_gram10 : Tree 12 := .split 5 0xa461a16581949154a152 4 5 (49567965974962) box8145_3_gram11 box8145_3_gram14
private theorem box8145_3_gram10_checked : box8145_3_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram10_run box8145_3_gram10_left_eq box8145_3_gram10_right_eq box8145_3_gram11_checked box8145_3_gram14_checked

private def box8145_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152))).map Grid.toRows)
private def box8145_3_gram15_run0 : Option (Grid 12) := box8145_3_gram15_run0Rows.map Grid.ofRows
private theorem box8145_3_gram15_run0_eq : (box8145_3_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152)) = box8145_3_gram15_run0 := by decide +kernel

private theorem box8145_3_gram15_run : box8145_3_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152) = box8145_3_gram15_run0 :=
  box8145_3_gram15_run0_eq

private def box8145_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram15_run0 0 0 4 5 (49567965974962) false).map Grid.toRows)
private def box8145_3_gram15_left : Option (Grid 12) := box8145_3_gram15_leftRows.map Grid.ofRows
private theorem box8145_3_gram15_left_eq : splitChild? row8145Orientation.signs box8145_3_gram15_run0 0 0 4 5 (49567965974962) false = box8145_3_gram15_left := by decide +kernel

private def box8145_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram15_run0 0 0 4 5 (49567965974962) true).map Grid.toRows)
private def box8145_3_gram15_right : Option (Grid 12) := box8145_3_gram15_rightRows.map Grid.ofRows
private theorem box8145_3_gram15_right_eq : splitChild? row8145Orientation.signs box8145_3_gram15_run0 0 0 4 5 (49567965974962) true = box8145_3_gram15_right := by decide +kernel

private def box8145_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram15_left.bind (run row8145Orientation.signs 10 0x504240212130321082a68654925491542154a452))).map Grid.toRows)
private def box8145_3_gram16_run0 : Option (Grid 12) := box8145_3_gram16_run0Rows.map Grid.ofRows
private theorem box8145_3_gram16_run0_eq : (box8145_3_gram15_left.bind (run row8145Orientation.signs 10 0x504240212130321082a68654925491542154a452)) = box8145_3_gram16_run0 := by decide +kernel

private theorem box8145_3_gram16_run : box8145_3_gram15_left.bind (run row8145Orientation.signs 10 0x504240212130321082a68654925491542154a452) = box8145_3_gram16_run0 :=
  box8145_3_gram16_run0_eq

private def box8145_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram16_run0 0 0 5 6 (86712443308457) false).map Grid.toRows)
private def box8145_3_gram16_left : Option (Grid 12) := box8145_3_gram16_leftRows.map Grid.ofRows
private theorem box8145_3_gram16_left_eq : splitChild? row8145Orientation.signs box8145_3_gram16_run0 0 0 5 6 (86712443308457) false = box8145_3_gram16_left := by decide +kernel

private def box8145_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram16_run0 0 0 5 6 (86712443308457) true).map Grid.toRows)
private def box8145_3_gram16_right : Option (Grid 12) := box8145_3_gram16_rightRows.map Grid.ofRows
private theorem box8145_3_gram16_right_eq : splitChild? row8145Orientation.signs box8145_3_gram16_run0 0 0 5 6 (86712443308457) true = box8145_3_gram16_right := by decide +kernel

private def box8145_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram16_left.bind (run row8145Orientation.signs 23 0x21303210504240512130321050424051213050424051504240513210a465a45250424051a2652165615450424051))).map Grid.toRows)
private def box8145_3_gram17_run0 : Option (Grid 12) := box8145_3_gram17_run0Rows.map Grid.ofRows
private theorem box8145_3_gram17_run0_eq : (box8145_3_gram16_left.bind (run row8145Orientation.signs 23 0x21303210504240512130321050424051213050424051504240513210a465a45250424051a2652165615450424051)) = box8145_3_gram17_run0 := by decide +kernel

private theorem box8145_3_gram17_run : box8145_3_gram16_left.bind (run row8145Orientation.signs 23 0x21303210504240512130321050424051213050424051504240513210a465a45250424051a2652165615450424051) = box8145_3_gram17_run0 :=
  box8145_3_gram17_run0_eq

private def box8145_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram17_run0 0 0 1 5 (32798918689002) false).map Grid.toRows)
private def box8145_3_gram17_left : Option (Grid 12) := box8145_3_gram17_leftRows.map Grid.ofRows
private theorem box8145_3_gram17_left_eq : splitChild? row8145Orientation.signs box8145_3_gram17_run0 0 0 1 5 (32798918689002) false = box8145_3_gram17_left := by decide +kernel

private def box8145_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram17_run0 0 0 1 5 (32798918689002) true).map Grid.toRows)
private def box8145_3_gram17_right : Option (Grid 12) := box8145_3_gram17_rightRows.map Grid.ofRows
private theorem box8145_3_gram17_right_eq : splitChild? row8145Orientation.signs box8145_3_gram17_run0 0 0 1 5 (32798918689002) true = box8145_3_gram17_right := by decide +kernel

private def box8145_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram17_left.bind (run row8145Orientation.signs 32 0xa864865485a2a451a251854182412130321081a686a582a521a5a184a1528152854182412130321082a521a58165a184865485412130321081658654854121303210816521656154))).map Grid.toRows)
private def box8145_3_gram18_run0 : Option (Grid 12) := box8145_3_gram18_run0Rows.map Grid.ofRows
private theorem box8145_3_gram18_run0_eq : (box8145_3_gram17_left.bind (run row8145Orientation.signs 32 0xa864865485a2a451a251854182412130321081a686a582a521a5a184a1528152854182412130321082a521a58165a184865485412130321081658654854121303210816521656154)) = box8145_3_gram18_run0 := by decide +kernel

private def box8145_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram18_run0.bind (run row8145Orientation.signs 4 0xa864865485a2a451))).map Grid.toRows)
private def box8145_3_gram18_run32 : Option (Grid 12) := box8145_3_gram18_run32Rows.map Grid.ofRows
private theorem box8145_3_gram18_run32_eq : (box8145_3_gram18_run0.bind (run row8145Orientation.signs 4 0xa864865485a2a451)) = box8145_3_gram18_run32 := by decide +kernel

private theorem box8145_3_gram18_run : box8145_3_gram17_left.bind (run row8145Orientation.signs 36 0xa864865485a2a451a251854182412130321081a686a582a521a5a184a1528152854182412130321082a521a58165a184865485412130321081658654854121303210816521656154) = box8145_3_gram18_run32 :=
  run_from_eq row8145Orientation.signs 32 4 0xa864865485a2a451a251854182412130321081a686a582a521a5a184a1528152854182412130321082a521a58165a184865485412130321081658654854121303210816521656154 box8145_3_gram18_run0_eq (box8145_3_gram18_run32_eq)

def box8145_3_gram18 : Tree 12 := .close 36 0xa864865485a2a451a251854182412130321081a686a582a521a5a184a1528152854182412130321082a521a58165a184865485412130321081658654854121303210816521656154
private theorem box8145_3_gram18_checked : box8145_3_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram18_run (by decide +kernel)

private def box8145_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram17_right.bind (run row8145Orientation.signs 32 0x40a880a5a084a06280326051405182415021a45085402130321082a581438043a062506283424251605140515021854021304310321085b9b5a982a5804350626152834242516051405180415021a94085402130431032108043a0625062615283425042425190516051405182418041502121304310321050626152605140512130321021659154615450424051))).map Grid.toRows)
private def box8145_3_gram19_run0 : Option (Grid 12) := box8145_3_gram19_run0Rows.map Grid.ofRows
private theorem box8145_3_gram19_run0_eq : (box8145_3_gram17_right.bind (run row8145Orientation.signs 32 0x40a880a5a084a06280326051405182415021a45085402130321082a581438043a062506283424251605140515021854021304310321085b9b5a982a5804350626152834242516051405180415021a94085402130431032108043a0625062615283425042425190516051405182418041502121304310321050626152605140512130321021659154615450424051)) = box8145_3_gram19_run0 := by decide +kernel

private def box8145_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram19_run0.bind (run row8145Orientation.signs 32 0x40a880a5a084a06280326051405182415021a45085402130321082a581438043a062506283424251605140515021854021304310321085b9b5a982a5804350626152834242516051405180415021))).map Grid.toRows)
private def box8145_3_gram19_run32 : Option (Grid 12) := box8145_3_gram19_run32Rows.map Grid.ofRows
private theorem box8145_3_gram19_run32_eq : (box8145_3_gram19_run0.bind (run row8145Orientation.signs 32 0x40a880a5a084a06280326051405182415021a45085402130321082a581438043a062506283424251605140515021854021304310321085b9b5a982a5804350626152834242516051405180415021)) = box8145_3_gram19_run32 := by decide +kernel

private def box8145_3_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram19_run32.bind (run row8145Orientation.signs 7 0x40a880a5a084a062803260514051))).map Grid.toRows)
private def box8145_3_gram19_run64 : Option (Grid 12) := box8145_3_gram19_run64Rows.map Grid.ofRows
private theorem box8145_3_gram19_run64_eq : (box8145_3_gram19_run32.bind (run row8145Orientation.signs 7 0x40a880a5a084a062803260514051)) = box8145_3_gram19_run64 := by decide +kernel

private theorem box8145_3_gram19_run : box8145_3_gram17_right.bind (run row8145Orientation.signs 71 0x40a880a5a084a06280326051405182415021a45085402130321082a581438043a062506283424251605140515021854021304310321085b9b5a982a5804350626152834242516051405180415021a94085402130431032108043a0625062615283425042425190516051405182418041502121304310321050626152605140512130321021659154615450424051) = box8145_3_gram19_run64 :=
  run_from_eq row8145Orientation.signs 32 39 0x40a880a5a084a06280326051405182415021a45085402130321082a581438043a062506283424251605140515021854021304310321085b9b5a982a5804350626152834242516051405180415021a94085402130431032108043a0625062615283425042425190516051405182418041502121304310321050626152605140512130321021659154615450424051 box8145_3_gram19_run0_eq (run_from_eq row8145Orientation.signs 32 7 0x40a880a5a084a06280326051405182415021a45085402130321082a581438043a062506283424251605140515021854021304310321085b9b5a982a5804350626152834242516051405180415021 box8145_3_gram19_run32_eq (box8145_3_gram19_run64_eq))

def box8145_3_gram19 : Tree 12 := .close 71 0x40a880a5a084a06280326051405182415021a45085402130321082a581438043a062506283424251605140515021854021304310321085b9b5a982a5804350626152834242516051405180415021a94085402130431032108043a0625062615283425042425190516051405182418041502121304310321050626152605140512130321021659154615450424051
private theorem box8145_3_gram19_checked : box8145_3_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram19_run (by decide +kernel)

def box8145_3_gram17 : Tree 12 := .split 23 0x21303210504240512130321050424051213050424051504240513210a465a45250424051a2652165615450424051 1 5 (32798918689002) box8145_3_gram18 box8145_3_gram19
private theorem box8145_3_gram17_checked : box8145_3_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram17_run box8145_3_gram17_left_eq box8145_3_gram17_right_eq box8145_3_gram18_checked box8145_3_gram19_checked

private def box8145_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram16_right.bind (run row8145Orientation.signs 20 0x65212130321051a621a661a5a1848192a152615282412130321082a68196a465a265216586949654))).map Grid.toRows)
private def box8145_3_gram20_run0 : Option (Grid 12) := box8145_3_gram20_run0Rows.map Grid.ofRows
private theorem box8145_3_gram20_run0_eq : (box8145_3_gram16_right.bind (run row8145Orientation.signs 20 0x65212130321051a621a661a5a1848192a152615282412130321082a68196a465a265216586949654)) = box8145_3_gram20_run0 := by decide +kernel

private theorem box8145_3_gram20_run : box8145_3_gram16_right.bind (run row8145Orientation.signs 20 0x65212130321051a621a661a5a1848192a152615282412130321082a68196a465a265216586949654) = box8145_3_gram20_run0 :=
  box8145_3_gram20_run0_eq

def box8145_3_gram20 : Tree 12 := .close 20 0x65212130321051a621a661a5a1848192a152615282412130321082a68196a465a265216586949654
private theorem box8145_3_gram20_checked : box8145_3_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram20_run (by decide +kernel)

def box8145_3_gram16 : Tree 12 := .split 10 0x504240212130321082a68654925491542154a452 5 6 (86712443308457) box8145_3_gram17 box8145_3_gram20
private theorem box8145_3_gram16_checked : box8145_3_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram16_run box8145_3_gram16_left_eq box8145_3_gram16_right_eq box8145_3_gram17_checked box8145_3_gram20_checked

private def box8145_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram15_right.bind (run row8145Orientation.signs 32 0x8231832121303210219882a686a586548542834291428142854182412130321082a686a581428691854143212130321081a6a1842184819285428291a46121303210219882a6a1848691a4619641a16581949654925491546154a452))).map Grid.toRows)
private def box8145_3_gram21_run0 : Option (Grid 12) := box8145_3_gram21_run0Rows.map Grid.ofRows
private theorem box8145_3_gram21_run0_eq : (box8145_3_gram15_right.bind (run row8145Orientation.signs 32 0x8231832121303210219882a686a586548542834291428142854182412130321082a686a581428691854143212130321081a6a1842184819285428291a46121303210219882a6a1848691a4619641a16581949654925491546154a452)) = box8145_3_gram21_run0 := by decide +kernel

private def box8145_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram21_run0.bind (run row8145Orientation.signs 14 0x8231832121303210219882a686a58654854283429142814285418241))).map Grid.toRows)
private def box8145_3_gram21_run32 : Option (Grid 12) := box8145_3_gram21_run32Rows.map Grid.ofRows
private theorem box8145_3_gram21_run32_eq : (box8145_3_gram21_run0.bind (run row8145Orientation.signs 14 0x8231832121303210219882a686a58654854283429142814285418241)) = box8145_3_gram21_run32 := by decide +kernel

private theorem box8145_3_gram21_run : box8145_3_gram15_right.bind (run row8145Orientation.signs 46 0x8231832121303210219882a686a586548542834291428142854182412130321082a686a581428691854143212130321081a6a1842184819285428291a46121303210219882a6a1848691a4619641a16581949654925491546154a452) = box8145_3_gram21_run32 :=
  run_from_eq row8145Orientation.signs 32 14 0x8231832121303210219882a686a586548542834291428142854182412130321082a686a581428691854143212130321081a6a1842184819285428291a46121303210219882a6a1848691a4619641a16581949654925491546154a452 box8145_3_gram21_run0_eq (box8145_3_gram21_run32_eq)

def box8145_3_gram21 : Tree 12 := .close 46 0x8231832121303210219882a686a586548542834291428142854182412130321082a686a581428691854143212130321081a6a1842184819285428291a46121303210219882a6a1848691a4619641a16581949654925491546154a452
private theorem box8145_3_gram21_checked : box8145_3_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram21_run (by decide +kernel)

def box8145_3_gram15 : Tree 12 := .split 4 0x213032102165a152 4 5 (49567965974962) box8145_3_gram16 box8145_3_gram21
private theorem box8145_3_gram15_checked : box8145_3_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram15_run box8145_3_gram15_left_eq box8145_3_gram15_right_eq box8145_3_gram16_checked box8145_3_gram21_checked

def box8145_3_gram9 : Tree 12 := .split 1 0xa265 1 5 (13635951124864) box8145_3_gram10 box8145_3_gram15
private theorem box8145_3_gram9_checked : box8145_3_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram9_run box8145_3_gram9_left_eq box8145_3_gram9_right_eq box8145_3_gram10_checked box8145_3_gram15_checked

def box8145_3_gram7 : Tree 12 := .split 0 0x0 5 6 (63417717257852) box8145_3_gram8 box8145_3_gram9
private theorem box8145_3_gram7_checked : box8145_3_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram7_run box8145_3_gram7_left_eq box8145_3_gram7_right_eq box8145_3_gram8_checked box8145_3_gram9_checked

private def box8145_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram6_right.bind (run row8145Orientation.signs 4 0xa152a26551646541))).map Grid.toRows)
private def box8145_3_gram22_run0 : Option (Grid 12) := box8145_3_gram22_run0Rows.map Grid.ofRows
private theorem box8145_3_gram22_run0_eq : (box8145_3_gram6_right.bind (run row8145Orientation.signs 4 0xa152a26551646541)) = box8145_3_gram22_run0 := by decide +kernel

private theorem box8145_3_gram22_run : box8145_3_gram6_right.bind (run row8145Orientation.signs 4 0xa152a26551646541) = box8145_3_gram22_run0 :=
  box8145_3_gram22_run0_eq

private def box8145_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram22_run0 0 0 5 6 (55548569666773) false).map Grid.toRows)
private def box8145_3_gram22_left : Option (Grid 12) := box8145_3_gram22_leftRows.map Grid.ofRows
private theorem box8145_3_gram22_left_eq : splitChild? row8145Orientation.signs box8145_3_gram22_run0 0 0 5 6 (55548569666773) false = box8145_3_gram22_left := by decide +kernel

private def box8145_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram22_run0 0 0 5 6 (55548569666773) true).map Grid.toRows)
private def box8145_3_gram22_right : Option (Grid 12) := box8145_3_gram22_rightRows.map Grid.ofRows
private theorem box8145_3_gram22_right_eq : splitChild? row8145Orientation.signs box8145_3_gram22_run0 0 0 5 6 (55548569666773) true = box8145_3_gram22_right := by decide +kernel

private def box8145_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram22_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_3_gram23_run0 : Option (Grid 12) := box8145_3_gram23_run0Rows.map Grid.ofRows
private theorem box8145_3_gram23_run0_eq : (box8145_3_gram22_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_3_gram23_run0 := by decide +kernel

private theorem box8145_3_gram23_run : box8145_3_gram22_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_3_gram23_run0 :=
  box8145_3_gram23_run0_eq

def box8145_3_gram23 : Tree 12 := .close 1 0xa652
private theorem box8145_3_gram23_checked : box8145_3_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram23_run (by decide +kernel)

private def box8145_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram22_right.bind (run row8145Orientation.signs 32 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a1849154615421548192a45291428691a46154619651925182a6a1652165819451648654915461545461))).map Grid.toRows)
private def box8145_3_gram24_run0 : Option (Grid 12) := box8145_3_gram24_run0Rows.map Grid.ofRows
private theorem box8145_3_gram24_run0_eq : (box8145_3_gram22_right.bind (run row8145Orientation.signs 32 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a1849154615421548192a45291428691a46154619651925182a6a1652165819451648654915461545461)) = box8145_3_gram24_run0 := by decide +kernel

private def box8145_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram24_run0.bind (run row8145Orientation.signs 3 0xa184a482a452))).map Grid.toRows)
private def box8145_3_gram24_run32 : Option (Grid 12) := box8145_3_gram24_run32Rows.map Grid.ofRows
private theorem box8145_3_gram24_run32_eq : (box8145_3_gram24_run0.bind (run row8145Orientation.signs 3 0xa184a482a452)) = box8145_3_gram24_run32 := by decide +kernel

private theorem box8145_3_gram24_run : box8145_3_gram22_right.bind (run row8145Orientation.signs 35 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a1849154615421548192a45291428691a46154619651925182a6a1652165819451648654915461545461) = box8145_3_gram24_run32 :=
  run_from_eq row8145Orientation.signs 32 3 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a1849154615421548192a45291428691a46154619651925182a6a1652165819451648654915461545461 box8145_3_gram24_run0_eq (box8145_3_gram24_run32_eq)

def box8145_3_gram24 : Tree 12 := .close 35 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a1849154615421548192a45291428691a46154619651925182a6a1652165819451648654915461545461
private theorem box8145_3_gram24_checked : box8145_3_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram24_run (by decide +kernel)

def box8145_3_gram22 : Tree 12 := .split 4 0xa152a26551646541 5 6 (55548569666773) box8145_3_gram23 box8145_3_gram24
private theorem box8145_3_gram22_checked : box8145_3_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram22_run box8145_3_gram22_left_eq box8145_3_gram22_right_eq box8145_3_gram23_checked box8145_3_gram24_checked

def box8145_3_gram6 : Tree 12 := .split 0 0x0 4 5 (82307666793283) box8145_3_gram7 box8145_3_gram22
private theorem box8145_3_gram6_checked : box8145_3_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram6_run box8145_3_gram6_left_eq box8145_3_gram6_right_eq box8145_3_gram7_checked box8145_3_gram22_checked

def box8145_3_gram2 : Tree 12 := .split 0 0x0 1 5 (-24689984003412) box8145_3_gram3 box8145_3_gram6
private theorem box8145_3_gram2_checked : box8145_3_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram2_run box8145_3_gram2_left_eq box8145_3_gram2_right_eq box8145_3_gram3_checked box8145_3_gram6_checked

private def box8145_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram1_right.bind (run row8145Orientation.signs 8 0xa195b1949164965491545461b4655164))).map Grid.toRows)
private def box8145_3_gram25_run0 : Option (Grid 12) := box8145_3_gram25_run0Rows.map Grid.ofRows
private theorem box8145_3_gram25_run0_eq : (box8145_3_gram1_right.bind (run row8145Orientation.signs 8 0xa195b1949164965491545461b4655164)) = box8145_3_gram25_run0 := by decide +kernel

private theorem box8145_3_gram25_run : box8145_3_gram1_right.bind (run row8145Orientation.signs 8 0xa195b1949164965491545461b4655164) = box8145_3_gram25_run0 :=
  box8145_3_gram25_run0_eq

private def box8145_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram25_run0 0 0 1 5 (13662517702716) false).map Grid.toRows)
private def box8145_3_gram25_left : Option (Grid 12) := box8145_3_gram25_leftRows.map Grid.ofRows
private theorem box8145_3_gram25_left_eq : splitChild? row8145Orientation.signs box8145_3_gram25_run0 0 0 1 5 (13662517702716) false = box8145_3_gram25_left := by decide +kernel

private def box8145_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram25_run0 0 0 1 5 (13662517702716) true).map Grid.toRows)
private def box8145_3_gram25_right : Option (Grid 12) := box8145_3_gram25_rightRows.map Grid.ofRows
private theorem box8145_3_gram25_right_eq : splitChild? row8145Orientation.signs box8145_3_gram25_run0 0 0 1 5 (13662517702716) true = box8145_3_gram25_right := by decide +kernel

private def box8145_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram25_left.bind (run row8145Orientation.signs 20 0xa1848192a461925182412130321082a6a265a1652165916496548654925491546154215454616541))).map Grid.toRows)
private def box8145_3_gram26_run0 : Option (Grid 12) := box8145_3_gram26_run0Rows.map Grid.ofRows
private theorem box8145_3_gram26_run0_eq : (box8145_3_gram25_left.bind (run row8145Orientation.signs 20 0xa1848192a461925182412130321082a6a265a1652165916496548654925491546154215454616541)) = box8145_3_gram26_run0 := by decide +kernel

private theorem box8145_3_gram26_run : box8145_3_gram25_left.bind (run row8145Orientation.signs 20 0xa1848192a461925182412130321082a6a265a1652165916496548654925491546154215454616541) = box8145_3_gram26_run0 :=
  box8145_3_gram26_run0_eq

def box8145_3_gram26 : Tree 12 := .close 20 0xa1848192a461925182412130321082a6a265a1652165916496548654925491546154215454616541
private theorem box8145_3_gram26_checked : box8145_3_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram26_run (by decide +kernel)

private def box8145_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram25_right.bind (run row8145Orientation.signs 17 0x81b5b154b56121304310321085b9b154b5612130321021658654b154b56154616541))).map Grid.toRows)
private def box8145_3_gram27_run0 : Option (Grid 12) := box8145_3_gram27_run0Rows.map Grid.ofRows
private theorem box8145_3_gram27_run0_eq : (box8145_3_gram25_right.bind (run row8145Orientation.signs 17 0x81b5b154b56121304310321085b9b154b5612130321021658654b154b56154616541)) = box8145_3_gram27_run0 := by decide +kernel

private theorem box8145_3_gram27_run : box8145_3_gram25_right.bind (run row8145Orientation.signs 17 0x81b5b154b56121304310321085b9b154b5612130321021658654b154b56154616541) = box8145_3_gram27_run0 :=
  box8145_3_gram27_run0_eq

private def box8145_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram27_run0 0 0 5 6 (144526722798031) false).map Grid.toRows)
private def box8145_3_gram27_left : Option (Grid 12) := box8145_3_gram27_leftRows.map Grid.ofRows
private theorem box8145_3_gram27_left_eq : splitChild? row8145Orientation.signs box8145_3_gram27_run0 0 0 5 6 (144526722798031) false = box8145_3_gram27_left := by decide +kernel

private def box8145_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram27_run0 0 0 5 6 (144526722798031) true).map Grid.toRows)
private def box8145_3_gram27_right : Option (Grid 12) := box8145_3_gram27_rightRows.map Grid.ofRows
private theorem box8145_3_gram27_right_eq : splitChild? row8145Orientation.signs box8145_3_gram27_run0 0 0 5 6 (144526722798031) true = box8145_3_gram27_right := by decide +kernel

private def box8145_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram27_left.bind (run row8145Orientation.signs 17 0x21a5a265a1848143438251628342a4618241652143212130321082a6a265a1652165))).map Grid.toRows)
private def box8145_3_gram28_run0 : Option (Grid 12) := box8145_3_gram28_run0Rows.map Grid.ofRows
private theorem box8145_3_gram28_run0_eq : (box8145_3_gram27_left.bind (run row8145Orientation.signs 17 0x21a5a265a1848143438251628342a4618241652143212130321082a6a265a1652165)) = box8145_3_gram28_run0 := by decide +kernel

private theorem box8145_3_gram28_run : box8145_3_gram27_left.bind (run row8145Orientation.signs 17 0x21a5a265a1848143438251628342a4618241652143212130321082a6a265a1652165) = box8145_3_gram28_run0 :=
  box8145_3_gram28_run0_eq

def box8145_3_gram28 : Tree 12 := .close 17 0x21a5a265a1848143438251628342a4618241652143212130321082a6a265a1652165
private theorem box8145_3_gram28_checked : box8145_3_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram28_run (by decide +kernel)

private def box8145_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram27_right.bind (run row8145Orientation.signs 4 0x6521213032102165))).map Grid.toRows)
private def box8145_3_gram29_run0 : Option (Grid 12) := box8145_3_gram29_run0Rows.map Grid.ofRows
private theorem box8145_3_gram29_run0_eq : (box8145_3_gram27_right.bind (run row8145Orientation.signs 4 0x6521213032102165)) = box8145_3_gram29_run0 := by decide +kernel

private theorem box8145_3_gram29_run : box8145_3_gram27_right.bind (run row8145Orientation.signs 4 0x6521213032102165) = box8145_3_gram29_run0 :=
  box8145_3_gram29_run0_eq

def box8145_3_gram29 : Tree 12 := .close 4 0x6521213032102165
private theorem box8145_3_gram29_checked : box8145_3_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram29_run (by decide +kernel)

def box8145_3_gram27 : Tree 12 := .split 17 0x81b5b154b56121304310321085b9b154b5612130321021658654b154b56154616541 5 6 (144526722798031) box8145_3_gram28 box8145_3_gram29
private theorem box8145_3_gram27_checked : box8145_3_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram27_run box8145_3_gram27_left_eq box8145_3_gram27_right_eq box8145_3_gram28_checked box8145_3_gram29_checked

def box8145_3_gram25 : Tree 12 := .split 8 0xa195b1949164965491545461b4655164 1 5 (13662517702716) box8145_3_gram26 box8145_3_gram27
private theorem box8145_3_gram25_checked : box8145_3_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram25_run box8145_3_gram25_left_eq box8145_3_gram25_right_eq box8145_3_gram26_checked box8145_3_gram27_checked

def box8145_3_gram1 : Tree 12 := .split 0 0x0 5 6 (110007169359062) box8145_3_gram2 box8145_3_gram25
theorem box8145_3_gram1_checked : box8145_3_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram1_run box8145_3_gram1_left_eq box8145_3_gram1_right_eq box8145_3_gram2_checked box8145_3_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
