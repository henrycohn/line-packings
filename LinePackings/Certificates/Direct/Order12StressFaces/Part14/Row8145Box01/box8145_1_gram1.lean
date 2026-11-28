module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box01.Bounds

/-! # Gram checks for row 8145 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8145_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram0_left.bind (run row8145Orientation.signs 2 0x85b9b5a9))).map Grid.toRows)
private def box8145_1_gram1_run0 : Option (Grid 12) := box8145_1_gram1_run0Rows.map Grid.ofRows
private theorem box8145_1_gram1_run0_eq : (box8145_1_gram0_left.bind (run row8145Orientation.signs 2 0x85b9b5a9)) = box8145_1_gram1_run0 := by decide +kernel

private theorem box8145_1_gram1_run : box8145_1_gram0_left.bind (run row8145Orientation.signs 2 0x85b9b5a9) = box8145_1_gram1_run0 :=
  box8145_1_gram1_run0_eq

private def box8145_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram1_run0 0 0 5 6 (109046172045775) false).map Grid.toRows)
private def box8145_1_gram1_left : Option (Grid 12) := box8145_1_gram1_leftRows.map Grid.ofRows
private theorem box8145_1_gram1_left_eq : splitChild? row8145Orientation.signs box8145_1_gram1_run0 0 0 5 6 (109046172045775) false = box8145_1_gram1_left := by decide +kernel

private def box8145_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram1_run0 0 0 5 6 (109046172045775) true).map Grid.toRows)
private def box8145_1_gram1_right : Option (Grid 12) := box8145_1_gram1_rightRows.map Grid.ofRows
private theorem box8145_1_gram1_right_eq : splitChild? row8145Orientation.signs box8145_1_gram1_run0 0 0 5 6 (109046172045775) true = box8145_1_gram1_right := by decide +kernel

private theorem box8145_1_gram2_run : box8145_1_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_1_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_1_gram1_left

private def box8145_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram1_left 0 0 1 5 (-29533066077713) false).map Grid.toRows)
private def box8145_1_gram2_left : Option (Grid 12) := box8145_1_gram2_leftRows.map Grid.ofRows
private theorem box8145_1_gram2_left_eq : splitChild? row8145Orientation.signs box8145_1_gram1_left 0 0 1 5 (-29533066077713) false = box8145_1_gram2_left := by decide +kernel

private def box8145_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram1_left 0 0 1 5 (-29533066077713) true).map Grid.toRows)
private def box8145_1_gram2_right : Option (Grid 12) := box8145_1_gram2_rightRows.map Grid.ofRows
private theorem box8145_1_gram2_right_eq : splitChild? row8145Orientation.signs box8145_1_gram1_left 0 0 1 5 (-29533066077713) true = box8145_1_gram2_right := by decide +kernel

private def box8145_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram2_left.bind (run row8145Orientation.signs 7 0x82a6a195a2658194915454616521))).map Grid.toRows)
private def box8145_1_gram3_run0 : Option (Grid 12) := box8145_1_gram3_run0Rows.map Grid.ofRows
private theorem box8145_1_gram3_run0_eq : (box8145_1_gram2_left.bind (run row8145Orientation.signs 7 0x82a6a195a2658194915454616521)) = box8145_1_gram3_run0 := by decide +kernel

private theorem box8145_1_gram3_run : box8145_1_gram2_left.bind (run row8145Orientation.signs 7 0x82a6a195a2658194915454616521) = box8145_1_gram3_run0 :=
  box8145_1_gram3_run0_eq

private def box8145_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram3_run0 0 0 5 6 (65691330087219) false).map Grid.toRows)
private def box8145_1_gram3_left : Option (Grid 12) := box8145_1_gram3_leftRows.map Grid.ofRows
private theorem box8145_1_gram3_left_eq : splitChild? row8145Orientation.signs box8145_1_gram3_run0 0 0 5 6 (65691330087219) false = box8145_1_gram3_left := by decide +kernel

private def box8145_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram3_run0 0 0 5 6 (65691330087219) true).map Grid.toRows)
private def box8145_1_gram3_right : Option (Grid 12) := box8145_1_gram3_rightRows.map Grid.ofRows
private theorem box8145_1_gram3_right_eq : splitChild? row8145Orientation.signs box8145_1_gram3_run0 0 0 5 6 (65691330087219) true = box8145_1_gram3_right := by decide +kernel

private def box8145_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram3_left.bind (run row8145Orientation.signs 29 0x65a1652151a621a661a5a165a184615465a2a461546151a6a265a1658165a1845164615465a2a162a452864254618241a2652165516465a2a265))).map Grid.toRows)
private def box8145_1_gram4_run0 : Option (Grid 12) := box8145_1_gram4_run0Rows.map Grid.ofRows
private theorem box8145_1_gram4_run0_eq : (box8145_1_gram3_left.bind (run row8145Orientation.signs 29 0x65a1652151a621a661a5a165a184615465a2a461546151a6a265a1658165a1845164615465a2a162a452864254618241a2652165516465a2a265)) = box8145_1_gram4_run0 := by decide +kernel

private theorem box8145_1_gram4_run : box8145_1_gram3_left.bind (run row8145Orientation.signs 29 0x65a1652151a621a661a5a165a184615465a2a461546151a6a265a1658165a1845164615465a2a162a452864254618241a2652165516465a2a265) = box8145_1_gram4_run0 :=
  box8145_1_gram4_run0_eq

def box8145_1_gram4 : Tree 12 := .close 29 0x65a1652151a621a661a5a165a184615465a2a461546151a6a265a1658165a1845164615465a2a162a452864254618241a2652165516465a2a265
private theorem box8145_1_gram4_checked : box8145_1_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram4_run (by decide +kernel)

private def box8145_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram3_right.bind (run row8145Orientation.signs 7 0x61a5a1846154a4615461a1655164))).map Grid.toRows)
private def box8145_1_gram5_run0 : Option (Grid 12) := box8145_1_gram5_run0Rows.map Grid.ofRows
private theorem box8145_1_gram5_run0_eq : (box8145_1_gram3_right.bind (run row8145Orientation.signs 7 0x61a5a1846154a4615461a1655164)) = box8145_1_gram5_run0 := by decide +kernel

private theorem box8145_1_gram5_run : box8145_1_gram3_right.bind (run row8145Orientation.signs 7 0x61a5a1846154a4615461a1655164) = box8145_1_gram5_run0 :=
  box8145_1_gram5_run0_eq

def box8145_1_gram5 : Tree 12 := .close 7 0x61a5a1846154a4615461a1655164
private theorem box8145_1_gram5_checked : box8145_1_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram5_run (by decide +kernel)

def box8145_1_gram3 : Tree 12 := .split 7 0x82a6a195a2658194915454616521 5 6 (65691330087219) box8145_1_gram4 box8145_1_gram5
private theorem box8145_1_gram3_checked : box8145_1_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram3_run box8145_1_gram3_left_eq box8145_1_gram3_right_eq box8145_1_gram4_checked box8145_1_gram5_checked

private theorem box8145_1_gram6_run : box8145_1_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_1_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_1_gram2_right

private def box8145_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram2_right 0 0 4 5 (80803111831807) false).map Grid.toRows)
private def box8145_1_gram6_left : Option (Grid 12) := box8145_1_gram6_leftRows.map Grid.ofRows
private theorem box8145_1_gram6_left_eq : splitChild? row8145Orientation.signs box8145_1_gram2_right 0 0 4 5 (80803111831807) false = box8145_1_gram6_left := by decide +kernel

private def box8145_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram2_right 0 0 4 5 (80803111831807) true).map Grid.toRows)
private def box8145_1_gram6_right : Option (Grid 12) := box8145_1_gram6_rightRows.map Grid.ofRows
private theorem box8145_1_gram6_right_eq : splitChild? row8145Orientation.signs box8145_1_gram2_right 0 0 4 5 (80803111831807) true = box8145_1_gram6_right := by decide +kernel

private theorem box8145_1_gram7_run : box8145_1_gram6_left.bind (run row8145Orientation.signs 0 0x0) = box8145_1_gram6_left :=
  run_from_zero row8145Orientation.signs 0 box8145_1_gram6_left

private def box8145_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram6_left 0 0 5 6 (61863453137707) false).map Grid.toRows)
private def box8145_1_gram7_left : Option (Grid 12) := box8145_1_gram7_leftRows.map Grid.ofRows
private theorem box8145_1_gram7_left_eq : splitChild? row8145Orientation.signs box8145_1_gram6_left 0 0 5 6 (61863453137707) false = box8145_1_gram7_left := by decide +kernel

private def box8145_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram6_left 0 0 5 6 (61863453137707) true).map Grid.toRows)
private def box8145_1_gram7_right : Option (Grid 12) := box8145_1_gram7_rightRows.map Grid.ofRows
private theorem box8145_1_gram7_right_eq : splitChild? row8145Orientation.signs box8145_1_gram6_left 0 0 5 6 (61863453137707) true = box8145_1_gram7_right := by decide +kernel

private def box8145_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram7_left.bind (run row8145Orientation.signs 17 0xa26565a221303210a265216565a2a15221303210a265216565a2a452a26565a2a265))).map Grid.toRows)
private def box8145_1_gram8_run0 : Option (Grid 12) := box8145_1_gram8_run0Rows.map Grid.ofRows
private theorem box8145_1_gram8_run0_eq : (box8145_1_gram7_left.bind (run row8145Orientation.signs 17 0xa26565a221303210a265216565a2a15221303210a265216565a2a452a26565a2a265)) = box8145_1_gram8_run0 := by decide +kernel

private theorem box8145_1_gram8_run : box8145_1_gram7_left.bind (run row8145Orientation.signs 17 0xa26565a221303210a265216565a2a15221303210a265216565a2a452a26565a2a265) = box8145_1_gram8_run0 :=
  box8145_1_gram8_run0_eq

private def box8145_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram8_run0 0 0 1 5 (9476904093969) false).map Grid.toRows)
private def box8145_1_gram8_left : Option (Grid 12) := box8145_1_gram8_leftRows.map Grid.ofRows
private theorem box8145_1_gram8_left_eq : splitChild? row8145Orientation.signs box8145_1_gram8_run0 0 0 1 5 (9476904093969) false = box8145_1_gram8_left := by decide +kernel

private def box8145_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram8_run0 0 0 1 5 (9476904093969) true).map Grid.toRows)
private def box8145_1_gram8_right : Option (Grid 12) := box8145_1_gram8_rightRows.map Grid.ofRows
private theorem box8145_1_gram8_right_eq : splitChild? row8145Orientation.signs box8145_1_gram8_run0 0 0 1 5 (9476904093969) true = box8145_1_gram8_right := by decide +kernel

private def box8145_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram8_left.bind (run row8145Orientation.signs 7 0x51a661a5a184a4658165865465a2))).map Grid.toRows)
private def box8145_1_gram9_run0 : Option (Grid 12) := box8145_1_gram9_run0Rows.map Grid.ofRows
private theorem box8145_1_gram9_run0_eq : (box8145_1_gram8_left.bind (run row8145Orientation.signs 7 0x51a661a5a184a4658165865465a2)) = box8145_1_gram9_run0 := by decide +kernel

private theorem box8145_1_gram9_run : box8145_1_gram8_left.bind (run row8145Orientation.signs 7 0x51a661a5a184a4658165865465a2) = box8145_1_gram9_run0 :=
  box8145_1_gram9_run0_eq

def box8145_1_gram9 : Tree 12 := .close 7 0x51a661a5a184a4658165865465a2
private theorem box8145_1_gram9_checked : box8145_1_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram9_run (by decide +kernel)

private def box8145_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram8_right.bind (run row8145Orientation.signs 32 0x815485a282412130321085a682a681a621a68165a184864282412130321082a642a621a6a4658165a18465a2a152864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a26581652165865465a221303210))).map Grid.toRows)
private def box8145_1_gram10_run0 : Option (Grid 12) := box8145_1_gram10_run0Rows.map Grid.ofRows
private theorem box8145_1_gram10_run0_eq : (box8145_1_gram8_right.bind (run row8145Orientation.signs 32 0x815485a282412130321085a682a681a621a68165a184864282412130321082a642a621a6a4658165a18465a2a152864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a26581652165865465a221303210)) = box8145_1_gram10_run0 := by decide +kernel

private def box8145_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram10_run0.bind (run row8145Orientation.signs 32 0x815485a282412130321085a682a681a621a68165a184864282412130321082a642a621a6a4658165a18465a2a152864282412130321082a642a6a465a2658165216565a28642824121303210))).map Grid.toRows)
private def box8145_1_gram10_run32 : Option (Grid 12) := box8145_1_gram10_run32Rows.map Grid.ofRows
private theorem box8145_1_gram10_run32_eq : (box8145_1_gram10_run0.bind (run row8145Orientation.signs 32 0x815485a282412130321085a682a681a621a68165a184864282412130321082a642a621a6a4658165a18465a2a152864282412130321082a642a6a465a2658165216565a28642824121303210)) = box8145_1_gram10_run32 := by decide +kernel

private def box8145_1_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram10_run32.bind (run row8145Orientation.signs 6 0x815485a282412130321085a6))).map Grid.toRows)
private def box8145_1_gram10_run64 : Option (Grid 12) := box8145_1_gram10_run64Rows.map Grid.ofRows
private theorem box8145_1_gram10_run64_eq : (box8145_1_gram10_run32.bind (run row8145Orientation.signs 6 0x815485a282412130321085a6)) = box8145_1_gram10_run64 := by decide +kernel

private theorem box8145_1_gram10_run : box8145_1_gram8_right.bind (run row8145Orientation.signs 70 0x815485a282412130321085a682a681a621a68165a184864282412130321082a642a621a6a4658165a18465a2a152864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a26581652165865465a221303210) = box8145_1_gram10_run64 :=
  run_from_eq row8145Orientation.signs 32 38 0x815485a282412130321085a682a681a621a68165a184864282412130321082a642a621a6a4658165a18465a2a152864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a26581652165865465a221303210 box8145_1_gram10_run0_eq (run_from_eq row8145Orientation.signs 32 6 0x815485a282412130321085a682a681a621a68165a184864282412130321082a642a621a6a4658165a18465a2a152864282412130321082a642a6a465a2658165216565a28642824121303210 box8145_1_gram10_run32_eq (box8145_1_gram10_run64_eq))

def box8145_1_gram10 : Tree 12 := .close 70 0x815485a282412130321085a682a681a621a68165a184864282412130321082a642a621a6a4658165a18465a2a152864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a26581652165865465a221303210
private theorem box8145_1_gram10_checked : box8145_1_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram10_run (by decide +kernel)

def box8145_1_gram8 : Tree 12 := .split 17 0xa26565a221303210a265216565a2a15221303210a265216565a2a452a26565a2a265 1 5 (9476904093969) box8145_1_gram9 box8145_1_gram10
private theorem box8145_1_gram8_checked : box8145_1_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram8_run box8145_1_gram8_left_eq box8145_1_gram8_right_eq box8145_1_gram9_checked box8145_1_gram10_checked

private def box8145_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram7_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_1_gram11_run0 : Option (Grid 12) := box8145_1_gram11_run0Rows.map Grid.ofRows
private theorem box8145_1_gram11_run0_eq : (box8145_1_gram7_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_1_gram11_run0 := by decide +kernel

private theorem box8145_1_gram11_run : box8145_1_gram7_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_1_gram11_run0 :=
  box8145_1_gram11_run0_eq

private def box8145_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram11_run0 0 0 1 5 (9476904093969) false).map Grid.toRows)
private def box8145_1_gram11_left : Option (Grid 12) := box8145_1_gram11_leftRows.map Grid.ofRows
private theorem box8145_1_gram11_left_eq : splitChild? row8145Orientation.signs box8145_1_gram11_run0 0 0 1 5 (9476904093969) false = box8145_1_gram11_left := by decide +kernel

private def box8145_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram11_run0 0 0 1 5 (9476904093969) true).map Grid.toRows)
private def box8145_1_gram11_right : Option (Grid 12) := box8145_1_gram11_rightRows.map Grid.ofRows
private theorem box8145_1_gram11_right_eq : splitChild? row8145Orientation.signs box8145_1_gram11_run0 0 0 1 5 (9476904093969) true = box8145_1_gram11_right := by decide +kernel

private def box8145_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram11_left.bind (run row8145Orientation.signs 1 0xa152))).map Grid.toRows)
private def box8145_1_gram12_run0 : Option (Grid 12) := box8145_1_gram12_run0Rows.map Grid.ofRows
private theorem box8145_1_gram12_run0_eq : (box8145_1_gram11_left.bind (run row8145Orientation.signs 1 0xa152)) = box8145_1_gram12_run0 := by decide +kernel

private theorem box8145_1_gram12_run : box8145_1_gram11_left.bind (run row8145Orientation.signs 1 0xa152) = box8145_1_gram12_run0 :=
  box8145_1_gram12_run0_eq

private def box8145_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram12_run0 0 0 4 5 (47741923030723) false).map Grid.toRows)
private def box8145_1_gram12_left : Option (Grid 12) := box8145_1_gram12_leftRows.map Grid.ofRows
private theorem box8145_1_gram12_left_eq : splitChild? row8145Orientation.signs box8145_1_gram12_run0 0 0 4 5 (47741923030723) false = box8145_1_gram12_left := by decide +kernel

private def box8145_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram12_run0 0 0 4 5 (47741923030723) true).map Grid.toRows)
private def box8145_1_gram12_right : Option (Grid 12) := box8145_1_gram12_rightRows.map Grid.ofRows
private theorem box8145_1_gram12_right_eq : splitChild? row8145Orientation.signs box8145_1_gram12_run0 0 0 4 5 (47741923030723) true = box8145_1_gram12_right := by decide +kernel

private def box8145_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram12_left.bind (run row8145Orientation.signs 6 0x869181949654915461542154))).map Grid.toRows)
private def box8145_1_gram13_run0 : Option (Grid 12) := box8145_1_gram13_run0Rows.map Grid.ofRows
private theorem box8145_1_gram13_run0_eq : (box8145_1_gram12_left.bind (run row8145Orientation.signs 6 0x869181949654915461542154)) = box8145_1_gram13_run0 := by decide +kernel

private theorem box8145_1_gram13_run : box8145_1_gram12_left.bind (run row8145Orientation.signs 6 0x869181949654915461542154) = box8145_1_gram13_run0 :=
  box8145_1_gram13_run0_eq

private def box8145_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram13_run0 0 0 5 6 (85454812591741) false).map Grid.toRows)
private def box8145_1_gram13_left : Option (Grid 12) := box8145_1_gram13_leftRows.map Grid.ofRows
private theorem box8145_1_gram13_left_eq : splitChild? row8145Orientation.signs box8145_1_gram13_run0 0 0 5 6 (85454812591741) false = box8145_1_gram13_left := by decide +kernel

private def box8145_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram13_run0 0 0 5 6 (85454812591741) true).map Grid.toRows)
private def box8145_1_gram13_right : Option (Grid 12) := box8145_1_gram13_rightRows.map Grid.ofRows
private theorem box8145_1_gram13_right_eq : splitChild? row8145Orientation.signs box8145_1_gram13_run0 0 0 5 6 (85454812591741) true = box8145_1_gram13_right := by decide +kernel

private def box8145_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram13_left.bind (run row8145Orientation.signs 21 0xa85485a2a461a251854182412130321081a651a621a682a561a58165a18486918541a465a1658165a452))).map Grid.toRows)
private def box8145_1_gram14_run0 : Option (Grid 12) := box8145_1_gram14_run0Rows.map Grid.ofRows
private theorem box8145_1_gram14_run0_eq : (box8145_1_gram13_left.bind (run row8145Orientation.signs 21 0xa85485a2a461a251854182412130321081a651a621a682a561a58165a18486918541a465a1658165a452)) = box8145_1_gram14_run0 := by decide +kernel

private theorem box8145_1_gram14_run : box8145_1_gram13_left.bind (run row8145Orientation.signs 21 0xa85485a2a461a251854182412130321081a651a621a682a561a58165a18486918541a465a1658165a452) = box8145_1_gram14_run0 :=
  box8145_1_gram14_run0_eq

def box8145_1_gram14 : Tree 12 := .close 21 0xa85485a2a461a251854182412130321081a651a621a682a561a58165a18486918541a465a1658165a452
private theorem box8145_1_gram14_checked : box8145_1_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram14_run (by decide +kernel)

private def box8145_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram13_right.bind (run row8145Orientation.signs 19 0xa1848152854282412130321082a642a651a621a68196a465a265a1658694a18496546154a452))).map Grid.toRows)
private def box8145_1_gram15_run0 : Option (Grid 12) := box8145_1_gram15_run0Rows.map Grid.ofRows
private theorem box8145_1_gram15_run0_eq : (box8145_1_gram13_right.bind (run row8145Orientation.signs 19 0xa1848152854282412130321082a642a651a621a68196a465a265a1658694a18496546154a452)) = box8145_1_gram15_run0 := by decide +kernel

private theorem box8145_1_gram15_run : box8145_1_gram13_right.bind (run row8145Orientation.signs 19 0xa1848152854282412130321082a642a651a621a68196a465a265a1658694a18496546154a452) = box8145_1_gram15_run0 :=
  box8145_1_gram15_run0_eq

def box8145_1_gram15 : Tree 12 := .close 19 0xa1848152854282412130321082a642a651a621a68196a465a265a1658694a18496546154a452
private theorem box8145_1_gram15_checked : box8145_1_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram15_run (by decide +kernel)

def box8145_1_gram13 : Tree 12 := .split 6 0x869181949654915461542154 5 6 (85454812591741) box8145_1_gram14 box8145_1_gram15
private theorem box8145_1_gram13_checked : box8145_1_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram13_run box8145_1_gram13_left_eq box8145_1_gram13_right_eq box8145_1_gram14_checked box8145_1_gram15_checked

private def box8145_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram12_right.bind (run row8145Orientation.signs 8 0x61a5a184a461a1658194915461546541))).map Grid.toRows)
private def box8145_1_gram16_run0 : Option (Grid 12) := box8145_1_gram16_run0Rows.map Grid.ofRows
private theorem box8145_1_gram16_run0_eq : (box8145_1_gram12_right.bind (run row8145Orientation.signs 8 0x61a5a184a461a1658194915461546541)) = box8145_1_gram16_run0 := by decide +kernel

private theorem box8145_1_gram16_run : box8145_1_gram12_right.bind (run row8145Orientation.signs 8 0x61a5a184a461a1658194915461546541) = box8145_1_gram16_run0 :=
  box8145_1_gram16_run0_eq

def box8145_1_gram16 : Tree 12 := .close 8 0x61a5a184a461a1658194915461546541
private theorem box8145_1_gram16_checked : box8145_1_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram16_run (by decide +kernel)

def box8145_1_gram12 : Tree 12 := .split 1 0xa152 4 5 (47741923030723) box8145_1_gram13 box8145_1_gram16
private theorem box8145_1_gram12_checked : box8145_1_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram12_run box8145_1_gram12_left_eq box8145_1_gram12_right_eq box8145_1_gram13_checked box8145_1_gram16_checked

private def box8145_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram11_right.bind (run row8145Orientation.signs 4 0x213032102165a152))).map Grid.toRows)
private def box8145_1_gram17_run0 : Option (Grid 12) := box8145_1_gram17_run0Rows.map Grid.ofRows
private theorem box8145_1_gram17_run0_eq : (box8145_1_gram11_right.bind (run row8145Orientation.signs 4 0x213032102165a152)) = box8145_1_gram17_run0 := by decide +kernel

private theorem box8145_1_gram17_run : box8145_1_gram11_right.bind (run row8145Orientation.signs 4 0x213032102165a152) = box8145_1_gram17_run0 :=
  box8145_1_gram17_run0_eq

private def box8145_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram17_run0 0 0 4 5 (47741923030723) false).map Grid.toRows)
private def box8145_1_gram17_left : Option (Grid 12) := box8145_1_gram17_leftRows.map Grid.ofRows
private theorem box8145_1_gram17_left_eq : splitChild? row8145Orientation.signs box8145_1_gram17_run0 0 0 4 5 (47741923030723) false = box8145_1_gram17_left := by decide +kernel

private def box8145_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram17_run0 0 0 4 5 (47741923030723) true).map Grid.toRows)
private def box8145_1_gram17_right : Option (Grid 12) := box8145_1_gram17_rightRows.map Grid.ofRows
private theorem box8145_1_gram17_right_eq : splitChild? row8145Orientation.signs box8145_1_gram17_run0 0 0 4 5 (47741923030723) true = box8145_1_gram17_right := by decide +kernel

private def box8145_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram17_left.bind (run row8145Orientation.signs 6 0x5021321082a686542154a452))).map Grid.toRows)
private def box8145_1_gram18_run0 : Option (Grid 12) := box8145_1_gram18_run0Rows.map Grid.ofRows
private theorem box8145_1_gram18_run0_eq : (box8145_1_gram17_left.bind (run row8145Orientation.signs 6 0x5021321082a686542154a452)) = box8145_1_gram18_run0 := by decide +kernel

private theorem box8145_1_gram18_run : box8145_1_gram17_left.bind (run row8145Orientation.signs 6 0x5021321082a686542154a452) = box8145_1_gram18_run0 :=
  box8145_1_gram18_run0_eq

private def box8145_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram18_run0 0 0 5 6 (85454812591741) false).map Grid.toRows)
private def box8145_1_gram18_left : Option (Grid 12) := box8145_1_gram18_leftRows.map Grid.ofRows
private theorem box8145_1_gram18_left_eq : splitChild? row8145Orientation.signs box8145_1_gram18_run0 0 0 5 6 (85454812591741) false = box8145_1_gram18_left := by decide +kernel

private def box8145_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram18_run0 0 0 5 6 (85454812591741) true).map Grid.toRows)
private def box8145_1_gram18_right : Option (Grid 12) := box8145_1_gram18_rightRows.map Grid.ofRows
private theorem box8145_1_gram18_right_eq : splitChild? row8145Orientation.signs box8145_1_gram18_run0 0 0 5 6 (85454812591741) true = box8145_1_gram18_right := by decide +kernel

private def box8145_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram18_left.bind (run row8145Orientation.signs 19 0x50424051504240512130321085b9b5a9a9545042405121303210a465a2652165615450424051))).map Grid.toRows)
private def box8145_1_gram19_run0 : Option (Grid 12) := box8145_1_gram19_run0Rows.map Grid.ofRows
private theorem box8145_1_gram19_run0_eq : (box8145_1_gram18_left.bind (run row8145Orientation.signs 19 0x50424051504240512130321085b9b5a9a9545042405121303210a465a2652165615450424051)) = box8145_1_gram19_run0 := by decide +kernel

private theorem box8145_1_gram19_run : box8145_1_gram18_left.bind (run row8145Orientation.signs 19 0x50424051504240512130321085b9b5a9a9545042405121303210a465a2652165615450424051) = box8145_1_gram19_run0 :=
  box8145_1_gram19_run0_eq

private def box8145_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram19_run0 0 0 1 5 (28981889179810) false).map Grid.toRows)
private def box8145_1_gram19_left : Option (Grid 12) := box8145_1_gram19_leftRows.map Grid.ofRows
private theorem box8145_1_gram19_left_eq : splitChild? row8145Orientation.signs box8145_1_gram19_run0 0 0 1 5 (28981889179810) false = box8145_1_gram19_left := by decide +kernel

private def box8145_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram19_run0 0 0 1 5 (28981889179810) true).map Grid.toRows)
private def box8145_1_gram19_right : Option (Grid 12) := box8145_1_gram19_rightRows.map Grid.ofRows
private theorem box8145_1_gram19_right_eq : splitChild? row8145Orientation.signs box8145_1_gram19_run0 0 0 1 5 (28981889179810) true = box8145_1_gram19_right := by decide +kernel

private def box8145_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram19_left.bind (run row8145Orientation.signs 32 0xa184a152813282412130321082a992a582a521a5a18481928342a951a25192518541824121304310321082a521a5a18481929251854182412130321082a521a58165a1848654854181658654854185b9b5a9816586548541a94081658654a062905160514051854121303210a165816521659154615450424051))).map Grid.toRows)
private def box8145_1_gram20_run0 : Option (Grid 12) := box8145_1_gram20_run0Rows.map Grid.ofRows
private theorem box8145_1_gram20_run0_eq : (box8145_1_gram19_left.bind (run row8145Orientation.signs 32 0xa184a152813282412130321082a992a582a521a5a18481928342a951a25192518541824121304310321082a521a5a18481929251854182412130321082a521a58165a1848654854181658654854185b9b5a9816586548541a94081658654a062905160514051854121303210a165816521659154615450424051)) = box8145_1_gram20_run0 := by decide +kernel

private def box8145_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram20_run0.bind (run row8145Orientation.signs 29 0xa184a152813282412130321082a992a582a521a5a18481928342a951a25192518541824121304310321082a521a5a18481929251854182412130))).map Grid.toRows)
private def box8145_1_gram20_run32 : Option (Grid 12) := box8145_1_gram20_run32Rows.map Grid.ofRows
private theorem box8145_1_gram20_run32_eq : (box8145_1_gram20_run0.bind (run row8145Orientation.signs 29 0xa184a152813282412130321082a992a582a521a5a18481928342a951a25192518541824121304310321082a521a5a18481929251854182412130)) = box8145_1_gram20_run32 := by decide +kernel

private theorem box8145_1_gram20_run : box8145_1_gram19_left.bind (run row8145Orientation.signs 61 0xa184a152813282412130321082a992a582a521a5a18481928342a951a25192518541824121304310321082a521a5a18481929251854182412130321082a521a58165a1848654854181658654854185b9b5a9816586548541a94081658654a062905160514051854121303210a165816521659154615450424051) = box8145_1_gram20_run32 :=
  run_from_eq row8145Orientation.signs 32 29 0xa184a152813282412130321082a992a582a521a5a18481928342a951a25192518541824121304310321082a521a5a18481929251854182412130321082a521a58165a1848654854181658654854185b9b5a9816586548541a94081658654a062905160514051854121303210a165816521659154615450424051 box8145_1_gram20_run0_eq (box8145_1_gram20_run32_eq)

def box8145_1_gram20 : Tree 12 := .close 61 0xa184a152813282412130321082a992a582a521a5a18481928342a951a25192518541824121304310321082a521a5a18481929251854182412130321082a521a58165a1848654854181658654854185b9b5a9816586548541a94081658654a062905160514051854121303210a165816521659154615450424051
private theorem box8145_1_gram20_checked : box8145_1_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram20_run (by decide +kernel)

private def box8145_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram19_right.bind (run row8145Orientation.signs 32 0x40a880a5a0848043a0625062834242516051405143215021a450854021304310321082a5a465216561548043a062506261528342425160514051804165214321502185402130431032108043506261528342425160514051824180414321502121304310321021656154615250424051))).map Grid.toRows)
private def box8145_1_gram21_run0 : Option (Grid 12) := box8145_1_gram21_run0Rows.map Grid.ofRows
private theorem box8145_1_gram21_run0_eq : (box8145_1_gram19_right.bind (run row8145Orientation.signs 32 0x40a880a5a0848043a0625062834242516051405143215021a450854021304310321082a5a465216561548043a062506261528342425160514051804165214321502185402130431032108043506261528342425160514051824180414321502121304310321021656154615250424051)) = box8145_1_gram21_run0 := by decide +kernel

private def box8145_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram21_run0.bind (run row8145Orientation.signs 24 0x40a880a5a0848043a0625062834242516051405143215021a450854021304310321082a5a465216561548043a0625062))).map Grid.toRows)
private def box8145_1_gram21_run32 : Option (Grid 12) := box8145_1_gram21_run32Rows.map Grid.ofRows
private theorem box8145_1_gram21_run32_eq : (box8145_1_gram21_run0.bind (run row8145Orientation.signs 24 0x40a880a5a0848043a0625062834242516051405143215021a450854021304310321082a5a465216561548043a0625062)) = box8145_1_gram21_run32 := by decide +kernel

private theorem box8145_1_gram21_run : box8145_1_gram19_right.bind (run row8145Orientation.signs 56 0x40a880a5a0848043a0625062834242516051405143215021a450854021304310321082a5a465216561548043a062506261528342425160514051804165214321502185402130431032108043506261528342425160514051824180414321502121304310321021656154615250424051) = box8145_1_gram21_run32 :=
  run_from_eq row8145Orientation.signs 32 24 0x40a880a5a0848043a0625062834242516051405143215021a450854021304310321082a5a465216561548043a062506261528342425160514051804165214321502185402130431032108043506261528342425160514051824180414321502121304310321021656154615250424051 box8145_1_gram21_run0_eq (box8145_1_gram21_run32_eq)

def box8145_1_gram21 : Tree 12 := .close 56 0x40a880a5a0848043a0625062834242516051405143215021a450854021304310321082a5a465216561548043a062506261528342425160514051804165214321502185402130431032108043506261528342425160514051824180414321502121304310321021656154615250424051
private theorem box8145_1_gram21_checked : box8145_1_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram21_run (by decide +kernel)

def box8145_1_gram19 : Tree 12 := .split 19 0x50424051504240512130321085b9b5a9a9545042405121303210a465a2652165615450424051 1 5 (28981889179810) box8145_1_gram20 box8145_1_gram21
private theorem box8145_1_gram19_checked : box8145_1_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram19_run box8145_1_gram19_left_eq box8145_1_gram19_right_eq box8145_1_gram20_checked box8145_1_gram21_checked

private def box8145_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram18_right.bind (run row8145Orientation.signs 17 0x61a5a184814361528342824143212130321082a642a6a465a2652165869496542130))).map Grid.toRows)
private def box8145_1_gram22_run0 : Option (Grid 12) := box8145_1_gram22_run0Rows.map Grid.ofRows
private theorem box8145_1_gram22_run0_eq : (box8145_1_gram18_right.bind (run row8145Orientation.signs 17 0x61a5a184814361528342824143212130321082a642a6a465a2652165869496542130)) = box8145_1_gram22_run0 := by decide +kernel

private theorem box8145_1_gram22_run : box8145_1_gram18_right.bind (run row8145Orientation.signs 17 0x61a5a184814361528342824143212130321082a642a6a465a2652165869496542130) = box8145_1_gram22_run0 :=
  box8145_1_gram22_run0_eq

def box8145_1_gram22 : Tree 12 := .close 17 0x61a5a184814361528342824143212130321082a642a6a465a2652165869496542130
private theorem box8145_1_gram22_checked : box8145_1_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram22_run (by decide +kernel)

def box8145_1_gram18 : Tree 12 := .split 6 0x5021321082a686542154a452 5 6 (85454812591741) box8145_1_gram19 box8145_1_gram22
private theorem box8145_1_gram18_checked : box8145_1_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram18_run box8145_1_gram18_left_eq box8145_1_gram18_right_eq box8145_1_gram19_checked box8145_1_gram22_checked

private def box8145_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram17_right.bind (run row8145Orientation.signs 32 0x83212130321082a686a52184834281428541824143212130321085a682a686a5218481428541824121303210219885a682a681a6a18481928691a4619651824182a6a165819496548654925491546154))).map Grid.toRows)
private def box8145_1_gram23_run0 : Option (Grid 12) := box8145_1_gram23_run0Rows.map Grid.ofRows
private theorem box8145_1_gram23_run0_eq : (box8145_1_gram17_right.bind (run row8145Orientation.signs 32 0x83212130321082a686a52184834281428541824143212130321085a682a686a5218481428541824121303210219885a682a681a6a18481928691a4619651824182a6a165819496548654925491546154)) = box8145_1_gram23_run0 := by decide +kernel

private def box8145_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram23_run0.bind (run row8145Orientation.signs 8 0x83212130321082a686a5218483428142))).map Grid.toRows)
private def box8145_1_gram23_run32 : Option (Grid 12) := box8145_1_gram23_run32Rows.map Grid.ofRows
private theorem box8145_1_gram23_run32_eq : (box8145_1_gram23_run0.bind (run row8145Orientation.signs 8 0x83212130321082a686a5218483428142)) = box8145_1_gram23_run32 := by decide +kernel

private theorem box8145_1_gram23_run : box8145_1_gram17_right.bind (run row8145Orientation.signs 40 0x83212130321082a686a52184834281428541824143212130321085a682a686a5218481428541824121303210219885a682a681a6a18481928691a4619651824182a6a165819496548654925491546154) = box8145_1_gram23_run32 :=
  run_from_eq row8145Orientation.signs 32 8 0x83212130321082a686a52184834281428541824143212130321085a682a686a5218481428541824121303210219885a682a681a6a18481928691a4619651824182a6a165819496548654925491546154 box8145_1_gram23_run0_eq (box8145_1_gram23_run32_eq)

def box8145_1_gram23 : Tree 12 := .close 40 0x83212130321082a686a52184834281428541824143212130321085a682a686a5218481428541824121303210219885a682a681a6a18481928691a4619651824182a6a165819496548654925491546154
private theorem box8145_1_gram23_checked : box8145_1_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram23_run (by decide +kernel)

def box8145_1_gram17 : Tree 12 := .split 4 0x213032102165a152 4 5 (47741923030723) box8145_1_gram18 box8145_1_gram23
private theorem box8145_1_gram17_checked : box8145_1_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram17_run box8145_1_gram17_left_eq box8145_1_gram17_right_eq box8145_1_gram18_checked box8145_1_gram23_checked

def box8145_1_gram11 : Tree 12 := .split 1 0xa265 1 5 (9476904093969) box8145_1_gram12 box8145_1_gram17
private theorem box8145_1_gram11_checked : box8145_1_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram11_run box8145_1_gram11_left_eq box8145_1_gram11_right_eq box8145_1_gram12_checked box8145_1_gram17_checked

def box8145_1_gram7 : Tree 12 := .split 0 0x0 5 6 (61863453137707) box8145_1_gram8 box8145_1_gram11
private theorem box8145_1_gram7_checked : box8145_1_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram7_run box8145_1_gram7_left_eq box8145_1_gram7_right_eq box8145_1_gram8_checked box8145_1_gram11_checked

private def box8145_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram6_right.bind (run row8145Orientation.signs 5 0xa1526541a26551646541))).map Grid.toRows)
private def box8145_1_gram24_run0 : Option (Grid 12) := box8145_1_gram24_run0Rows.map Grid.ofRows
private theorem box8145_1_gram24_run0_eq : (box8145_1_gram6_right.bind (run row8145Orientation.signs 5 0xa1526541a26551646541)) = box8145_1_gram24_run0 := by decide +kernel

private theorem box8145_1_gram24_run : box8145_1_gram6_right.bind (run row8145Orientation.signs 5 0xa1526541a26551646541) = box8145_1_gram24_run0 :=
  box8145_1_gram24_run0_eq

private def box8145_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram24_run0 0 0 5 6 (54617311783528) false).map Grid.toRows)
private def box8145_1_gram24_left : Option (Grid 12) := box8145_1_gram24_leftRows.map Grid.ofRows
private theorem box8145_1_gram24_left_eq : splitChild? row8145Orientation.signs box8145_1_gram24_run0 0 0 5 6 (54617311783528) false = box8145_1_gram24_left := by decide +kernel

private def box8145_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram24_run0 0 0 5 6 (54617311783528) true).map Grid.toRows)
private def box8145_1_gram24_right : Option (Grid 12) := box8145_1_gram24_rightRows.map Grid.ofRows
private theorem box8145_1_gram24_right_eq : splitChild? row8145Orientation.signs box8145_1_gram24_run0 0 0 5 6 (54617311783528) true = box8145_1_gram24_right := by decide +kernel

private def box8145_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram24_left.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_1_gram25_run0 : Option (Grid 12) := box8145_1_gram25_run0Rows.map Grid.ofRows
private theorem box8145_1_gram25_run0_eq : (box8145_1_gram24_left.bind (run row8145Orientation.signs 1 0xa265)) = box8145_1_gram25_run0 := by decide +kernel

private theorem box8145_1_gram25_run : box8145_1_gram24_left.bind (run row8145Orientation.signs 1 0xa265) = box8145_1_gram25_run0 :=
  box8145_1_gram25_run0_eq

def box8145_1_gram25 : Tree 12 := .close 1 0xa265
private theorem box8145_1_gram25_checked : box8145_1_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram25_run (by decide +kernel)

private def box8145_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram24_right.bind (run row8145Orientation.signs 32 0x9182984291428142829192819251425198212130321082a681a621a6a165a18492549154615421548192a45291428691a4615461965192512130321082a6a1652165819451648654915461545461))).map Grid.toRows)
private def box8145_1_gram26_run0 : Option (Grid 12) := box8145_1_gram26_run0Rows.map Grid.ofRows
private theorem box8145_1_gram26_run0_eq : (box8145_1_gram24_right.bind (run row8145Orientation.signs 32 0x9182984291428142829192819251425198212130321082a681a621a6a165a18492549154615421548192a45291428691a4615461965192512130321082a6a1652165819451648654915461545461)) = box8145_1_gram26_run0 := by decide +kernel

private def box8145_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram26_run0.bind (run row8145Orientation.signs 7 0x9182984291428142829192819251))).map Grid.toRows)
private def box8145_1_gram26_run32 : Option (Grid 12) := box8145_1_gram26_run32Rows.map Grid.ofRows
private theorem box8145_1_gram26_run32_eq : (box8145_1_gram26_run0.bind (run row8145Orientation.signs 7 0x9182984291428142829192819251)) = box8145_1_gram26_run32 := by decide +kernel

private theorem box8145_1_gram26_run : box8145_1_gram24_right.bind (run row8145Orientation.signs 39 0x9182984291428142829192819251425198212130321082a681a621a6a165a18492549154615421548192a45291428691a4615461965192512130321082a6a1652165819451648654915461545461) = box8145_1_gram26_run32 :=
  run_from_eq row8145Orientation.signs 32 7 0x9182984291428142829192819251425198212130321082a681a621a6a165a18492549154615421548192a45291428691a4615461965192512130321082a6a1652165819451648654915461545461 box8145_1_gram26_run0_eq (box8145_1_gram26_run32_eq)

def box8145_1_gram26 : Tree 12 := .close 39 0x9182984291428142829192819251425198212130321082a681a621a6a165a18492549154615421548192a45291428691a4615461965192512130321082a6a1652165819451648654915461545461
private theorem box8145_1_gram26_checked : box8145_1_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram26_run (by decide +kernel)

def box8145_1_gram24 : Tree 12 := .split 5 0xa1526541a26551646541 5 6 (54617311783528) box8145_1_gram25 box8145_1_gram26
private theorem box8145_1_gram24_checked : box8145_1_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram24_run box8145_1_gram24_left_eq box8145_1_gram24_right_eq box8145_1_gram25_checked box8145_1_gram26_checked

def box8145_1_gram6 : Tree 12 := .split 0 0x0 4 5 (80803111831807) box8145_1_gram7 box8145_1_gram24
private theorem box8145_1_gram6_checked : box8145_1_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram6_run box8145_1_gram6_left_eq box8145_1_gram6_right_eq box8145_1_gram7_checked box8145_1_gram24_checked

def box8145_1_gram2 : Tree 12 := .split 0 0x0 1 5 (-29533066077713) box8145_1_gram3 box8145_1_gram6
private theorem box8145_1_gram2_checked : box8145_1_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram2_run box8145_1_gram2_left_eq box8145_1_gram2_right_eq box8145_1_gram3_checked box8145_1_gram6_checked

private def box8145_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram1_right.bind (run row8145Orientation.signs 5 0xa1959164965454615164))).map Grid.toRows)
private def box8145_1_gram27_run0 : Option (Grid 12) := box8145_1_gram27_run0Rows.map Grid.ofRows
private theorem box8145_1_gram27_run0_eq : (box8145_1_gram1_right.bind (run row8145Orientation.signs 5 0xa1959164965454615164)) = box8145_1_gram27_run0 := by decide +kernel

private theorem box8145_1_gram27_run : box8145_1_gram1_right.bind (run row8145Orientation.signs 5 0xa1959164965454615164) = box8145_1_gram27_run0 :=
  box8145_1_gram27_run0_eq

private def box8145_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram27_run0 0 0 1 5 (9271216286021) false).map Grid.toRows)
private def box8145_1_gram27_left : Option (Grid 12) := box8145_1_gram27_leftRows.map Grid.ofRows
private theorem box8145_1_gram27_left_eq : splitChild? row8145Orientation.signs box8145_1_gram27_run0 0 0 1 5 (9271216286021) false = box8145_1_gram27_left := by decide +kernel

private def box8145_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram27_run0 0 0 1 5 (9271216286021) true).map Grid.toRows)
private def box8145_1_gram27_right : Option (Grid 12) := box8145_1_gram27_rightRows.map Grid.ofRows
private theorem box8145_1_gram27_right_eq : splitChild? row8145Orientation.signs box8145_1_gram27_run0 0 0 1 5 (9271216286021) true = box8145_1_gram27_right := by decide +kernel

private def box8145_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram27_left.bind (run row8145Orientation.signs 17 0xa1848192a46182412130321082a6a265a16521658654925491546154215454616541))).map Grid.toRows)
private def box8145_1_gram28_run0 : Option (Grid 12) := box8145_1_gram28_run0Rows.map Grid.ofRows
private theorem box8145_1_gram28_run0_eq : (box8145_1_gram27_left.bind (run row8145Orientation.signs 17 0xa1848192a46182412130321082a6a265a16521658654925491546154215454616541)) = box8145_1_gram28_run0 := by decide +kernel

private theorem box8145_1_gram28_run : box8145_1_gram27_left.bind (run row8145Orientation.signs 17 0xa1848192a46182412130321082a6a265a16521658654925491546154215454616541) = box8145_1_gram28_run0 :=
  box8145_1_gram28_run0_eq

def box8145_1_gram28 : Tree 12 := .close 17 0xa1848192a46182412130321082a6a265a16521658654925491546154215454616541
private theorem box8145_1_gram28_checked : box8145_1_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram28_run (by decide +kernel)

private theorem box8145_1_gram29_run : box8145_1_gram27_right.bind (run row8145Orientation.signs 0 0x0) = box8145_1_gram27_right :=
  run_from_zero row8145Orientation.signs 0 box8145_1_gram27_right

private def box8145_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram27_right 0 0 5 6 (143086770897495) false).map Grid.toRows)
private def box8145_1_gram29_left : Option (Grid 12) := box8145_1_gram29_leftRows.map Grid.ofRows
private theorem box8145_1_gram29_left_eq : splitChild? row8145Orientation.signs box8145_1_gram27_right 0 0 5 6 (143086770897495) false = box8145_1_gram29_left := by decide +kernel

private def box8145_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram27_right 0 0 5 6 (143086770897495) true).map Grid.toRows)
private def box8145_1_gram29_right : Option (Grid 12) := box8145_1_gram29_rightRows.map Grid.ofRows
private theorem box8145_1_gram29_right_eq : splitChild? row8145Orientation.signs box8145_1_gram27_right 0 0 5 6 (143086770897495) true = box8145_1_gram29_right := by decide +kernel

private def box8145_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram29_left.bind (run row8145Orientation.signs 18 0xa165a18481434382516261528342a4618241652143212130321082a6a265a16521658654))).map Grid.toRows)
private def box8145_1_gram30_run0 : Option (Grid 12) := box8145_1_gram30_run0Rows.map Grid.ofRows
private theorem box8145_1_gram30_run0_eq : (box8145_1_gram29_left.bind (run row8145Orientation.signs 18 0xa165a18481434382516261528342a4618241652143212130321082a6a265a16521658654)) = box8145_1_gram30_run0 := by decide +kernel

private theorem box8145_1_gram30_run : box8145_1_gram29_left.bind (run row8145Orientation.signs 18 0xa165a18481434382516261528342a4618241652143212130321082a6a265a16521658654) = box8145_1_gram30_run0 :=
  box8145_1_gram30_run0_eq

def box8145_1_gram30 : Tree 12 := .close 18 0xa165a18481434382516261528342a4618241652143212130321082a6a265a16521658654
private theorem box8145_1_gram30_checked : box8145_1_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram30_run (by decide +kernel)

private def box8145_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram29_right.bind (run row8145Orientation.signs 5 0x65212130321021656541))).map Grid.toRows)
private def box8145_1_gram31_run0 : Option (Grid 12) := box8145_1_gram31_run0Rows.map Grid.ofRows
private theorem box8145_1_gram31_run0_eq : (box8145_1_gram29_right.bind (run row8145Orientation.signs 5 0x65212130321021656541)) = box8145_1_gram31_run0 := by decide +kernel

private theorem box8145_1_gram31_run : box8145_1_gram29_right.bind (run row8145Orientation.signs 5 0x65212130321021656541) = box8145_1_gram31_run0 :=
  box8145_1_gram31_run0_eq

def box8145_1_gram31 : Tree 12 := .close 5 0x65212130321021656541
private theorem box8145_1_gram31_checked : box8145_1_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram31_run (by decide +kernel)

def box8145_1_gram29 : Tree 12 := .split 0 0x0 5 6 (143086770897495) box8145_1_gram30 box8145_1_gram31
private theorem box8145_1_gram29_checked : box8145_1_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram29_run box8145_1_gram29_left_eq box8145_1_gram29_right_eq box8145_1_gram30_checked box8145_1_gram31_checked

def box8145_1_gram27 : Tree 12 := .split 5 0xa1959164965454615164 1 5 (9271216286021) box8145_1_gram28 box8145_1_gram29
private theorem box8145_1_gram27_checked : box8145_1_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram27_run box8145_1_gram27_left_eq box8145_1_gram27_right_eq box8145_1_gram28_checked box8145_1_gram29_checked

def box8145_1_gram1 : Tree 12 := .split 2 0x85b9b5a9 5 6 (109046172045775) box8145_1_gram2 box8145_1_gram27
theorem box8145_1_gram1_checked : box8145_1_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram1_run box8145_1_gram1_left_eq box8145_1_gram1_right_eq box8145_1_gram2_checked box8145_1_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
