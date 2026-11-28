module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box00.Bounds

/-! # Gram checks for row 8145 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_0_gram1_run : box8145_0_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_0_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_0_gram0_left

private def box8145_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram0_left 0 0 5 6 (108564210633527) false).map Grid.toRows)
private def box8145_0_gram1_left : Option (Grid 12) := box8145_0_gram1_leftRows.map Grid.ofRows
private theorem box8145_0_gram1_left_eq : splitChild? row8145Orientation.signs box8145_0_gram0_left 0 0 5 6 (108564210633527) false = box8145_0_gram1_left := by decide +kernel

private def box8145_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram0_left 0 0 5 6 (108564210633527) true).map Grid.toRows)
private def box8145_0_gram1_right : Option (Grid 12) := box8145_0_gram1_rightRows.map Grid.ofRows
private theorem box8145_0_gram1_right_eq : splitChild? row8145Orientation.signs box8145_0_gram0_left 0 0 5 6 (108564210633527) true = box8145_0_gram1_right := by decide +kernel

private theorem box8145_0_gram2_run : box8145_0_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_0_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_0_gram1_left

private def box8145_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram1_left 0 0 1 5 (-31895001929346) false).map Grid.toRows)
private def box8145_0_gram2_left : Option (Grid 12) := box8145_0_gram2_leftRows.map Grid.ofRows
private theorem box8145_0_gram2_left_eq : splitChild? row8145Orientation.signs box8145_0_gram1_left 0 0 1 5 (-31895001929346) false = box8145_0_gram2_left := by decide +kernel

private def box8145_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram1_left 0 0 1 5 (-31895001929346) true).map Grid.toRows)
private def box8145_0_gram2_right : Option (Grid 12) := box8145_0_gram2_rightRows.map Grid.ofRows
private theorem box8145_0_gram2_right_eq : splitChild? row8145Orientation.signs box8145_0_gram1_left 0 0 1 5 (-31895001929346) true = box8145_0_gram2_right := by decide +kernel

private def box8145_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram2_left.bind (run row8145Orientation.signs 13 0xa184a461a184a162819491542154a461546165215142a195a265))).map Grid.toRows)
private def box8145_0_gram3_run0 : Option (Grid 12) := box8145_0_gram3_run0Rows.map Grid.ofRows
private theorem box8145_0_gram3_run0_eq : (box8145_0_gram2_left.bind (run row8145Orientation.signs 13 0xa184a461a184a162819491542154a461546165215142a195a265)) = box8145_0_gram3_run0 := by decide +kernel

private theorem box8145_0_gram3_run : box8145_0_gram2_left.bind (run row8145Orientation.signs 13 0xa184a461a184a162819491542154a461546165215142a195a265) = box8145_0_gram3_run0 :=
  box8145_0_gram3_run0_eq

private def box8145_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram3_run0 0 0 5 6 (64918001238800) false).map Grid.toRows)
private def box8145_0_gram3_left : Option (Grid 12) := box8145_0_gram3_leftRows.map Grid.ofRows
private theorem box8145_0_gram3_left_eq : splitChild? row8145Orientation.signs box8145_0_gram3_run0 0 0 5 6 (64918001238800) false = box8145_0_gram3_left := by decide +kernel

private def box8145_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram3_run0 0 0 5 6 (64918001238800) true).map Grid.toRows)
private def box8145_0_gram3_right : Option (Grid 12) := box8145_0_gram3_rightRows.map Grid.ofRows
private theorem box8145_0_gram3_right_eq : splitChild? row8145Orientation.signs box8145_0_gram3_run0 0 0 5 6 (64918001238800) true = box8145_0_gram3_right := by decide +kernel

private def box8145_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram3_left.bind (run row8145Orientation.signs 28 0xa651652151a621a661a5a165a184615465a2a461542151a621a6a265a16521658194a18451649154615465a2a4525461a265516465a2a265))).map Grid.toRows)
private def box8145_0_gram4_run0 : Option (Grid 12) := box8145_0_gram4_run0Rows.map Grid.ofRows
private theorem box8145_0_gram4_run0_eq : (box8145_0_gram3_left.bind (run row8145Orientation.signs 28 0xa651652151a621a661a5a165a184615465a2a461542151a621a6a265a16521658194a18451649154615465a2a4525461a265516465a2a265)) = box8145_0_gram4_run0 := by decide +kernel

private theorem box8145_0_gram4_run : box8145_0_gram3_left.bind (run row8145Orientation.signs 28 0xa651652151a621a661a5a165a184615465a2a461542151a621a6a265a16521658194a18451649154615465a2a4525461a265516465a2a265) = box8145_0_gram4_run0 :=
  box8145_0_gram4_run0_eq

def box8145_0_gram4 : Tree 12 := .close 28 0xa651652151a621a661a5a165a184615465a2a461542151a621a6a265a16521658194a18451649154615465a2a4525461a265516465a2a265
private theorem box8145_0_gram4_checked : box8145_0_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram4_run (by decide +kernel)

private def box8145_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram3_right.bind (run row8145Orientation.signs 15 0xa165a184615465a1a461546151a6a1658194a184516491546154a4615461))).map Grid.toRows)
private def box8145_0_gram5_run0 : Option (Grid 12) := box8145_0_gram5_run0Rows.map Grid.ofRows
private theorem box8145_0_gram5_run0_eq : (box8145_0_gram3_right.bind (run row8145Orientation.signs 15 0xa165a184615465a1a461546151a6a1658194a184516491546154a4615461)) = box8145_0_gram5_run0 := by decide +kernel

private theorem box8145_0_gram5_run : box8145_0_gram3_right.bind (run row8145Orientation.signs 15 0xa165a184615465a1a461546151a6a1658194a184516491546154a4615461) = box8145_0_gram5_run0 :=
  box8145_0_gram5_run0_eq

def box8145_0_gram5 : Tree 12 := .close 15 0xa165a184615465a1a461546151a6a1658194a184516491546154a4615461
private theorem box8145_0_gram5_checked : box8145_0_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram5_run (by decide +kernel)

def box8145_0_gram3 : Tree 12 := .split 13 0xa184a461a184a162819491542154a461546165215142a195a265 5 6 (64918001238800) box8145_0_gram4 box8145_0_gram5
private theorem box8145_0_gram3_checked : box8145_0_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram3_run box8145_0_gram3_left_eq box8145_0_gram3_right_eq box8145_0_gram4_checked box8145_0_gram5_checked

private theorem box8145_0_gram6_run : box8145_0_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_0_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_0_gram2_right

private def box8145_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram2_right 0 0 4 5 (80056725287139) false).map Grid.toRows)
private def box8145_0_gram6_left : Option (Grid 12) := box8145_0_gram6_leftRows.map Grid.ofRows
private theorem box8145_0_gram6_left_eq : splitChild? row8145Orientation.signs box8145_0_gram2_right 0 0 4 5 (80056725287139) false = box8145_0_gram6_left := by decide +kernel

private def box8145_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram2_right 0 0 4 5 (80056725287139) true).map Grid.toRows)
private def box8145_0_gram6_right : Option (Grid 12) := box8145_0_gram6_rightRows.map Grid.ofRows
private theorem box8145_0_gram6_right_eq : splitChild? row8145Orientation.signs box8145_0_gram2_right 0 0 4 5 (80056725287139) true = box8145_0_gram6_right := by decide +kernel

private def box8145_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram6_left.bind (run row8145Orientation.signs 1 0x9154))).map Grid.toRows)
private def box8145_0_gram7_run0 : Option (Grid 12) := box8145_0_gram7_run0Rows.map Grid.ofRows
private theorem box8145_0_gram7_run0_eq : (box8145_0_gram6_left.bind (run row8145Orientation.signs 1 0x9154)) = box8145_0_gram7_run0 := by decide +kernel

private theorem box8145_0_gram7_run : box8145_0_gram6_left.bind (run row8145Orientation.signs 1 0x9154) = box8145_0_gram7_run0 :=
  box8145_0_gram7_run0_eq

private def box8145_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram7_run0 0 0 5 6 (61087044353718) false).map Grid.toRows)
private def box8145_0_gram7_left : Option (Grid 12) := box8145_0_gram7_leftRows.map Grid.ofRows
private theorem box8145_0_gram7_left_eq : splitChild? row8145Orientation.signs box8145_0_gram7_run0 0 0 5 6 (61087044353718) false = box8145_0_gram7_left := by decide +kernel

private def box8145_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram7_run0 0 0 5 6 (61087044353718) true).map Grid.toRows)
private def box8145_0_gram7_right : Option (Grid 12) := box8145_0_gram7_rightRows.map Grid.ofRows
private theorem box8145_0_gram7_right_eq : splitChild? row8145Orientation.signs box8145_0_gram7_run0 0 0 5 6 (61087044353718) true = box8145_0_gram7_right := by decide +kernel

private def box8145_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram7_left.bind (run row8145Orientation.signs 28 0x21a6a265a18465a291422130321021a6a465a2658165a18465a2a465a265816565a2a26565a2a26565a2a26565a2a452a26565a2a152a265))).map Grid.toRows)
private def box8145_0_gram8_run0 : Option (Grid 12) := box8145_0_gram8_run0Rows.map Grid.ofRows
private theorem box8145_0_gram8_run0_eq : (box8145_0_gram7_left.bind (run row8145Orientation.signs 28 0x21a6a265a18465a291422130321021a6a465a2658165a18465a2a465a265816565a2a26565a2a26565a2a26565a2a452a26565a2a152a265)) = box8145_0_gram8_run0 := by decide +kernel

private theorem box8145_0_gram8_run : box8145_0_gram7_left.bind (run row8145Orientation.signs 28 0x21a6a265a18465a291422130321021a6a465a2658165a18465a2a465a265816565a2a26565a2a26565a2a26565a2a452a26565a2a152a265) = box8145_0_gram8_run0 :=
  box8145_0_gram8_run0_eq

private def box8145_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram8_run0 0 0 1 5 (7447051566452) false).map Grid.toRows)
private def box8145_0_gram8_left : Option (Grid 12) := box8145_0_gram8_leftRows.map Grid.ofRows
private theorem box8145_0_gram8_left_eq : splitChild? row8145Orientation.signs box8145_0_gram8_run0 0 0 1 5 (7447051566452) false = box8145_0_gram8_left := by decide +kernel

private def box8145_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram8_run0 0 0 1 5 (7447051566452) true).map Grid.toRows)
private def box8145_0_gram8_right : Option (Grid 12) := box8145_0_gram8_rightRows.map Grid.ofRows
private theorem box8145_0_gram8_right_eq : splitChild? row8145Orientation.signs box8145_0_gram8_run0 0 0 1 5 (7447051566452) true = box8145_0_gram8_right := by decide +kernel

private def box8145_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram8_left.bind (run row8145Orientation.signs 6 0x312021a661a5a165a1848165))).map Grid.toRows)
private def box8145_0_gram9_run0 : Option (Grid 12) := box8145_0_gram9_run0Rows.map Grid.ofRows
private theorem box8145_0_gram9_run0_eq : (box8145_0_gram8_left.bind (run row8145Orientation.signs 6 0x312021a661a5a165a1848165)) = box8145_0_gram9_run0 := by decide +kernel

private theorem box8145_0_gram9_run : box8145_0_gram8_left.bind (run row8145Orientation.signs 6 0x312021a661a5a165a1848165) = box8145_0_gram9_run0 :=
  box8145_0_gram9_run0_eq

def box8145_0_gram9 : Tree 12 := .close 6 0x312021a661a5a165a1848165
private theorem box8145_0_gram9_checked : box8145_0_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram9_run (by decide +kernel)

private def box8145_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram8_right.bind (run row8145Orientation.signs 32 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a642a6a4658165a152864282412130321082a68165216565a2864282412130321082a642a6a465a265816565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a22130321086a9a265216565a2965121303210))).map Grid.toRows)
private def box8145_0_gram10_run0 : Option (Grid 12) := box8145_0_gram10_run0Rows.map Grid.ofRows
private theorem box8145_0_gram10_run0_eq : (box8145_0_gram8_right.bind (run row8145Orientation.signs 32 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a642a6a4658165a152864282412130321082a68165216565a2864282412130321082a642a6a465a265816565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a22130321086a9a265216565a2965121303210)) = box8145_0_gram10_run0 := by decide +kernel

private def box8145_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram10_run0.bind (run row8145Orientation.signs 32 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a642a6a4658165a152864282412130321082a68165216565a2864282412130321082a642a6a465a265816565a2864282412130321082a642a6a465a26581652165))).map Grid.toRows)
private def box8145_0_gram10_run32 : Option (Grid 12) := box8145_0_gram10_run32Rows.map Grid.ofRows
private theorem box8145_0_gram10_run32_eq : (box8145_0_gram10_run0.bind (run row8145Orientation.signs 32 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a642a6a4658165a152864282412130321082a68165216565a2864282412130321082a642a6a465a265816565a2864282412130321082a642a6a465a26581652165)) = box8145_0_gram10_run32 := by decide +kernel

private def box8145_0_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram10_run32.bind (run row8145Orientation.signs 32 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a6))).map Grid.toRows)
private def box8145_0_gram10_run64 : Option (Grid 12) := box8145_0_gram10_run64Rows.map Grid.ofRows
private theorem box8145_0_gram10_run64_eq : (box8145_0_gram10_run32.bind (run row8145Orientation.signs 32 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a6)) = box8145_0_gram10_run64 := by decide +kernel

private def box8145_0_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram10_run64.bind (run row8145Orientation.signs 5 0x815485a2824185a681a6))).map Grid.toRows)
private def box8145_0_gram10_run96 : Option (Grid 12) := box8145_0_gram10_run96Rows.map Grid.ofRows
private theorem box8145_0_gram10_run96_eq : (box8145_0_gram10_run64.bind (run row8145Orientation.signs 5 0x815485a2824185a681a6)) = box8145_0_gram10_run96 := by decide +kernel

private theorem box8145_0_gram10_run : box8145_0_gram8_right.bind (run row8145Orientation.signs 101 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a642a6a4658165a152864282412130321082a68165216565a2864282412130321082a642a6a465a265816565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a22130321086a9a265216565a2965121303210) = box8145_0_gram10_run96 :=
  run_from_eq row8145Orientation.signs 32 69 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a642a6a4658165a152864282412130321082a68165216565a2864282412130321082a642a6a465a265816565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a22130321086a9a265216565a2965121303210 box8145_0_gram10_run0_eq (run_from_eq row8145Orientation.signs 32 37 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a642a6a4658165a152864282412130321082a68165216565a2864282412130321082a642a6a465a265816565a2864282412130321082a642a6a465a26581652165 box8145_0_gram10_run32_eq (run_from_eq row8145Orientation.signs 32 5 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a6 box8145_0_gram10_run64_eq (box8145_0_gram10_run96_eq)))

def box8145_0_gram10 : Tree 12 := .close 101 0x815485a2824185a681a68165a184864282412130321085a682a621a68165a184864282412130321082a621a68165a184864282412130321082a621a68165a184864282412130321082a642a6a4658165a152864282412130321082a68165216565a2864282412130321082a642a6a465a265816565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a2864282412130321082a642a6a465a2658165216565a22130321086a9a265216565a2965121303210
private theorem box8145_0_gram10_checked : box8145_0_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram10_run (by decide +kernel)

def box8145_0_gram8 : Tree 12 := .split 28 0x21a6a265a18465a291422130321021a6a465a2658165a18465a2a465a265816565a2a26565a2a26565a2a26565a2a452a26565a2a152a265 1 5 (7447051566452) box8145_0_gram9 box8145_0_gram10
private theorem box8145_0_gram8_checked : box8145_0_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram8_run box8145_0_gram8_left_eq box8145_0_gram8_right_eq box8145_0_gram9_checked box8145_0_gram10_checked

private def box8145_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram7_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_0_gram11_run0 : Option (Grid 12) := box8145_0_gram11_run0Rows.map Grid.ofRows
private theorem box8145_0_gram11_run0_eq : (box8145_0_gram7_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_0_gram11_run0 := by decide +kernel

private theorem box8145_0_gram11_run : box8145_0_gram7_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_0_gram11_run0 :=
  box8145_0_gram11_run0_eq

private def box8145_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram11_run0 0 0 1 5 (7447051566452) false).map Grid.toRows)
private def box8145_0_gram11_left : Option (Grid 12) := box8145_0_gram11_leftRows.map Grid.ofRows
private theorem box8145_0_gram11_left_eq : splitChild? row8145Orientation.signs box8145_0_gram11_run0 0 0 1 5 (7447051566452) false = box8145_0_gram11_left := by decide +kernel

private def box8145_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram11_run0 0 0 1 5 (7447051566452) true).map Grid.toRows)
private def box8145_0_gram11_right : Option (Grid 12) := box8145_0_gram11_rightRows.map Grid.ofRows
private theorem box8145_0_gram11_right_eq : splitChild? row8145Orientation.signs box8145_0_gram11_run0 0 0 1 5 (7447051566452) true = box8145_0_gram11_right := by decide +kernel

private def box8145_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram11_left.bind (run row8145Orientation.signs 4 0x819491542154a152))).map Grid.toRows)
private def box8145_0_gram12_run0 : Option (Grid 12) := box8145_0_gram12_run0Rows.map Grid.ofRows
private theorem box8145_0_gram12_run0_eq : (box8145_0_gram11_left.bind (run row8145Orientation.signs 4 0x819491542154a152)) = box8145_0_gram12_run0 := by decide +kernel

private theorem box8145_0_gram12_run : box8145_0_gram11_left.bind (run row8145Orientation.signs 4 0x819491542154a152) = box8145_0_gram12_run0 :=
  box8145_0_gram12_run0_eq

private def box8145_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram12_run0 0 0 4 5 (46833301680524) false).map Grid.toRows)
private def box8145_0_gram12_left : Option (Grid 12) := box8145_0_gram12_leftRows.map Grid.ofRows
private theorem box8145_0_gram12_left_eq : splitChild? row8145Orientation.signs box8145_0_gram12_run0 0 0 4 5 (46833301680524) false = box8145_0_gram12_left := by decide +kernel

private def box8145_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram12_run0 0 0 4 5 (46833301680524) true).map Grid.toRows)
private def box8145_0_gram12_right : Option (Grid 12) := box8145_0_gram12_rightRows.map Grid.ofRows
private theorem box8145_0_gram12_right_eq : splitChild? row8145Orientation.signs box8145_0_gram12_run0 0 0 4 5 (46833301680524) true = box8145_0_gram12_right := by decide +kernel

private def box8145_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram12_left.bind (run row8145Orientation.signs 32 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a682a561a5a165a184834265a18541824143212130321051a621a661a5a465a1658165a18465a12130321021a661a5a465a165a18465a1a465a165a184a45265a1a2512130321085b9b5a921a6a9b5a165a184a45265a1a25121303210b59882a621a6a184a4528691a25185412130321021a6a1658194a184965491546154a452))).map Grid.toRows)
private def box8145_0_gram13_run0 : Option (Grid 12) := box8145_0_gram13_run0Rows.map Grid.ofRows
private theorem box8145_0_gram13_run0_eq : (box8145_0_gram12_left.bind (run row8145Orientation.signs 32 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a682a561a5a165a184834265a18541824143212130321051a621a661a5a465a1658165a18465a12130321021a661a5a465a165a18465a1a465a165a184a45265a1a2512130321085b9b5a921a6a9b5a165a184a45265a1a25121303210b59882a621a6a184a4528691a25185412130321021a6a1658194a184965491546154a452)) = box8145_0_gram13_run0 := by decide +kernel

private def box8145_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram13_run0.bind (run row8145Orientation.signs 32 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a682a561a5a165a184834265a18541824143212130321051a621a661a5a465a1658165a18465a12130321021a661a5a465a165a18465a1a465a165a184a45265a1))).map Grid.toRows)
private def box8145_0_gram13_run32 : Option (Grid 12) := box8145_0_gram13_run32Rows.map Grid.ofRows
private theorem box8145_0_gram13_run32_eq : (box8145_0_gram13_run0.bind (run row8145Orientation.signs 32 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a682a561a5a165a184834265a18541824143212130321051a621a661a5a465a1658165a18465a12130321021a661a5a465a165a18465a1a465a165a184a45265a1)) = box8145_0_gram13_run32 := by decide +kernel

private def box8145_0_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram13_run32.bind (run row8145Orientation.signs 19 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a6))).map Grid.toRows)
private def box8145_0_gram13_run64 : Option (Grid 12) := box8145_0_gram13_run64Rows.map Grid.ofRows
private theorem box8145_0_gram13_run64_eq : (box8145_0_gram13_run32.bind (run row8145Orientation.signs 19 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a6)) = box8145_0_gram13_run64 := by decide +kernel

private theorem box8145_0_gram13_run : box8145_0_gram12_left.bind (run row8145Orientation.signs 83 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a682a561a5a165a184834265a18541824143212130321051a621a661a5a465a1658165a18465a12130321021a661a5a465a165a18465a1a465a165a184a45265a1a2512130321085b9b5a921a6a9b5a165a184a45265a1a25121303210b59882a621a6a184a4528691a25185412130321021a6a1658194a184965491546154a452) = box8145_0_gram13_run64 :=
  run_from_eq row8145Orientation.signs 32 51 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a682a561a5a165a184834265a18541824143212130321051a621a661a5a465a1658165a18465a12130321021a661a5a465a165a18465a1a465a165a184a45265a1a2512130321085b9b5a921a6a9b5a165a184a45265a1a25121303210b59882a621a6a184a4528691a25185412130321021a6a1658194a184965491546154a452 box8145_0_gram13_run0_eq (run_from_eq row8145Orientation.signs 32 19 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a682a561a5a165a184834265a18541824143212130321051a621a661a5a465a1658165a18465a12130321021a661a5a465a165a18465a1a465a165a184a45265a1 box8145_0_gram13_run32_eq (box8145_0_gram13_run64_eq))

def box8145_0_gram13 : Tree 12 := .close 83 0xa084a062806286428032a461a451a25160514051824180416521502140212130321051a621a682a561a5a165a184834265a18541824143212130321051a621a661a5a465a1658165a18465a12130321021a661a5a465a165a18465a1a465a165a184a45265a1a2512130321085b9b5a921a6a9b5a165a184a45265a1a25121303210b59882a621a6a184a4528691a25185412130321021a6a1658194a184965491546154a452
private theorem box8145_0_gram13_checked : box8145_0_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram13_run (by decide +kernel)

private def box8145_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram12_right.bind (run row8145Orientation.signs 7 0x61a5a184a461a165819491546154))).map Grid.toRows)
private def box8145_0_gram14_run0 : Option (Grid 12) := box8145_0_gram14_run0Rows.map Grid.ofRows
private theorem box8145_0_gram14_run0_eq : (box8145_0_gram12_right.bind (run row8145Orientation.signs 7 0x61a5a184a461a165819491546154)) = box8145_0_gram14_run0 := by decide +kernel

private theorem box8145_0_gram14_run : box8145_0_gram12_right.bind (run row8145Orientation.signs 7 0x61a5a184a461a165819491546154) = box8145_0_gram14_run0 :=
  box8145_0_gram14_run0_eq

def box8145_0_gram14 : Tree 12 := .close 7 0x61a5a184a461a165819491546154
private theorem box8145_0_gram14_checked : box8145_0_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram14_run (by decide +kernel)

def box8145_0_gram12 : Tree 12 := .split 4 0x819491542154a152 4 5 (46833301680524) box8145_0_gram13 box8145_0_gram14
private theorem box8145_0_gram12_checked : box8145_0_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram12_run box8145_0_gram12_left_eq box8145_0_gram12_right_eq box8145_0_gram13_checked box8145_0_gram14_checked

private def box8145_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram11_right.bind (run row8145Orientation.signs 4 0x213032102165a152))).map Grid.toRows)
private def box8145_0_gram15_run0 : Option (Grid 12) := box8145_0_gram15_run0Rows.map Grid.ofRows
private theorem box8145_0_gram15_run0_eq : (box8145_0_gram11_right.bind (run row8145Orientation.signs 4 0x213032102165a152)) = box8145_0_gram15_run0 := by decide +kernel

private theorem box8145_0_gram15_run : box8145_0_gram11_right.bind (run row8145Orientation.signs 4 0x213032102165a152) = box8145_0_gram15_run0 :=
  box8145_0_gram15_run0_eq

private def box8145_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram15_run0 0 0 4 5 (46833301680524) false).map Grid.toRows)
private def box8145_0_gram15_left : Option (Grid 12) := box8145_0_gram15_leftRows.map Grid.ofRows
private theorem box8145_0_gram15_left_eq : splitChild? row8145Orientation.signs box8145_0_gram15_run0 0 0 4 5 (46833301680524) false = box8145_0_gram15_left := by decide +kernel

private def box8145_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram15_run0 0 0 4 5 (46833301680524) true).map Grid.toRows)
private def box8145_0_gram15_right : Option (Grid 12) := box8145_0_gram15_rightRows.map Grid.ofRows
private theorem box8145_0_gram15_right_eq : splitChild? row8145Orientation.signs box8145_0_gram15_run0 0 0 4 5 (46833301680524) true = box8145_0_gram15_right := by decide +kernel

private def box8145_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram15_left.bind (run row8145Orientation.signs 8 0x2130321050212130321086542154a452))).map Grid.toRows)
private def box8145_0_gram16_run0 : Option (Grid 12) := box8145_0_gram16_run0Rows.map Grid.ofRows
private theorem box8145_0_gram16_run0_eq : (box8145_0_gram15_left.bind (run row8145Orientation.signs 8 0x2130321050212130321086542154a452)) = box8145_0_gram16_run0 := by decide +kernel

private theorem box8145_0_gram16_run : box8145_0_gram15_left.bind (run row8145Orientation.signs 8 0x2130321050212130321086542154a452) = box8145_0_gram16_run0 :=
  box8145_0_gram16_run0_eq

private def box8145_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram16_run0 0 0 5 6 (84825627493622) false).map Grid.toRows)
private def box8145_0_gram16_left : Option (Grid 12) := box8145_0_gram16_leftRows.map Grid.ofRows
private theorem box8145_0_gram16_left_eq : splitChild? row8145Orientation.signs box8145_0_gram16_run0 0 0 5 6 (84825627493622) false = box8145_0_gram16_left := by decide +kernel

private def box8145_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram16_run0 0 0 5 6 (84825627493622) true).map Grid.toRows)
private def box8145_0_gram16_right : Option (Grid 12) := box8145_0_gram16_rightRows.map Grid.ofRows
private theorem box8145_0_gram16_right_eq : splitChild? row8145Orientation.signs box8145_0_gram16_run0 0 0 5 6 (84825627493622) true = box8145_0_gram16_right := by decide +kernel

private def box8145_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram16_left.bind (run row8145Orientation.signs 14 0x2130321085b9b5a982a686a4a95450424051a465a265216550424051))).map Grid.toRows)
private def box8145_0_gram17_run0 : Option (Grid 12) := box8145_0_gram17_run0Rows.map Grid.ofRows
private theorem box8145_0_gram17_run0_eq : (box8145_0_gram16_left.bind (run row8145Orientation.signs 14 0x2130321085b9b5a982a686a4a95450424051a465a265216550424051)) = box8145_0_gram17_run0 := by decide +kernel

private theorem box8145_0_gram17_run : box8145_0_gram16_left.bind (run row8145Orientation.signs 14 0x2130321085b9b5a982a686a4a95450424051a465a265216550424051) = box8145_0_gram17_run0 :=
  box8145_0_gram17_run0_eq

private def box8145_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram17_run0 0 0 1 5 (27118078314351) false).map Grid.toRows)
private def box8145_0_gram17_left : Option (Grid 12) := box8145_0_gram17_leftRows.map Grid.ofRows
private theorem box8145_0_gram17_left_eq : splitChild? row8145Orientation.signs box8145_0_gram17_run0 0 0 1 5 (27118078314351) false = box8145_0_gram17_left := by decide +kernel

private def box8145_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram17_run0 0 0 1 5 (27118078314351) true).map Grid.toRows)
private def box8145_0_gram17_right : Option (Grid 12) := box8145_0_gram17_rightRows.map Grid.ofRows
private theorem box8145_0_gram17_right_eq : splitChild? row8145Orientation.signs box8145_0_gram17_run0 0 0 1 5 (27118078314351) true = box8145_0_gram17_right := by decide +kernel

private def box8145_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram17_left.bind (run row8145Orientation.signs 32 0xa184a1528152854182412130321085a982a521a5a1848192a951925185418241a9402130321082a521a58165a1848654a0629051605140518541816586548541a16581659154615450424051))).map Grid.toRows)
private def box8145_0_gram18_run0 : Option (Grid 12) := box8145_0_gram18_run0Rows.map Grid.ofRows
private theorem box8145_0_gram18_run0_eq : (box8145_0_gram17_left.bind (run row8145Orientation.signs 32 0xa184a1528152854182412130321085a982a521a5a1848192a951925185418241a9402130321082a521a58165a1848654a0629051605140518541816586548541a16581659154615450424051)) = box8145_0_gram18_run0 := by decide +kernel

private def box8145_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram18_run0.bind (run row8145Orientation.signs 6 0xa184a1528152854182412130))).map Grid.toRows)
private def box8145_0_gram18_run32 : Option (Grid 12) := box8145_0_gram18_run32Rows.map Grid.ofRows
private theorem box8145_0_gram18_run32_eq : (box8145_0_gram18_run0.bind (run row8145Orientation.signs 6 0xa184a1528152854182412130)) = box8145_0_gram18_run32 := by decide +kernel

private theorem box8145_0_gram18_run : box8145_0_gram17_left.bind (run row8145Orientation.signs 38 0xa184a1528152854182412130321085a982a521a5a1848192a951925185418241a9402130321082a521a58165a1848654a0629051605140518541816586548541a16581659154615450424051) = box8145_0_gram18_run32 :=
  run_from_eq row8145Orientation.signs 32 6 0xa184a1528152854182412130321085a982a521a5a1848192a951925185418241a9402130321082a521a58165a1848654a0629051605140518541816586548541a16581659154615450424051 box8145_0_gram18_run0_eq (box8145_0_gram18_run32_eq)

def box8145_0_gram18 : Tree 12 := .close 38 0xa184a1528152854182412130321085a982a521a5a1848192a951925185418241a9402130321082a521a58165a1848654a0629051605140518541816586548541a16581659154615450424051
private theorem box8145_0_gram18_checked : box8145_0_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram18_run (by decide +kernel)

private def box8145_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram17_right.bind (run row8145Orientation.signs 32 0xa084a462a0628032a461425160514051824180416521a4502130321082a5a2658165216586a4a18461548143a462a0625062a1526152834242516051405165214321502185402130431032102165615480436152834250424251405180416521432121304310321021656154615250424051))).map Grid.toRows)
private def box8145_0_gram19_run0 : Option (Grid 12) := box8145_0_gram19_run0Rows.map Grid.ofRows
private theorem box8145_0_gram19_run0_eq : (box8145_0_gram17_right.bind (run row8145Orientation.signs 32 0xa084a462a0628032a461425160514051824180416521a4502130321082a5a2658165216586a4a18461548143a462a0625062a1526152834242516051405165214321502185402130431032102165615480436152834250424251405180416521432121304310321021656154615250424051)) = box8145_0_gram19_run0 := by decide +kernel

private def box8145_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram19_run0.bind (run row8145Orientation.signs 25 0xa084a462a0628032a461425160514051824180416521a4502130321082a5a2658165216586a4a18461548143a462a0625062))).map Grid.toRows)
private def box8145_0_gram19_run32 : Option (Grid 12) := box8145_0_gram19_run32Rows.map Grid.ofRows
private theorem box8145_0_gram19_run32_eq : (box8145_0_gram19_run0.bind (run row8145Orientation.signs 25 0xa084a462a0628032a461425160514051824180416521a4502130321082a5a2658165216586a4a18461548143a462a0625062)) = box8145_0_gram19_run32 := by decide +kernel

private theorem box8145_0_gram19_run : box8145_0_gram17_right.bind (run row8145Orientation.signs 57 0xa084a462a0628032a461425160514051824180416521a4502130321082a5a2658165216586a4a18461548143a462a0625062a1526152834242516051405165214321502185402130431032102165615480436152834250424251405180416521432121304310321021656154615250424051) = box8145_0_gram19_run32 :=
  run_from_eq row8145Orientation.signs 32 25 0xa084a462a0628032a461425160514051824180416521a4502130321082a5a2658165216586a4a18461548143a462a0625062a1526152834242516051405165214321502185402130431032102165615480436152834250424251405180416521432121304310321021656154615250424051 box8145_0_gram19_run0_eq (box8145_0_gram19_run32_eq)

def box8145_0_gram19 : Tree 12 := .close 57 0xa084a462a0628032a461425160514051824180416521a4502130321082a5a2658165216586a4a18461548143a462a0625062a1526152834242516051405165214321502185402130431032102165615480436152834250424251405180416521432121304310321021656154615250424051
private theorem box8145_0_gram19_checked : box8145_0_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram19_run (by decide +kernel)

def box8145_0_gram17 : Tree 12 := .split 14 0x2130321085b9b5a982a686a4a95450424051a465a265216550424051 1 5 (27118078314351) box8145_0_gram18 box8145_0_gram19
private theorem box8145_0_gram17_checked : box8145_0_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram17_run box8145_0_gram17_left_eq box8145_0_gram17_right_eq box8145_0_gram18_checked box8145_0_gram19_checked

private def box8145_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram16_right.bind (run row8145Orientation.signs 17 0xa165a1848143516261528342824143212130321082a642a6a465a265216586949654))).map Grid.toRows)
private def box8145_0_gram20_run0 : Option (Grid 12) := box8145_0_gram20_run0Rows.map Grid.ofRows
private theorem box8145_0_gram20_run0_eq : (box8145_0_gram16_right.bind (run row8145Orientation.signs 17 0xa165a1848143516261528342824143212130321082a642a6a465a265216586949654)) = box8145_0_gram20_run0 := by decide +kernel

private theorem box8145_0_gram20_run : box8145_0_gram16_right.bind (run row8145Orientation.signs 17 0xa165a1848143516261528342824143212130321082a642a6a465a265216586949654) = box8145_0_gram20_run0 :=
  box8145_0_gram20_run0_eq

def box8145_0_gram20 : Tree 12 := .close 17 0xa165a1848143516261528342824143212130321082a642a6a465a265216586949654
private theorem box8145_0_gram20_checked : box8145_0_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram20_run (by decide +kernel)

def box8145_0_gram16 : Tree 12 := .split 8 0x2130321050212130321086542154a452 5 6 (84825627493622) box8145_0_gram17 box8145_0_gram20
private theorem box8145_0_gram16_checked : box8145_0_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram16_run box8145_0_gram16_left_eq box8145_0_gram16_right_eq box8145_0_gram17_checked box8145_0_gram20_checked

private def box8145_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram15_right.bind (run row8145Orientation.signs 32 0x91829142814292819251824121303210219882a686a59142814286918291854121303210219885a682a681a6a1848691a4619651a16581949654925491546154))).map Grid.toRows)
private def box8145_0_gram21_run0 : Option (Grid 12) := box8145_0_gram21_run0Rows.map Grid.ofRows
private theorem box8145_0_gram21_run0_eq : (box8145_0_gram15_right.bind (run row8145Orientation.signs 32 0x91829142814292819251824121303210219882a686a59142814286918291854121303210219885a682a681a6a1848691a4619651a16581949654925491546154)) = box8145_0_gram21_run0 := by decide +kernel

private theorem box8145_0_gram21_run : box8145_0_gram15_right.bind (run row8145Orientation.signs 32 0x91829142814292819251824121303210219882a686a59142814286918291854121303210219885a682a681a6a1848691a4619651a16581949654925491546154) = box8145_0_gram21_run0 :=
  box8145_0_gram21_run0_eq

def box8145_0_gram21 : Tree 12 := .close 32 0x91829142814292819251824121303210219882a686a59142814286918291854121303210219885a682a681a6a1848691a4619651a16581949654925491546154
private theorem box8145_0_gram21_checked : box8145_0_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram21_run (by decide +kernel)

def box8145_0_gram15 : Tree 12 := .split 4 0x213032102165a152 4 5 (46833301680524) box8145_0_gram16 box8145_0_gram21
private theorem box8145_0_gram15_checked : box8145_0_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram15_run box8145_0_gram15_left_eq box8145_0_gram15_right_eq box8145_0_gram16_checked box8145_0_gram21_checked

def box8145_0_gram11 : Tree 12 := .split 1 0xa265 1 5 (7447051566452) box8145_0_gram12 box8145_0_gram15
private theorem box8145_0_gram11_checked : box8145_0_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram11_run box8145_0_gram11_left_eq box8145_0_gram11_right_eq box8145_0_gram12_checked box8145_0_gram15_checked

def box8145_0_gram7 : Tree 12 := .split 1 0x9154 5 6 (61087044353718) box8145_0_gram8 box8145_0_gram11
private theorem box8145_0_gram7_checked : box8145_0_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram7_run box8145_0_gram7_left_eq box8145_0_gram7_right_eq box8145_0_gram8_checked box8145_0_gram11_checked

private def box8145_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram6_right.bind (run row8145Orientation.signs 5 0xa152a265215454616541))).map Grid.toRows)
private def box8145_0_gram22_run0 : Option (Grid 12) := box8145_0_gram22_run0Rows.map Grid.ofRows
private theorem box8145_0_gram22_run0_eq : (box8145_0_gram6_right.bind (run row8145Orientation.signs 5 0xa152a265215454616541)) = box8145_0_gram22_run0 := by decide +kernel

private theorem box8145_0_gram22_run : box8145_0_gram6_right.bind (run row8145Orientation.signs 5 0xa152a265215454616541) = box8145_0_gram22_run0 :=
  box8145_0_gram22_run0_eq

private def box8145_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram22_run0 0 0 5 6 (54147851689062) false).map Grid.toRows)
private def box8145_0_gram22_left : Option (Grid 12) := box8145_0_gram22_leftRows.map Grid.ofRows
private theorem box8145_0_gram22_left_eq : splitChild? row8145Orientation.signs box8145_0_gram22_run0 0 0 5 6 (54147851689062) false = box8145_0_gram22_left := by decide +kernel

private def box8145_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram22_run0 0 0 5 6 (54147851689062) true).map Grid.toRows)
private def box8145_0_gram22_right : Option (Grid 12) := box8145_0_gram22_rightRows.map Grid.ofRows
private theorem box8145_0_gram22_right_eq : splitChild? row8145Orientation.signs box8145_0_gram22_run0 0 0 5 6 (54147851689062) true = box8145_0_gram22_right := by decide +kernel

private def box8145_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram22_left.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_0_gram23_run0 : Option (Grid 12) := box8145_0_gram23_run0Rows.map Grid.ofRows
private theorem box8145_0_gram23_run0_eq : (box8145_0_gram22_left.bind (run row8145Orientation.signs 1 0xa265)) = box8145_0_gram23_run0 := by decide +kernel

private theorem box8145_0_gram23_run : box8145_0_gram22_left.bind (run row8145Orientation.signs 1 0xa265) = box8145_0_gram23_run0 :=
  box8145_0_gram23_run0_eq

def box8145_0_gram23 : Tree 12 := .close 1 0xa265
private theorem box8145_0_gram23_checked : box8145_0_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram23_run (by decide +kernel)

private def box8145_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram22_right.bind (run row8145Orientation.signs 27 0x918298429142814282919281925142512130321082a681a621a6a18491542154a4528691a46154619651a16581945164915461545461))).map Grid.toRows)
private def box8145_0_gram24_run0 : Option (Grid 12) := box8145_0_gram24_run0Rows.map Grid.ofRows
private theorem box8145_0_gram24_run0_eq : (box8145_0_gram22_right.bind (run row8145Orientation.signs 27 0x918298429142814282919281925142512130321082a681a621a6a18491542154a4528691a46154619651a16581945164915461545461)) = box8145_0_gram24_run0 := by decide +kernel

private theorem box8145_0_gram24_run : box8145_0_gram22_right.bind (run row8145Orientation.signs 27 0x918298429142814282919281925142512130321082a681a621a6a18491542154a4528691a46154619651a16581945164915461545461) = box8145_0_gram24_run0 :=
  box8145_0_gram24_run0_eq

def box8145_0_gram24 : Tree 12 := .close 27 0x918298429142814282919281925142512130321082a681a621a6a18491542154a4528691a46154619651a16581945164915461545461
private theorem box8145_0_gram24_checked : box8145_0_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram24_run (by decide +kernel)

def box8145_0_gram22 : Tree 12 := .split 5 0xa152a265215454616541 5 6 (54147851689062) box8145_0_gram23 box8145_0_gram24
private theorem box8145_0_gram22_checked : box8145_0_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram22_run box8145_0_gram22_left_eq box8145_0_gram22_right_eq box8145_0_gram23_checked box8145_0_gram24_checked

def box8145_0_gram6 : Tree 12 := .split 0 0x0 4 5 (80056725287139) box8145_0_gram7 box8145_0_gram22
private theorem box8145_0_gram6_checked : box8145_0_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram6_run box8145_0_gram6_left_eq box8145_0_gram6_right_eq box8145_0_gram7_checked box8145_0_gram22_checked

def box8145_0_gram2 : Tree 12 := .split 0 0x0 1 5 (-31895001929346) box8145_0_gram3 box8145_0_gram6
private theorem box8145_0_gram2_checked : box8145_0_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram2_run box8145_0_gram2_left_eq box8145_0_gram2_right_eq box8145_0_gram3_checked box8145_0_gram6_checked

private def box8145_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram1_right.bind (run row8145Orientation.signs 4 0xa195916496515164))).map Grid.toRows)
private def box8145_0_gram25_run0 : Option (Grid 12) := box8145_0_gram25_run0Rows.map Grid.ofRows
private theorem box8145_0_gram25_run0_eq : (box8145_0_gram1_right.bind (run row8145Orientation.signs 4 0xa195916496515164)) = box8145_0_gram25_run0 := by decide +kernel

private theorem box8145_0_gram25_run : box8145_0_gram1_right.bind (run row8145Orientation.signs 4 0xa195916496515164) = box8145_0_gram25_run0 :=
  box8145_0_gram25_run0_eq

private def box8145_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram25_run0 0 0 1 5 (7119888789626) false).map Grid.toRows)
private def box8145_0_gram25_left : Option (Grid 12) := box8145_0_gram25_leftRows.map Grid.ofRows
private theorem box8145_0_gram25_left_eq : splitChild? row8145Orientation.signs box8145_0_gram25_run0 0 0 1 5 (7119888789626) false = box8145_0_gram25_left := by decide +kernel

private def box8145_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram25_run0 0 0 1 5 (7119888789626) true).map Grid.toRows)
private def box8145_0_gram25_right : Option (Grid 12) := box8145_0_gram25_rightRows.map Grid.ofRows
private theorem box8145_0_gram25_right_eq : splitChild? row8145Orientation.signs box8145_0_gram25_run0 0 0 1 5 (7119888789626) true = box8145_0_gram25_right := by decide +kernel

private def box8145_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram25_left.bind (run row8145Orientation.signs 10 0xa184a4618196a165965486549154615454616541))).map Grid.toRows)
private def box8145_0_gram26_run0 : Option (Grid 12) := box8145_0_gram26_run0Rows.map Grid.ofRows
private theorem box8145_0_gram26_run0_eq : (box8145_0_gram25_left.bind (run row8145Orientation.signs 10 0xa184a4618196a165965486549154615454616541)) = box8145_0_gram26_run0 := by decide +kernel

private theorem box8145_0_gram26_run : box8145_0_gram25_left.bind (run row8145Orientation.signs 10 0xa184a4618196a165965486549154615454616541) = box8145_0_gram26_run0 :=
  box8145_0_gram26_run0_eq

def box8145_0_gram26 : Tree 12 := .close 10 0xa184a4618196a165965486549154615454616541
private theorem box8145_0_gram26_checked : box8145_0_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram26_run (by decide +kernel)

private def box8145_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram25_right.bind (run row8145Orientation.signs 21 0x213032102165654161522130321021656541213032102165615265412130321061522130321021656541))).map Grid.toRows)
private def box8145_0_gram27_run0 : Option (Grid 12) := box8145_0_gram27_run0Rows.map Grid.ofRows
private theorem box8145_0_gram27_run0_eq : (box8145_0_gram25_right.bind (run row8145Orientation.signs 21 0x213032102165654161522130321021656541213032102165615265412130321061522130321021656541)) = box8145_0_gram27_run0 := by decide +kernel

private theorem box8145_0_gram27_run : box8145_0_gram25_right.bind (run row8145Orientation.signs 21 0x213032102165654161522130321021656541213032102165615265412130321061522130321021656541) = box8145_0_gram27_run0 :=
  box8145_0_gram27_run0_eq

private def box8145_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram27_run0 0 0 5 6 (142562282034905) false).map Grid.toRows)
private def box8145_0_gram27_left : Option (Grid 12) := box8145_0_gram27_leftRows.map Grid.ofRows
private theorem box8145_0_gram27_left_eq : splitChild? row8145Orientation.signs box8145_0_gram27_run0 0 0 5 6 (142562282034905) false = box8145_0_gram27_left := by decide +kernel

private def box8145_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram27_run0 0 0 5 6 (142562282034905) true).map Grid.toRows)
private def box8145_0_gram27_right : Option (Grid 12) := box8145_0_gram27_rightRows.map Grid.ofRows
private theorem box8145_0_gram27_right_eq : splitChild? row8145Orientation.signs box8145_0_gram27_run0 0 0 5 6 (142562282034905) true = box8145_0_gram27_right := by decide +kernel

private def box8145_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram27_left.bind (run row8145Orientation.signs 17 0xa165a184814351628342a4618241652143212130321082a6a265a165216586545461))).map Grid.toRows)
private def box8145_0_gram28_run0 : Option (Grid 12) := box8145_0_gram28_run0Rows.map Grid.ofRows
private theorem box8145_0_gram28_run0_eq : (box8145_0_gram27_left.bind (run row8145Orientation.signs 17 0xa165a184814351628342a4618241652143212130321082a6a265a165216586545461)) = box8145_0_gram28_run0 := by decide +kernel

private theorem box8145_0_gram28_run : box8145_0_gram27_left.bind (run row8145Orientation.signs 17 0xa165a184814351628342a4618241652143212130321082a6a265a165216586545461) = box8145_0_gram28_run0 :=
  box8145_0_gram28_run0_eq

def box8145_0_gram28 : Tree 12 := .close 17 0xa165a184814351628342a4618241652143212130321082a6a265a165216586545461
private theorem box8145_0_gram28_checked : box8145_0_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram28_run (by decide +kernel)

private def box8145_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram27_right.bind (run row8145Orientation.signs 4 0x5164516221303210))).map Grid.toRows)
private def box8145_0_gram29_run0 : Option (Grid 12) := box8145_0_gram29_run0Rows.map Grid.ofRows
private theorem box8145_0_gram29_run0_eq : (box8145_0_gram27_right.bind (run row8145Orientation.signs 4 0x5164516221303210)) = box8145_0_gram29_run0 := by decide +kernel

private theorem box8145_0_gram29_run : box8145_0_gram27_right.bind (run row8145Orientation.signs 4 0x5164516221303210) = box8145_0_gram29_run0 :=
  box8145_0_gram29_run0_eq

def box8145_0_gram29 : Tree 12 := .close 4 0x5164516221303210
private theorem box8145_0_gram29_checked : box8145_0_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram29_run (by decide +kernel)

def box8145_0_gram27 : Tree 12 := .split 21 0x213032102165654161522130321021656541213032102165615265412130321061522130321021656541 5 6 (142562282034905) box8145_0_gram28 box8145_0_gram29
private theorem box8145_0_gram27_checked : box8145_0_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram27_run box8145_0_gram27_left_eq box8145_0_gram27_right_eq box8145_0_gram28_checked box8145_0_gram29_checked

def box8145_0_gram25 : Tree 12 := .split 4 0xa195916496515164 1 5 (7119888789626) box8145_0_gram26 box8145_0_gram27
private theorem box8145_0_gram25_checked : box8145_0_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram25_run box8145_0_gram25_left_eq box8145_0_gram25_right_eq box8145_0_gram26_checked box8145_0_gram27_checked

def box8145_0_gram1 : Tree 12 := .split 0 0x0 5 6 (108564210633527) box8145_0_gram2 box8145_0_gram25
theorem box8145_0_gram1_checked : box8145_0_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram1_run box8145_0_gram1_left_eq box8145_0_gram1_right_eq box8145_0_gram2_checked box8145_0_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
