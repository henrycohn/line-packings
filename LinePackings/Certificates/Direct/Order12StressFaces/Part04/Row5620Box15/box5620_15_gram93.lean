module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_15_gram93_run : box5620_15_gram92_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram92_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram92_left

private def box5620_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram92_left 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5620_15_gram93_left : Option (Grid 12) := box5620_15_gram93_leftRows.map Grid.ofRows
private theorem box5620_15_gram93_left_eq : splitChild? row5620Orientation.signs box5620_15_gram92_left 0 0 3 9 (-150257105227325) false = box5620_15_gram93_left := by decide +kernel

private def box5620_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram92_left 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5620_15_gram93_right : Option (Grid 12) := box5620_15_gram93_rightRows.map Grid.ofRows
private theorem box5620_15_gram93_right_eq : splitChild? row5620Orientation.signs box5620_15_gram92_left 0 0 3 9 (-150257105227325) true = box5620_15_gram93_right := by decide +kernel

private def box5620_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram93_left.bind (run row5620Orientation.signs 5 0x71632190769390639031))).map Grid.toRows)
private def box5620_15_gram94_run0 : Option (Grid 12) := box5620_15_gram94_run0Rows.map Grid.ofRows
private theorem box5620_15_gram94_run0_eq : (box5620_15_gram93_left.bind (run row5620Orientation.signs 5 0x71632190769390639031)) = box5620_15_gram94_run0 := by decide +kernel

private theorem box5620_15_gram94_run : box5620_15_gram93_left.bind (run row5620Orientation.signs 5 0x71632190769390639031) = box5620_15_gram94_run0 :=
  box5620_15_gram94_run0_eq

private def box5620_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram94_run0 0 0 7 9 (-131026520157511) false).map Grid.toRows)
private def box5620_15_gram94_left : Option (Grid 12) := box5620_15_gram94_leftRows.map Grid.ofRows
private theorem box5620_15_gram94_left_eq : splitChild? row5620Orientation.signs box5620_15_gram94_run0 0 0 7 9 (-131026520157511) false = box5620_15_gram94_left := by decide +kernel

private def box5620_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram94_run0 0 0 7 9 (-131026520157511) true).map Grid.toRows)
private def box5620_15_gram94_right : Option (Grid 12) := box5620_15_gram94_rightRows.map Grid.ofRows
private theorem box5620_15_gram94_right_eq : splitChild? row5620Orientation.signs box5620_15_gram94_run0 0 0 7 9 (-131026520157511) true = box5620_15_gram94_right := by decide +kernel

private def box5620_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram94_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a291a193a173a063a697a397))).map Grid.toRows)
private def box5620_15_gram95_run0 : Option (Grid 12) := box5620_15_gram95_run0Rows.map Grid.ofRows
private theorem box5620_15_gram95_run0_eq : (box5620_15_gram94_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a291a193a173a063a697a397)) = box5620_15_gram95_run0 := by decide +kernel

private def box5620_15_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram95_run0.bind (run row5620Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5620_15_gram95_run8 : Option (Grid 12) := box5620_15_gram95_run8Rows.map Grid.ofRows
private theorem box5620_15_gram95_run8_eq : (box5620_15_gram95_run0.bind (run row5620Orientation.signs 2 0xa29595a2)) = box5620_15_gram95_run8 := by decide +kernel

private theorem box5620_15_gram95_run : box5620_15_gram94_left.bind (run row5620Orientation.signs 10 0xa29595a2a29595a2a291a193a173a063a697a397) = box5620_15_gram95_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0xa29595a2a29595a2a291a193a173a063a697a397 box5620_15_gram95_run0_eq (box5620_15_gram95_run8_eq)

private def box5620_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram95_run8 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram95_left : Option (Grid 12) := box5620_15_gram95_leftRows.map Grid.ofRows
private theorem box5620_15_gram95_left_eq : splitChild? row5620Orientation.signs box5620_15_gram95_run8 0 0 1 9 (39845520158825) false = box5620_15_gram95_left := by decide +kernel

private def box5620_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram95_run8 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram95_right : Option (Grid 12) := box5620_15_gram95_rightRows.map Grid.ofRows
private theorem box5620_15_gram95_right_eq : splitChild? row5620Orientation.signs box5620_15_gram95_run8 0 0 1 9 (39845520158825) true = box5620_15_gram95_right := by decide +kernel

private def box5620_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram95_left.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a291926175902190a29595a250a2a2919261904140312190a29595a24391a291926190312190))).map Grid.toRows)
private def box5620_15_gram96_run0 : Option (Grid 12) := box5620_15_gram96_run0Rows.map Grid.ofRows
private theorem box5620_15_gram96_run0_eq : (box5620_15_gram95_left.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a291926175902190a29595a250a2a2919261904140312190a29595a24391a291926190312190)) = box5620_15_gram96_run0 := by decide +kernel

private def box5620_15_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram96_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a291926175902190a29595a250a2a291926190414031))).map Grid.toRows)
private def box5620_15_gram96_run8 : Option (Grid 12) := box5620_15_gram96_run8Rows.map Grid.ofRows
private theorem box5620_15_gram96_run8_eq : (box5620_15_gram96_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a291926175902190a29595a250a2a291926190414031)) = box5620_15_gram96_run8 := by decide +kernel

private def box5620_15_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram96_run8.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a29192617590))).map Grid.toRows)
private def box5620_15_gram96_run16 : Option (Grid 12) := box5620_15_gram96_run16Rows.map Grid.ofRows
private theorem box5620_15_gram96_run16_eq : (box5620_15_gram96_run8.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a29192617590)) = box5620_15_gram96_run16 := by decide +kernel

private def box5620_15_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram96_run16.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a271927590))).map Grid.toRows)
private def box5620_15_gram96_run24 : Option (Grid 12) := box5620_15_gram96_run24Rows.map Grid.ofRows
private theorem box5620_15_gram96_run24_eq : (box5620_15_gram96_run16.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a271927590)) = box5620_15_gram96_run24 := by decide +kernel

private def box5620_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram96_run24.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a291))).map Grid.toRows)
private def box5620_15_gram96_run32 : Option (Grid 12) := box5620_15_gram96_run32Rows.map Grid.ofRows
private theorem box5620_15_gram96_run32_eq : (box5620_15_gram96_run24.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a291)) = box5620_15_gram96_run32 := by decide +kernel

private def box5620_15_gram96_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram96_run32.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a2919261759021303297))).map Grid.toRows)
private def box5620_15_gram96_run40 : Option (Grid 12) := box5620_15_gram96_run40Rows.map Grid.ofRows
private theorem box5620_15_gram96_run40_eq : (box5620_15_gram96_run32.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a2919261759021303297)) = box5620_15_gram96_run40 := by decide +kernel

private def box5620_15_gram96_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram96_run40.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a29192617590213032103297))).map Grid.toRows)
private def box5620_15_gram96_run48 : Option (Grid 12) := box5620_15_gram96_run48Rows.map Grid.ofRows
private theorem box5620_15_gram96_run48_eq : (box5620_15_gram96_run40.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a29192617590213032103297)) = box5620_15_gram96_run48 := by decide +kernel

private def box5620_15_gram96_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram96_run48.bind (run row5620Orientation.signs 4 0x3120329772a5a295))).map Grid.toRows)
private def box5620_15_gram96_run56 : Option (Grid 12) := box5620_15_gram96_run56Rows.map Grid.ofRows
private theorem box5620_15_gram96_run56_eq : (box5620_15_gram96_run48.bind (run row5620Orientation.signs 4 0x3120329772a5a295)) = box5620_15_gram96_run56 := by decide +kernel

private theorem box5620_15_gram96_run : box5620_15_gram95_left.bind (run row5620Orientation.signs 60 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a291926175902190a29595a250a2a2919261904140312190a29595a24391a291926190312190) = box5620_15_gram96_run56 :=
  run_from_eq row5620Orientation.signs 8 52 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a291926175902190a29595a250a2a2919261904140312190a29595a24391a291926190312190 box5620_15_gram96_run0_eq (run_from_eq row5620Orientation.signs 8 44 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a291926175902190a29595a250a2a291926190414031 box5620_15_gram96_run8_eq (run_from_eq row5620Orientation.signs 8 36 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a29192617590 box5620_15_gram96_run16_eq (run_from_eq row5620Orientation.signs 8 28 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a271927590 box5620_15_gram96_run24_eq (run_from_eq row5620Orientation.signs 8 20 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a291 box5620_15_gram96_run32_eq (run_from_eq row5620Orientation.signs 8 12 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a2919261759021303297 box5620_15_gram96_run40_eq (run_from_eq row5620Orientation.signs 8 4 0x3120329772a5a295729395a2a29192617590213032103297 box5620_15_gram96_run48_eq (box5620_15_gram96_run56_eq)))))))

def box5620_15_gram96 : Tree 12 := .close 60 0x3120329772a5a295729395a2a2919261759021303210329772a595a250a2a291926175902130329772a5a2957293a17395a250a27192a2917590321072a5a17395a250a27192759072a5a295729395a250a2a291926175902190a29595a250a2a2919261904140312190a29595a24391a291926190312190
private theorem box5620_15_gram96_checked : box5620_15_gram96.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram96_run (by decide +kernel)

private def box5620_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram95_right.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2a29192612190a29595a2a29192613261219051a9a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_15_gram97_run0 : Option (Grid 12) := box5620_15_gram97_run0Rows.map Grid.ofRows
private theorem box5620_15_gram97_run0_eq : (box5620_15_gram95_right.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2a29192612190a29595a2a29192613261219051a9a295a19395a2a29192619031)) = box5620_15_gram97_run0 := by decide +kernel

private def box5620_15_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram97_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2a29192612190a29595a2a29192613261))).map Grid.toRows)
private def box5620_15_gram97_run8 : Option (Grid 12) := box5620_15_gram97_run8Rows.map Grid.ofRows
private theorem box5620_15_gram97_run8_eq : (box5620_15_gram97_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2a29192612190a29595a2a29192613261)) = box5620_15_gram97_run8 := by decide +kernel

private def box5620_15_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram97_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2))).map Grid.toRows)
private def box5620_15_gram97_run16 : Option (Grid 12) := box5620_15_gram97_run16Rows.map Grid.ofRows
private theorem box5620_15_gram97_run16_eq : (box5620_15_gram97_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2)) = box5620_15_gram97_run16 := by decide +kernel

private def box5620_15_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram97_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a2))).map Grid.toRows)
private def box5620_15_gram97_run24 : Option (Grid 12) := box5620_15_gram97_run24Rows.map Grid.ofRows
private theorem box5620_15_gram97_run24_eq : (box5620_15_gram97_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a2)) = box5620_15_gram97_run24 := by decide +kernel

private def box5620_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram97_run24.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291))).map Grid.toRows)
private def box5620_15_gram97_run32 : Option (Grid 12) := box5620_15_gram97_run32Rows.map Grid.ofRows
private theorem box5620_15_gram97_run32_eq : (box5620_15_gram97_run24.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291)) = box5620_15_gram97_run32 := by decide +kernel

private def box5620_15_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram97_run32.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a291926175902130))).map Grid.toRows)
private def box5620_15_gram97_run40 : Option (Grid 12) := box5620_15_gram97_run40Rows.map Grid.ofRows
private theorem box5620_15_gram97_run40_eq : (box5620_15_gram97_run32.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a291926175902130)) = box5620_15_gram97_run40 := by decide +kernel

private def box5620_15_gram97_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram97_run40.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293))).map Grid.toRows)
private def box5620_15_gram97_run48 : Option (Grid 12) := box5620_15_gram97_run48Rows.map Grid.ofRows
private theorem box5620_15_gram97_run48_eq : (box5620_15_gram97_run40.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293)) = box5620_15_gram97_run48 := by decide +kernel

private def box5620_15_gram97_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram97_run48.bind (run row5620Orientation.signs 7 0x72a992a5a295729395a2a2919261))).map Grid.toRows)
private def box5620_15_gram97_run56 : Option (Grid 12) := box5620_15_gram97_run56Rows.map Grid.ofRows
private theorem box5620_15_gram97_run56_eq : (box5620_15_gram97_run48.bind (run row5620Orientation.signs 7 0x72a992a5a295729395a2a2919261)) = box5620_15_gram97_run56 := by decide +kernel

private theorem box5620_15_gram97_run : box5620_15_gram95_right.bind (run row5620Orientation.signs 63 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2a29192612190a29595a2a29192613261219051a9a295a19395a2a29192619031) = box5620_15_gram97_run56 :=
  run_from_eq row5620Orientation.signs 8 55 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2a29192612190a29595a2a29192613261219051a9a295a19395a2a29192619031 box5620_15_gram97_run0_eq (run_from_eq row5620Orientation.signs 8 47 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2a29192612190a29595a2a29192613261 box5620_15_gram97_run8_eq (run_from_eq row5620Orientation.signs 8 39 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2 box5620_15_gram97_run16_eq (run_from_eq row5620Orientation.signs 8 31 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a2 box5620_15_gram97_run24_eq (run_from_eq row5620Orientation.signs 8 23 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291 box5620_15_gram97_run32_eq (run_from_eq row5620Orientation.signs 8 15 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a291926175902130 box5620_15_gram97_run40_eq (run_from_eq row5620Orientation.signs 8 7 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293 box5620_15_gram97_run48_eq (box5620_15_gram97_run56_eq)))))))

def box5620_15_gram97 : Tree 12 := .close 63 0x72a992a5a295729395a2a29192619521213051203210329772a5a2957293a17395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130329772a5a295729395a250a2a291759021903210a29595a250a2a29192612190a29595a2a29192613261219051a9a295a19395a2a29192619031
private theorem box5620_15_gram97_checked : box5620_15_gram97.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram97_run (by decide +kernel)

def box5620_15_gram95 : Tree 12 := .split 10 0xa29595a2a29595a2a291a193a173a063a697a397 1 9 (39845520158825) box5620_15_gram96 box5620_15_gram97
private theorem box5620_15_gram95_checked : box5620_15_gram95.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram95_run box5620_15_gram95_left_eq box5620_15_gram95_right_eq box5620_15_gram96_checked box5620_15_gram97_checked

private def box5620_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram94_right.bind (run row5620Orientation.signs 6 0xa193a163a063a697a3977693))).map Grid.toRows)
private def box5620_15_gram98_run0 : Option (Grid 12) := box5620_15_gram98_run0Rows.map Grid.ofRows
private theorem box5620_15_gram98_run0_eq : (box5620_15_gram94_right.bind (run row5620Orientation.signs 6 0xa193a163a063a697a3977693)) = box5620_15_gram98_run0 := by decide +kernel

private theorem box5620_15_gram98_run : box5620_15_gram94_right.bind (run row5620Orientation.signs 6 0xa193a163a063a697a3977693) = box5620_15_gram98_run0 :=
  box5620_15_gram98_run0_eq

private def box5620_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram98_run0 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram98_left : Option (Grid 12) := box5620_15_gram98_leftRows.map Grid.ofRows
private theorem box5620_15_gram98_left_eq : splitChild? row5620Orientation.signs box5620_15_gram98_run0 0 0 1 9 (39845520158825) false = box5620_15_gram98_left := by decide +kernel

private def box5620_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram98_run0 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram98_right : Option (Grid 12) := box5620_15_gram98_rightRows.map Grid.ofRows
private theorem box5620_15_gram98_right_eq : splitChild? row5620Orientation.signs box5620_15_gram98_run0 0 0 1 9 (39845520158825) true = box5620_15_gram98_right := by decide +kernel

private def box5620_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram98_left.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a29192612190a29595a2a29192613261904140312190a29595a24391a291926190312190))).map Grid.toRows)
private def box5620_15_gram99_run0 : Option (Grid 12) := box5620_15_gram99_run0Rows.map Grid.ofRows
private theorem box5620_15_gram99_run0_eq : (box5620_15_gram98_left.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a29192612190a29595a2a29192613261904140312190a29595a24391a291926190312190)) = box5620_15_gram99_run0 := by decide +kernel

private def box5620_15_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram99_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a29192612190a29595a2a2919261326190414031))).map Grid.toRows)
private def box5620_15_gram99_run8 : Option (Grid 12) := box5620_15_gram99_run8Rows.map Grid.ofRows
private theorem box5620_15_gram99_run8_eq : (box5620_15_gram99_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a29192612190a29595a2a2919261326190414031)) = box5620_15_gram99_run8 := by decide +kernel

private def box5620_15_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram99_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a2919261))).map Grid.toRows)
private def box5620_15_gram99_run16 : Option (Grid 12) := box5620_15_gram99_run16Rows.map Grid.ofRows
private theorem box5620_15_gram99_run16_eq : (box5620_15_gram99_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a2919261)) = box5620_15_gram99_run16 := by decide +kernel

private def box5620_15_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram99_run16.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5))).map Grid.toRows)
private def box5620_15_gram99_run24 : Option (Grid 12) := box5620_15_gram99_run24Rows.map Grid.ofRows
private theorem box5620_15_gram99_run24_eq : (box5620_15_gram99_run16.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5)) = box5620_15_gram99_run24 := by decide +kernel

private def box5620_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram99_run24.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295))).map Grid.toRows)
private def box5620_15_gram99_run32 : Option (Grid 12) := box5620_15_gram99_run32Rows.map Grid.ofRows
private theorem box5620_15_gram99_run32_eq : (box5620_15_gram99_run24.bind (run row5620Orientation.signs 8 0x713221303210329772a57192759021303210a297329772a5a295)) = box5620_15_gram99_run32 := by decide +kernel

private def box5620_15_gram99_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram99_run32.bind (run row5620Orientation.signs 5 0x713221303210329772a5))).map Grid.toRows)
private def box5620_15_gram99_run40 : Option (Grid 12) := box5620_15_gram99_run40Rows.map Grid.ofRows
private theorem box5620_15_gram99_run40_eq : (box5620_15_gram99_run32.bind (run row5620Orientation.signs 5 0x713221303210329772a5)) = box5620_15_gram99_run40 := by decide +kernel

private theorem box5620_15_gram99_run : box5620_15_gram98_left.bind (run row5620Orientation.signs 45 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a29192612190a29595a2a29192613261904140312190a29595a24391a291926190312190) = box5620_15_gram99_run40 :=
  run_from_eq row5620Orientation.signs 8 37 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a29192612190a29595a2a29192613261904140312190a29595a24391a291926190312190 box5620_15_gram99_run0_eq (run_from_eq row5620Orientation.signs 8 29 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a29192612190a29595a2a2919261326190414031 box5620_15_gram99_run8_eq (run_from_eq row5620Orientation.signs 8 21 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a2919261 box5620_15_gram99_run16_eq (run_from_eq row5620Orientation.signs 8 13 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5 box5620_15_gram99_run24_eq (run_from_eq row5620Orientation.signs 8 5 0x713221303210329772a57192759021303210a297329772a5a295 box5620_15_gram99_run32_eq (box5620_15_gram99_run40_eq)))))

def box5620_15_gram99 : Tree 12 := .close 45 0x713221303210329772a57192759021303210a297329772a5a295729395a250a292612130a297329772a5a29572937590321095a250a2a29192612190a29595a2a29192613261904140312190a29595a24391a291926190312190
private theorem box5620_15_gram99_checked : box5620_15_gram99.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram99_run (by decide +kernel)

private def box5620_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram98_right.bind (run row5620Orientation.signs 8 0x713221303210329772a5a29595a27192a291926175902130329772a5a295729395a250a275903210a29595a250a2a29192612190a295a19395a2a2919031))).map Grid.toRows)
private def box5620_15_gram100_run0 : Option (Grid 12) := box5620_15_gram100_run0Rows.map Grid.ofRows
private theorem box5620_15_gram100_run0_eq : (box5620_15_gram98_right.bind (run row5620Orientation.signs 8 0x713221303210329772a5a29595a27192a291926175902130329772a5a295729395a250a275903210a29595a250a2a29192612190a295a19395a2a2919031)) = box5620_15_gram100_run0 := by decide +kernel

private def box5620_15_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram100_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a5a29595a27192a291926175902130329772a5a295729395a250a275903210a29595a250a2))).map Grid.toRows)
private def box5620_15_gram100_run8 : Option (Grid 12) := box5620_15_gram100_run8Rows.map Grid.ofRows
private theorem box5620_15_gram100_run8_eq : (box5620_15_gram100_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a5a29595a27192a291926175902130329772a5a295729395a250a275903210a29595a250a2)) = box5620_15_gram100_run8 := by decide +kernel

private def box5620_15_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram100_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a5a29595a27192a291926175902130329772a5a295))).map Grid.toRows)
private def box5620_15_gram100_run16 : Option (Grid 12) := box5620_15_gram100_run16Rows.map Grid.ofRows
private theorem box5620_15_gram100_run16_eq : (box5620_15_gram100_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a5a29595a27192a291926175902130329772a5a295)) = box5620_15_gram100_run16 := by decide +kernel

private def box5620_15_gram100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram100_run16.bind (run row5620Orientation.signs 7 0x713221303210329772a5a29595a2))).map Grid.toRows)
private def box5620_15_gram100_run24 : Option (Grid 12) := box5620_15_gram100_run24Rows.map Grid.ofRows
private theorem box5620_15_gram100_run24_eq : (box5620_15_gram100_run16.bind (run row5620Orientation.signs 7 0x713221303210329772a5a29595a2)) = box5620_15_gram100_run24 := by decide +kernel

private theorem box5620_15_gram100_run : box5620_15_gram98_right.bind (run row5620Orientation.signs 31 0x713221303210329772a5a29595a27192a291926175902130329772a5a295729395a250a275903210a29595a250a2a29192612190a295a19395a2a2919031) = box5620_15_gram100_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x713221303210329772a5a29595a27192a291926175902130329772a5a295729395a250a275903210a29595a250a2a29192612190a295a19395a2a2919031 box5620_15_gram100_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x713221303210329772a5a29595a27192a291926175902130329772a5a295729395a250a275903210a29595a250a2 box5620_15_gram100_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x713221303210329772a5a29595a27192a291926175902130329772a5a295 box5620_15_gram100_run16_eq (box5620_15_gram100_run24_eq)))

def box5620_15_gram100 : Tree 12 := .close 31 0x713221303210329772a5a29595a27192a291926175902130329772a5a295729395a250a275903210a29595a250a2a29192612190a295a19395a2a2919031
private theorem box5620_15_gram100_checked : box5620_15_gram100.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram100_run (by decide +kernel)

def box5620_15_gram98 : Tree 12 := .split 6 0xa193a163a063a697a3977693 1 9 (39845520158825) box5620_15_gram99 box5620_15_gram100
private theorem box5620_15_gram98_checked : box5620_15_gram98.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram98_run box5620_15_gram98_left_eq box5620_15_gram98_right_eq box5620_15_gram99_checked box5620_15_gram100_checked

def box5620_15_gram94 : Tree 12 := .split 5 0x71632190769390639031 7 9 (-131026520157511) box5620_15_gram95 box5620_15_gram98
private theorem box5620_15_gram94_checked : box5620_15_gram94.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram94_run box5620_15_gram94_left_eq box5620_15_gram94_right_eq box5620_15_gram95_checked box5620_15_gram98_checked

private def box5620_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram93_right.bind (run row5620Orientation.signs 3 0x3296a193a397))).map Grid.toRows)
private def box5620_15_gram101_run0 : Option (Grid 12) := box5620_15_gram101_run0Rows.map Grid.ofRows
private theorem box5620_15_gram101_run0_eq : (box5620_15_gram93_right.bind (run row5620Orientation.signs 3 0x3296a193a397)) = box5620_15_gram101_run0 := by decide +kernel

private theorem box5620_15_gram101_run : box5620_15_gram93_right.bind (run row5620Orientation.signs 3 0x3296a193a397) = box5620_15_gram101_run0 :=
  box5620_15_gram101_run0_eq

private def box5620_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram101_run0 0 0 7 9 (-131026520157511) false).map Grid.toRows)
private def box5620_15_gram101_left : Option (Grid 12) := box5620_15_gram101_leftRows.map Grid.ofRows
private theorem box5620_15_gram101_left_eq : splitChild? row5620Orientation.signs box5620_15_gram101_run0 0 0 7 9 (-131026520157511) false = box5620_15_gram101_left := by decide +kernel

private def box5620_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram101_run0 0 0 7 9 (-131026520157511) true).map Grid.toRows)
private def box5620_15_gram101_right : Option (Grid 12) := box5620_15_gram101_rightRows.map Grid.ofRows
private theorem box5620_15_gram101_right_eq : splitChild? row5620Orientation.signs box5620_15_gram101_run0 0 0 7 9 (-131026520157511) true = box5620_15_gram101_right := by decide +kernel

private def box5620_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram101_left.bind (run row5620Orientation.signs 8 0x3210a163a0639063a697a3973296769392612130))).map Grid.toRows)
private def box5620_15_gram102_run0 : Option (Grid 12) := box5620_15_gram102_run0Rows.map Grid.ofRows
private theorem box5620_15_gram102_run0_eq : (box5620_15_gram101_left.bind (run row5620Orientation.signs 8 0x3210a163a0639063a697a3973296769392612130)) = box5620_15_gram102_run0 := by decide +kernel

private def box5620_15_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram102_run0.bind (run row5620Orientation.signs 2 0x3210a163))).map Grid.toRows)
private def box5620_15_gram102_run8 : Option (Grid 12) := box5620_15_gram102_run8Rows.map Grid.ofRows
private theorem box5620_15_gram102_run8_eq : (box5620_15_gram102_run0.bind (run row5620Orientation.signs 2 0x3210a163)) = box5620_15_gram102_run8 := by decide +kernel

private theorem box5620_15_gram102_run : box5620_15_gram101_left.bind (run row5620Orientation.signs 10 0x3210a163a0639063a697a3973296769392612130) = box5620_15_gram102_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x3210a163a0639063a697a3973296769392612130 box5620_15_gram102_run0_eq (box5620_15_gram102_run8_eq)

private def box5620_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram102_run8 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram102_left : Option (Grid 12) := box5620_15_gram102_leftRows.map Grid.ofRows
private theorem box5620_15_gram102_left_eq : splitChild? row5620Orientation.signs box5620_15_gram102_run8 0 0 1 9 (39845520158825) false = box5620_15_gram102_left := by decide +kernel

private def box5620_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram102_run8 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram102_right : Option (Grid 12) := box5620_15_gram102_rightRows.map Grid.ofRows
private theorem box5620_15_gram102_right_eq : splitChild? row5620Orientation.signs box5620_15_gram102_run8 0 0 1 9 (39845520158825) true = box5620_15_gram102_right := by decide +kernel

private def box5620_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram102_left.bind (run row5620Orientation.signs 8 0x92a5a2919521a19021305120921051a95062a1326032329192619031))).map Grid.toRows)
private def box5620_15_gram103_run0 : Option (Grid 12) := box5620_15_gram103_run0Rows.map Grid.ofRows
private theorem box5620_15_gram103_run0_eq : (box5620_15_gram102_left.bind (run row5620Orientation.signs 8 0x92a5a2919521a19021305120921051a95062a1326032329192619031)) = box5620_15_gram103_run0 := by decide +kernel

private def box5620_15_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram103_run0.bind (run row5620Orientation.signs 6 0x92a5a2919521a19021305120))).map Grid.toRows)
private def box5620_15_gram103_run8 : Option (Grid 12) := box5620_15_gram103_run8Rows.map Grid.ofRows
private theorem box5620_15_gram103_run8_eq : (box5620_15_gram103_run0.bind (run row5620Orientation.signs 6 0x92a5a2919521a19021305120)) = box5620_15_gram103_run8 := by decide +kernel

private theorem box5620_15_gram103_run : box5620_15_gram102_left.bind (run row5620Orientation.signs 14 0x92a5a2919521a19021305120921051a95062a1326032329192619031) = box5620_15_gram103_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x92a5a2919521a19021305120921051a95062a1326032329192619031 box5620_15_gram103_run0_eq (box5620_15_gram103_run8_eq)

def box5620_15_gram103 : Tree 12 := .close 14 0x92a5a2919521a19021305120921051a95062a1326032329192619031
private theorem box5620_15_gram103_checked : box5620_15_gram103.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram102_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram103_run (by decide +kernel)

private def box5620_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram102_right.bind (run row5620Orientation.signs 8 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a29595a2a132a2919261213032103296a132a2919261213032103296a13292612130))).map Grid.toRows)
private def box5620_15_gram104_run0 : Option (Grid 12) := box5620_15_gram104_run0Rows.map Grid.ofRows
private theorem box5620_15_gram104_run0_eq : (box5620_15_gram102_right.bind (run row5620Orientation.signs 8 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a29595a2a132a2919261213032103296a132a2919261213032103296a13292612130)) = box5620_15_gram104_run0 := by decide +kernel

private def box5620_15_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram104_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a29595a2a132a2919261213032103296a132))).map Grid.toRows)
private def box5620_15_gram104_run8 : Option (Grid 12) := box5620_15_gram104_run8Rows.map Grid.ofRows
private theorem box5620_15_gram104_run8_eq : (box5620_15_gram104_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a29595a2a132a2919261213032103296a132)) = box5620_15_gram104_run8 := by decide +kernel

private def box5620_15_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram104_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a295))).map Grid.toRows)
private def box5620_15_gram104_run16 : Option (Grid 12) := box5620_15_gram104_run16Rows.map Grid.ofRows
private theorem box5620_15_gram104_run16_eq : (box5620_15_gram104_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a295)) = box5620_15_gram104_run16 := by decide +kernel

private def box5620_15_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram104_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a291213032103296a29595a2))).map Grid.toRows)
private def box5620_15_gram104_run24 : Option (Grid 12) := box5620_15_gram104_run24Rows.map Grid.ofRows
private theorem box5620_15_gram104_run24_eq : (box5620_15_gram104_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a291213032103296a29595a2)) = box5620_15_gram104_run24 := by decide +kernel

private def box5620_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram104_run24.bind (run row5620Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5620_15_gram104_run32 : Option (Grid 12) := box5620_15_gram104_run32Rows.map Grid.ofRows
private theorem box5620_15_gram104_run32_eq : (box5620_15_gram104_run24.bind (run row5620Orientation.signs 1 0xa295)) = box5620_15_gram104_run32 := by decide +kernel

private theorem box5620_15_gram104_run : box5620_15_gram102_right.bind (run row5620Orientation.signs 33 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a29595a2a132a2919261213032103296a132a2919261213032103296a13292612130) = box5620_15_gram104_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a29595a2a132a2919261213032103296a132a2919261213032103296a13292612130 box5620_15_gram104_run0_eq (run_from_eq row5620Orientation.signs 8 17 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a29595a2a132a2919261213032103296a132 box5620_15_gram104_run8_eq (run_from_eq row5620Orientation.signs 8 9 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a295 box5620_15_gram104_run16_eq (run_from_eq row5620Orientation.signs 8 1 0xa29595a2a132a291213032103296a29595a2 box5620_15_gram104_run24_eq (box5620_15_gram104_run32_eq))))

private def box5620_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram104_run32 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram104_left : Option (Grid 12) := box5620_15_gram104_leftRows.map Grid.ofRows
private theorem box5620_15_gram104_left_eq : splitChild? row5620Orientation.signs box5620_15_gram104_run32 0 0 3 9 (-140350146490306) false = box5620_15_gram104_left := by decide +kernel

private def box5620_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram104_run32 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram104_right : Option (Grid 12) := box5620_15_gram104_rightRows.map Grid.ofRows
private theorem box5620_15_gram104_right_eq : splitChild? row5620Orientation.signs box5620_15_gram104_run32 0 0 3 9 (-140350146490306) true = box5620_15_gram104_right := by decide +kernel

private def box5620_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram104_left.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132a291a176a295a693716395a2a132a3977693a293729390635062603290313210))).map Grid.toRows)
private def box5620_15_gram105_run0 : Option (Grid 12) := box5620_15_gram105_run0Rows.map Grid.ofRows
private theorem box5620_15_gram105_run0_eq : (box5620_15_gram104_left.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132a291a176a295a693716395a2a132a3977693a293729390635062603290313210)) = box5620_15_gram105_run0 := by decide +kernel

private def box5620_15_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram105_run0.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132a291a176a295a693716395a2a132a397))).map Grid.toRows)
private def box5620_15_gram105_run8 : Option (Grid 12) := box5620_15_gram105_run8Rows.map Grid.ofRows
private theorem box5620_15_gram105_run8_eq : (box5620_15_gram105_run0.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132a291a176a295a693716395a2a132a397)) = box5620_15_gram105_run8 := by decide +kernel

private def box5620_15_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram105_run8.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132))).map Grid.toRows)
private def box5620_15_gram105_run16 : Option (Grid 12) := box5620_15_gram105_run16Rows.map Grid.ofRows
private theorem box5620_15_gram105_run16_eq : (box5620_15_gram105_run8.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132)) = box5620_15_gram105_run16 := by decide +kernel

private def box5620_15_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram105_run16.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a295))).map Grid.toRows)
private def box5620_15_gram105_run24 : Option (Grid 12) := box5620_15_gram105_run24Rows.map Grid.ofRows
private theorem box5620_15_gram105_run24_eq : (box5620_15_gram105_run16.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a295)) = box5620_15_gram105_run24 := by decide +kernel

private def box5620_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram105_run24.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192))).map Grid.toRows)
private def box5620_15_gram105_run32 : Option (Grid 12) := box5620_15_gram105_run32Rows.map Grid.ofRows
private theorem box5620_15_gram105_run32_eq : (box5620_15_gram105_run24.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192)) = box5620_15_gram105_run32 := by decide +kernel

private def box5620_15_gram105_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram105_run32.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9))).map Grid.toRows)
private def box5620_15_gram105_run40 : Option (Grid 12) := box5620_15_gram105_run40Rows.map Grid.ofRows
private theorem box5620_15_gram105_run40_eq : (box5620_15_gram105_run32.bind (run row5620Orientation.signs 8 0x92a5a2919261952121305120321051a9)) = box5620_15_gram105_run40 := by decide +kernel

private theorem box5620_15_gram105_run : box5620_15_gram104_left.bind (run row5620Orientation.signs 48 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132a291a176a295a693716395a2a132a3977693a293729390635062603290313210) = box5620_15_gram105_run40 :=
  run_from_eq row5620Orientation.signs 8 40 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132a291a176a295a693716395a2a132a3977693a293729390635062603290313210 box5620_15_gram105_run0_eq (run_from_eq row5620Orientation.signs 8 32 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132a291a176a295a693716395a2a132a397 box5620_15_gram105_run8_eq (run_from_eq row5620Orientation.signs 8 24 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132 box5620_15_gram105_run16_eq (run_from_eq row5620Orientation.signs 8 16 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a295 box5620_15_gram105_run24_eq (run_from_eq row5620Orientation.signs 8 8 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192 box5620_15_gram105_run32_eq (box5620_15_gram105_run40_eq)))))

def box5620_15_gram105 : Tree 12 := .close 48 0x92a5a2919261952121305120321051a9329772a5a2957293a17395a250a27192a132a291926175902130329772a5a29595a2a132a2917590a295a06395a2a132a291a176a295a693716395a2a132a3977693a293729390635062603290313210
private theorem box5620_15_gram105_checked : box5620_15_gram105.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram105_run (by decide +kernel)

private def box5620_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram104_right.bind (run row5620Orientation.signs 8 0xa192a152a291a190213051209210321051a9a295219395a25062a1326032a291329190313210))).map Grid.toRows)
private def box5620_15_gram106_run0 : Option (Grid 12) := box5620_15_gram106_run0Rows.map Grid.ofRows
private theorem box5620_15_gram106_run0_eq : (box5620_15_gram104_right.bind (run row5620Orientation.signs 8 0xa192a152a291a190213051209210321051a9a295219395a25062a1326032a291329190313210)) = box5620_15_gram106_run0 := by decide +kernel

private def box5620_15_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram106_run0.bind (run row5620Orientation.signs 8 0xa192a152a291a190213051209210321051a9a2952193))).map Grid.toRows)
private def box5620_15_gram106_run8 : Option (Grid 12) := box5620_15_gram106_run8Rows.map Grid.ofRows
private theorem box5620_15_gram106_run8_eq : (box5620_15_gram106_run0.bind (run row5620Orientation.signs 8 0xa192a152a291a190213051209210321051a9a2952193)) = box5620_15_gram106_run8 := by decide +kernel

private def box5620_15_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram106_run8.bind (run row5620Orientation.signs 3 0xa192a152a291))).map Grid.toRows)
private def box5620_15_gram106_run16 : Option (Grid 12) := box5620_15_gram106_run16Rows.map Grid.ofRows
private theorem box5620_15_gram106_run16_eq : (box5620_15_gram106_run8.bind (run row5620Orientation.signs 3 0xa192a152a291)) = box5620_15_gram106_run16 := by decide +kernel

private theorem box5620_15_gram106_run : box5620_15_gram104_right.bind (run row5620Orientation.signs 19 0xa192a152a291a190213051209210321051a9a295219395a25062a1326032a291329190313210) = box5620_15_gram106_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0xa192a152a291a190213051209210321051a9a295219395a25062a1326032a291329190313210 box5620_15_gram106_run0_eq (run_from_eq row5620Orientation.signs 8 3 0xa192a152a291a190213051209210321051a9a2952193 box5620_15_gram106_run8_eq (box5620_15_gram106_run16_eq))

def box5620_15_gram106 : Tree 12 := .close 19 0xa192a152a291a190213051209210321051a9a295219395a25062a1326032a291329190313210
private theorem box5620_15_gram106_checked : box5620_15_gram106.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram106_run (by decide +kernel)

def box5620_15_gram104 : Tree 12 := .split 33 0xa29595a2a132a291213032103296a29595a26592a132a2919261213032103296a29595a2a132a2919261213032103296a132a2919261213032103296a13292612130 3 9 (-140350146490306) box5620_15_gram105 box5620_15_gram106
private theorem box5620_15_gram104_checked : box5620_15_gram104.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram104_run box5620_15_gram104_left_eq box5620_15_gram104_right_eq box5620_15_gram105_checked box5620_15_gram106_checked

def box5620_15_gram102 : Tree 12 := .split 10 0x3210a163a0639063a697a3973296769392612130 1 9 (39845520158825) box5620_15_gram103 box5620_15_gram104
private theorem box5620_15_gram102_checked : box5620_15_gram102.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram101_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram102_run box5620_15_gram102_left_eq box5620_15_gram102_right_eq box5620_15_gram103_checked box5620_15_gram104_checked

private def box5620_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram101_right.bind (run row5620Orientation.signs 8 0xa29595a23210a293a1737163a06321303210a697a397769390632130))).map Grid.toRows)
private def box5620_15_gram107_run0 : Option (Grid 12) := box5620_15_gram107_run0Rows.map Grid.ofRows
private theorem box5620_15_gram107_run0_eq : (box5620_15_gram101_right.bind (run row5620Orientation.signs 8 0xa29595a23210a293a1737163a06321303210a697a397769390632130)) = box5620_15_gram107_run0 := by decide +kernel

private def box5620_15_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram107_run0.bind (run row5620Orientation.signs 6 0xa29595a23210a293a1737163))).map Grid.toRows)
private def box5620_15_gram107_run8 : Option (Grid 12) := box5620_15_gram107_run8Rows.map Grid.ofRows
private theorem box5620_15_gram107_run8_eq : (box5620_15_gram107_run0.bind (run row5620Orientation.signs 6 0xa29595a23210a293a1737163)) = box5620_15_gram107_run8 := by decide +kernel

private theorem box5620_15_gram107_run : box5620_15_gram101_right.bind (run row5620Orientation.signs 14 0xa29595a23210a293a1737163a06321303210a697a397769390632130) = box5620_15_gram107_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0xa29595a23210a293a1737163a06321303210a697a397769390632130 box5620_15_gram107_run0_eq (box5620_15_gram107_run8_eq)

private def box5620_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram107_run8 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram107_left : Option (Grid 12) := box5620_15_gram107_leftRows.map Grid.ofRows
private theorem box5620_15_gram107_left_eq : splitChild? row5620Orientation.signs box5620_15_gram107_run8 0 0 1 9 (39845520158825) false = box5620_15_gram107_left := by decide +kernel

private def box5620_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram107_run8 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram107_right : Option (Grid 12) := box5620_15_gram107_rightRows.map Grid.ofRows
private theorem box5620_15_gram107_right_eq : splitChild? row5620Orientation.signs box5620_15_gram107_run8 0 0 1 9 (39845520158825) true = box5620_15_gram107_right := by decide +kernel

private def box5620_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram107_left.bind (run row5620Orientation.signs 8 0x92a5a2919521a19021305120921051a95062a1326032a291329192619031))).map Grid.toRows)
private def box5620_15_gram108_run0 : Option (Grid 12) := box5620_15_gram108_run0Rows.map Grid.ofRows
private theorem box5620_15_gram108_run0_eq : (box5620_15_gram107_left.bind (run row5620Orientation.signs 8 0x92a5a2919521a19021305120921051a95062a1326032a291329192619031)) = box5620_15_gram108_run0 := by decide +kernel

private def box5620_15_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram108_run0.bind (run row5620Orientation.signs 7 0x92a5a2919521a190213051209210))).map Grid.toRows)
private def box5620_15_gram108_run8 : Option (Grid 12) := box5620_15_gram108_run8Rows.map Grid.ofRows
private theorem box5620_15_gram108_run8_eq : (box5620_15_gram108_run0.bind (run row5620Orientation.signs 7 0x92a5a2919521a190213051209210)) = box5620_15_gram108_run8 := by decide +kernel

private theorem box5620_15_gram108_run : box5620_15_gram107_left.bind (run row5620Orientation.signs 15 0x92a5a2919521a19021305120921051a95062a1326032a291329192619031) = box5620_15_gram108_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x92a5a2919521a19021305120921051a95062a1326032a291329192619031 box5620_15_gram108_run0_eq (box5620_15_gram108_run8_eq)

def box5620_15_gram108 : Tree 12 := .close 15 0x92a5a2919521a19021305120921051a95062a1326032a291329192619031
private theorem box5620_15_gram108_checked : box5620_15_gram108.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram108_run (by decide +kernel)

private def box5620_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram107_right.bind (run row5620Orientation.signs 8 0xa29595a2a29121303210926121303296a13292612130))).map Grid.toRows)
private def box5620_15_gram109_run0 : Option (Grid 12) := box5620_15_gram109_run0Rows.map Grid.ofRows
private theorem box5620_15_gram109_run0_eq : (box5620_15_gram107_right.bind (run row5620Orientation.signs 8 0xa29595a2a29121303210926121303296a13292612130)) = box5620_15_gram109_run0 := by decide +kernel

private def box5620_15_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram109_run0.bind (run row5620Orientation.signs 3 0xa29595a2a291))).map Grid.toRows)
private def box5620_15_gram109_run8 : Option (Grid 12) := box5620_15_gram109_run8Rows.map Grid.ofRows
private theorem box5620_15_gram109_run8_eq : (box5620_15_gram109_run0.bind (run row5620Orientation.signs 3 0xa29595a2a291)) = box5620_15_gram109_run8 := by decide +kernel

private theorem box5620_15_gram109_run : box5620_15_gram107_right.bind (run row5620Orientation.signs 11 0xa29595a2a29121303210926121303296a13292612130) = box5620_15_gram109_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa29595a2a29121303210926121303296a13292612130 box5620_15_gram109_run0_eq (box5620_15_gram109_run8_eq)

private def box5620_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram109_run8 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram109_left : Option (Grid 12) := box5620_15_gram109_leftRows.map Grid.ofRows
private theorem box5620_15_gram109_left_eq : splitChild? row5620Orientation.signs box5620_15_gram109_run8 0 0 3 9 (-140350146490306) false = box5620_15_gram109_left := by decide +kernel

private def box5620_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram109_run8 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram109_right : Option (Grid 12) := box5620_15_gram109_rightRows.map Grid.ofRows
private theorem box5620_15_gram109_right_eq : splitChild? row5620Orientation.signs box5620_15_gram109_run8 0 0 3 9 (-140350146490306) true = box5620_15_gram109_right := by decide +kernel

private def box5620_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram109_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291a295a16395a2a291a397a176a295a6937693a193906395a25062603290313210))).map Grid.toRows)
private def box5620_15_gram110_run0 : Option (Grid 12) := box5620_15_gram110_run0Rows.map Grid.ofRows
private theorem box5620_15_gram110_run0_eq : (box5620_15_gram109_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291a295a16395a2a291a397a176a295a6937693a193906395a25062603290313210)) = box5620_15_gram110_run0 := by decide +kernel

private def box5620_15_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram110_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291a295a16395a2a291a397a176a295a693))).map Grid.toRows)
private def box5620_15_gram110_run8 : Option (Grid 12) := box5620_15_gram110_run8Rows.map Grid.ofRows
private theorem box5620_15_gram110_run8_eq : (box5620_15_gram110_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291a295a16395a2a291a397a176a295a693)) = box5620_15_gram110_run8 := by decide +kernel

private def box5620_15_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram110_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291))).map Grid.toRows)
private def box5620_15_gram110_run16 : Option (Grid 12) := box5620_15_gram110_run16Rows.map Grid.ofRows
private theorem box5620_15_gram110_run16_eq : (box5620_15_gram110_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291)) = box5620_15_gram110_run16 := by decide +kernel

private def box5620_15_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram110_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295))).map Grid.toRows)
private def box5620_15_gram110_run24 : Option (Grid 12) := box5620_15_gram110_run24Rows.map Grid.ofRows
private theorem box5620_15_gram110_run24_eq : (box5620_15_gram110_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295)) = box5620_15_gram110_run24 := by decide +kernel

private def box5620_15_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram110_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a2))).map Grid.toRows)
private def box5620_15_gram110_run32 : Option (Grid 12) := box5620_15_gram110_run32Rows.map Grid.ofRows
private theorem box5620_15_gram110_run32_eq : (box5620_15_gram110_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a29261759021303210a297329772a5a295729395a2)) = box5620_15_gram110_run32 := by decide +kernel

private def box5620_15_gram110_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram110_run32.bind (run row5620Orientation.signs 6 0x72a5a295729395a292617590))).map Grid.toRows)
private def box5620_15_gram110_run40 : Option (Grid 12) := box5620_15_gram110_run40Rows.map Grid.ofRows
private theorem box5620_15_gram110_run40_eq : (box5620_15_gram110_run32.bind (run row5620Orientation.signs 6 0x72a5a295729395a292617590)) = box5620_15_gram110_run40 := by decide +kernel

private theorem box5620_15_gram110_run : box5620_15_gram109_left.bind (run row5620Orientation.signs 46 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291a295a16395a2a291a397a176a295a6937693a193906395a25062603290313210) = box5620_15_gram110_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291a295a16395a2a291a397a176a295a6937693a193906395a25062603290313210 box5620_15_gram110_run0_eq (run_from_eq row5620Orientation.signs 8 30 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291a295a16395a2a291a397a176a295a693 box5620_15_gram110_run8_eq (run_from_eq row5620Orientation.signs 8 22 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291 box5620_15_gram110_run16_eq (run_from_eq row5620Orientation.signs 8 14 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295 box5620_15_gram110_run24_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a295729395a29261759021303210a297329772a5a295729395a2 box5620_15_gram110_run32_eq (box5620_15_gram110_run40_eq)))))

def box5620_15_gram110 : Tree 12 := .close 46 0x72a5a295729395a29261759021303210a297329772a5a295729395a250a2926175902130a297329772a5a295729395a292617590a295a06395a2a291a295a16395a2a291a397a176a295a6937693a193906395a25062603290313210
private theorem box5620_15_gram110_checked : box5620_15_gram110.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram110_run (by decide +kernel)

private def box5620_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram109_right.bind (run row5620Orientation.signs 8 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210321051a9a697a397a295769321936093906395a25062a1326032329190313210))).map Grid.toRows)
private def box5620_15_gram111_run0 : Option (Grid 12) := box5620_15_gram111_run0Rows.map Grid.ofRows
private theorem box5620_15_gram111_run0_eq : (box5620_15_gram109_right.bind (run row5620Orientation.signs 8 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210321051a9a697a397a295769321936093906395a25062a1326032329190313210)) = box5620_15_gram111_run0 := by decide +kernel

private def box5620_15_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram111_run0.bind (run row5620Orientation.signs 8 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210321051a9a697a397a295769321936093))).map Grid.toRows)
private def box5620_15_gram111_run8 : Option (Grid 12) := box5620_15_gram111_run8Rows.map Grid.ofRows
private theorem box5620_15_gram111_run8_eq : (box5620_15_gram111_run0.bind (run row5620Orientation.signs 8 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210321051a9a697a397a295769321936093)) = box5620_15_gram111_run8 := by decide +kernel

private def box5620_15_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram111_run8.bind (run row5620Orientation.signs 8 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210))).map Grid.toRows)
private def box5620_15_gram111_run16 : Option (Grid 12) := box5620_15_gram111_run16Rows.map Grid.ofRows
private theorem box5620_15_gram111_run16_eq : (box5620_15_gram111_run8.bind (run row5620Orientation.signs 8 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210)) = box5620_15_gram111_run16 := by decide +kernel

private def box5620_15_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram111_run16.bind (run row5620Orientation.signs 6 0x90a5a063906350a2a0925092))).map Grid.toRows)
private def box5620_15_gram111_run24 : Option (Grid 12) := box5620_15_gram111_run24Rows.map Grid.ofRows
private theorem box5620_15_gram111_run24_eq : (box5620_15_gram111_run16.bind (run row5620Orientation.signs 6 0x90a5a063906350a2a0925092)) = box5620_15_gram111_run24 := by decide +kernel

private theorem box5620_15_gram111_run : box5620_15_gram109_right.bind (run row5620Orientation.signs 30 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210321051a9a697a397a295769321936093906395a25062a1326032329190313210) = box5620_15_gram111_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210321051a9a697a397a295769321936093906395a25062a1326032329190313210 box5620_15_gram111_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210321051a9a697a397a295769321936093 box5620_15_gram111_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210 box5620_15_gram111_run16_eq (box5620_15_gram111_run24_eq)))

def box5620_15_gram111 : Tree 12 := .close 30 0x90a5a063906350a2a09250926032a2913291952151a0a19021309210321051a9a697a397a295769321936093906395a25062a1326032329190313210
private theorem box5620_15_gram111_checked : box5620_15_gram111.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram111_run (by decide +kernel)

def box5620_15_gram109 : Tree 12 := .split 11 0xa29595a2a29121303210926121303296a13292612130 3 9 (-140350146490306) box5620_15_gram110 box5620_15_gram111
private theorem box5620_15_gram109_checked : box5620_15_gram109.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram109_run box5620_15_gram109_left_eq box5620_15_gram109_right_eq box5620_15_gram110_checked box5620_15_gram111_checked

def box5620_15_gram107 : Tree 12 := .split 14 0xa29595a23210a293a1737163a06321303210a697a397769390632130 1 9 (39845520158825) box5620_15_gram108 box5620_15_gram109
private theorem box5620_15_gram107_checked : box5620_15_gram107.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram101_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram107_run box5620_15_gram107_left_eq box5620_15_gram107_right_eq box5620_15_gram108_checked box5620_15_gram109_checked

def box5620_15_gram101 : Tree 12 := .split 3 0x3296a193a397 7 9 (-131026520157511) box5620_15_gram102 box5620_15_gram107
private theorem box5620_15_gram101_checked : box5620_15_gram101.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram101_run box5620_15_gram101_left_eq box5620_15_gram101_right_eq box5620_15_gram102_checked box5620_15_gram107_checked

def box5620_15_gram93 : Tree 12 := .split 0 0x0 3 9 (-150257105227325) box5620_15_gram94 box5620_15_gram101
theorem box5620_15_gram93_checked : box5620_15_gram93.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram93_run box5620_15_gram93_left_eq box5620_15_gram93_right_eq box5620_15_gram94_checked box5620_15_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
