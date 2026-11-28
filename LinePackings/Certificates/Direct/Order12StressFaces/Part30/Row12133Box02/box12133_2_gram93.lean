module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

/-! # Gram checks for row 12133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram61_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_2_gram93_run0 : Option (Grid 12) := box12133_2_gram93_run0Rows.map Grid.ofRows
private theorem box12133_2_gram93_run0_eq : (box12133_2_gram61_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_2_gram93_run0 := by decide +kernel

private theorem box12133_2_gram93_run : box12133_2_gram61_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_2_gram93_run0 :=
  box12133_2_gram93_run0_eq

private def box12133_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram93_run0 0 0 4 8 (59782747630889) false).map Grid.toRows)
private def box12133_2_gram93_left : Option (Grid 12) := box12133_2_gram93_leftRows.map Grid.ofRows
private theorem box12133_2_gram93_left_eq : splitChild? row12133Orientation.signs box12133_2_gram93_run0 0 0 4 8 (59782747630889) false = box12133_2_gram93_left := by decide +kernel

private def box12133_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram93_run0 0 0 4 8 (59782747630889) true).map Grid.toRows)
private def box12133_2_gram93_right : Option (Grid 12) := box12133_2_gram93_rightRows.map Grid.ofRows
private theorem box12133_2_gram93_right_eq : splitChild? row12133Orientation.signs box12133_2_gram93_run0 0 0 4 8 (59782747630889) true = box12133_2_gram93_right := by decide +kernel

private def box12133_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram93_left.bind (run row12133Orientation.signs 12 0xb5805398814393814381b0318031b498b198918481434381))).map Grid.toRows)
private def box12133_2_gram94_run0 : Option (Grid 12) := box12133_2_gram94_run0Rows.map Grid.ofRows
private theorem box12133_2_gram94_run0_eq : (box12133_2_gram93_left.bind (run row12133Orientation.signs 12 0xb5805398814393814381b0318031b498b198918481434381)) = box12133_2_gram94_run0 := by decide +kernel

private theorem box12133_2_gram94_run : box12133_2_gram93_left.bind (run row12133Orientation.signs 12 0xb5805398814393814381b0318031b498b198918481434381) = box12133_2_gram94_run0 :=
  box12133_2_gram94_run0_eq

private def box12133_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram94_run0 0 0 1 10 (39396362540814) false).map Grid.toRows)
private def box12133_2_gram94_left : Option (Grid 12) := box12133_2_gram94_leftRows.map Grid.ofRows
private theorem box12133_2_gram94_left_eq : splitChild? row12133Orientation.signs box12133_2_gram94_run0 0 0 1 10 (39396362540814) false = box12133_2_gram94_left := by decide +kernel

private def box12133_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram94_run0 0 0 1 10 (39396362540814) true).map Grid.toRows)
private def box12133_2_gram94_right : Option (Grid 12) := box12133_2_gram94_rightRows.map Grid.ofRows
private theorem box12133_2_gram94_right_eq : splitChild? row12133Orientation.signs box12133_2_gram94_run0 0 0 1 10 (39396362540814) true = box12133_2_gram94_right := by decide +kernel

private def box12133_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram94_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_2_gram95_run0 : Option (Grid 12) := box12133_2_gram95_run0Rows.map Grid.ofRows
private theorem box12133_2_gram95_run0_eq : (box12133_2_gram94_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_2_gram95_run0 := by decide +kernel

private theorem box12133_2_gram95_run : box12133_2_gram94_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_2_gram95_run0 :=
  box12133_2_gram95_run0_eq

private def box12133_2_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram95_run0 0 0 4 8 (42463144795356) false).map Grid.toRows)
private def box12133_2_gram95_left : Option (Grid 12) := box12133_2_gram95_leftRows.map Grid.ofRows
private theorem box12133_2_gram95_left_eq : splitChild? row12133Orientation.signs box12133_2_gram95_run0 0 0 4 8 (42463144795356) false = box12133_2_gram95_left := by decide +kernel

private def box12133_2_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram95_run0 0 0 4 8 (42463144795356) true).map Grid.toRows)
private def box12133_2_gram95_right : Option (Grid 12) := box12133_2_gram95_rightRows.map Grid.ofRows
private theorem box12133_2_gram95_right_eq : splitChild? row12133Orientation.signs box12133_2_gram95_run0 0 0 4 8 (42463144795356) true = box12133_2_gram95_right := by decide +kernel

private def box12133_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram95_left.bind (run row12133Orientation.signs 32 0x21b02180b130213082103210b07682a521b370b36072b7a1a271ba51b231b0313240214021304210b19872b6b7a651a4b38442b370b3b4935183814343b1b7a19381ba71ba51b731b231b0314031324054b851b85398b198a6b7ba85b3849384b4935183814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841))).map Grid.toRows)
private def box12133_2_gram96_run0 : Option (Grid 12) := box12133_2_gram96_run0Rows.map Grid.ofRows
private theorem box12133_2_gram96_run0_eq : (box12133_2_gram95_left.bind (run row12133Orientation.signs 32 0x21b02180b130213082103210b07682a521b370b36072b7a1a271ba51b231b0313240214021304210b19872b6b7a651a4b38442b370b3b4935183814343b1b7a19381ba71ba51b731b231b0314031324054b851b85398b198a6b7ba85b3849384b4935183814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841)) = box12133_2_gram96_run0 := by decide +kernel

private def box12133_2_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram96_run0.bind (run row12133Orientation.signs 32 0x21b02180b130213082103210b07682a521b370b36072b7a1a271ba51b231b0313240214021304210b19872b6b7a651a4b38442b370b3b4935183814343b1b7a19381ba71ba51b731b231b03140313240))).map Grid.toRows)
private def box12133_2_gram96_run32 : Option (Grid 12) := box12133_2_gram96_run32Rows.map Grid.ofRows
private theorem box12133_2_gram96_run32_eq : (box12133_2_gram96_run0.bind (run row12133Orientation.signs 32 0x21b02180b130213082103210b07682a521b370b36072b7a1a271ba51b231b0313240214021304210b19872b6b7a651a4b38442b370b3b4935183814343b1b7a19381ba71ba51b731b231b03140313240)) = box12133_2_gram96_run32 := by decide +kernel

private def box12133_2_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram96_run32.bind (run row12133Orientation.signs 8 0x21b02180b130213082103210b07682a5))).map Grid.toRows)
private def box12133_2_gram96_run64 : Option (Grid 12) := box12133_2_gram96_run64Rows.map Grid.ofRows
private theorem box12133_2_gram96_run64_eq : (box12133_2_gram96_run32.bind (run row12133Orientation.signs 8 0x21b02180b130213082103210b07682a5)) = box12133_2_gram96_run64 := by decide +kernel

private theorem box12133_2_gram96_run : box12133_2_gram95_left.bind (run row12133Orientation.signs 72 0x21b02180b130213082103210b07682a521b370b36072b7a1a271ba51b231b0313240214021304210b19872b6b7a651a4b38442b370b3b4935183814343b1b7a19381ba71ba51b731b231b0314031324054b851b85398b198a6b7ba85b3849384b4935183814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841) = box12133_2_gram96_run64 :=
  run_from_eq row12133Orientation.signs 32 40 0x21b02180b130213082103210b07682a521b370b36072b7a1a271ba51b231b0313240214021304210b19872b6b7a651a4b38442b370b3b4935183814343b1b7a19381ba71ba51b731b231b0314031324054b851b85398b198a6b7ba85b3849384b4935183814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841 box12133_2_gram96_run0_eq (run_from_eq row12133Orientation.signs 32 8 0x21b02180b130213082103210b07682a521b370b36072b7a1a271ba51b231b0313240214021304210b19872b6b7a651a4b38442b370b3b4935183814343b1b7a19381ba71ba51b731b231b03140313240 box12133_2_gram96_run32_eq (box12133_2_gram96_run64_eq))

def box12133_2_gram96 : Tree 12 := .close 72 0x21b02180b130213082103210b07682a521b370b36072b7a1a271ba51b231b0313240214021304210b19872b6b7a651a4b38442b370b3b4935183814343b1b7a19381ba71ba51b731b231b0314031324054b851b85398b198a6b7ba85b3849384b4935183814343b1b7a1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841
private theorem box12133_2_gram96_checked : box12133_2_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram95_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram96_run (by decide +kernel)

private def box12133_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram95_right.bind (run row12133Orientation.signs 20 0xb38442b342a5403154b8b580b04343b180314031b198b384b243814343b1b384b184b498b1984381))).map Grid.toRows)
private def box12133_2_gram97_run0 : Option (Grid 12) := box12133_2_gram97_run0Rows.map Grid.ofRows
private theorem box12133_2_gram97_run0_eq : (box12133_2_gram95_right.bind (run row12133Orientation.signs 20 0xb38442b342a5403154b8b580b04343b180314031b198b384b243814343b1b384b184b498b1984381)) = box12133_2_gram97_run0 := by decide +kernel

private theorem box12133_2_gram97_run : box12133_2_gram95_right.bind (run row12133Orientation.signs 20 0xb38442b342a5403154b8b580b04343b180314031b198b384b243814343b1b384b184b498b1984381) = box12133_2_gram97_run0 :=
  box12133_2_gram97_run0_eq

private def box12133_2_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram97_run0 0 0 1 8 (170938059052151) false).map Grid.toRows)
private def box12133_2_gram97_left : Option (Grid 12) := box12133_2_gram97_leftRows.map Grid.ofRows
private theorem box12133_2_gram97_left_eq : splitChild? row12133Orientation.signs box12133_2_gram97_run0 0 0 1 8 (170938059052151) false = box12133_2_gram97_left := by decide +kernel

private def box12133_2_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram97_run0 0 0 1 8 (170938059052151) true).map Grid.toRows)
private def box12133_2_gram97_right : Option (Grid 12) := box12133_2_gram97_rightRows.map Grid.ofRows
private theorem box12133_2_gram97_right_eq : splitChild? row12133Orientation.signs box12133_2_gram97_run0 0 0 1 8 (170938059052151) true = box12133_2_gram97_right := by decide +kernel

private def box12133_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram97_left.bind (run row12133Orientation.signs 10 0xb3212130321021b3324021404210b19840818031))).map Grid.toRows)
private def box12133_2_gram98_run0 : Option (Grid 12) := box12133_2_gram98_run0Rows.map Grid.ofRows
private theorem box12133_2_gram98_run0_eq : (box12133_2_gram97_left.bind (run row12133Orientation.signs 10 0xb3212130321021b3324021404210b19840818031)) = box12133_2_gram98_run0 := by decide +kernel

private theorem box12133_2_gram98_run : box12133_2_gram97_left.bind (run row12133Orientation.signs 10 0xb3212130321021b3324021404210b19840818031) = box12133_2_gram98_run0 :=
  box12133_2_gram98_run0_eq

def box12133_2_gram98 : Tree 12 := .close 10 0xb3212130321021b3324021404210b19840818031
private theorem box12133_2_gram98_checked : box12133_2_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram97_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram98_run (by decide +kernel)

private def box12133_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram97_right.bind (run row12133Orientation.signs 7 0xb0626032b231321021b332404081))).map Grid.toRows)
private def box12133_2_gram99_run0 : Option (Grid 12) := box12133_2_gram99_run0Rows.map Grid.ofRows
private theorem box12133_2_gram99_run0_eq : (box12133_2_gram97_right.bind (run row12133Orientation.signs 7 0xb0626032b231321021b332404081)) = box12133_2_gram99_run0 := by decide +kernel

private theorem box12133_2_gram99_run : box12133_2_gram97_right.bind (run row12133Orientation.signs 7 0xb0626032b231321021b332404081) = box12133_2_gram99_run0 :=
  box12133_2_gram99_run0_eq

def box12133_2_gram99 : Tree 12 := .close 7 0xb0626032b231321021b332404081
private theorem box12133_2_gram99_checked : box12133_2_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram97_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram99_run (by decide +kernel)

def box12133_2_gram97 : Tree 12 := .split 20 0xb38442b342a5403154b8b580b04343b180314031b198b384b243814343b1b384b184b498b1984381 1 8 (170938059052151) box12133_2_gram98 box12133_2_gram99
private theorem box12133_2_gram97_checked : box12133_2_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram95_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram97_run box12133_2_gram97_left_eq box12133_2_gram97_right_eq box12133_2_gram98_checked box12133_2_gram99_checked

def box12133_2_gram95 : Tree 12 := .split 1 0x42a1 4 8 (42463144795356) box12133_2_gram96 box12133_2_gram97
private theorem box12133_2_gram95_checked : box12133_2_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram94_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram95_run box12133_2_gram95_left_eq box12133_2_gram95_right_eq box12133_2_gram96_checked box12133_2_gram97_checked

private theorem box12133_2_gram100_run : box12133_2_gram94_right.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram94_right :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram94_right

private def box12133_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram94_right 0 0 4 8 (42463144795356) false).map Grid.toRows)
private def box12133_2_gram100_left : Option (Grid 12) := box12133_2_gram100_leftRows.map Grid.ofRows
private theorem box12133_2_gram100_left_eq : splitChild? row12133Orientation.signs box12133_2_gram94_right 0 0 4 8 (42463144795356) false = box12133_2_gram100_left := by decide +kernel

private def box12133_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram94_right 0 0 4 8 (42463144795356) true).map Grid.toRows)
private def box12133_2_gram100_right : Option (Grid 12) := box12133_2_gram100_rightRows.map Grid.ofRows
private theorem box12133_2_gram100_right_eq : splitChild? row12133Orientation.signs box12133_2_gram94_right 0 0 4 8 (42463144795356) true = box12133_2_gram100_right := by decide +kernel

private def box12133_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram100_left.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081ba51a2518031b58051a951b8b198b098509851a48143ba71a9419031803154b89384b1849184))).map Grid.toRows)
private def box12133_2_gram101_run0 : Option (Grid 12) := box12133_2_gram101_run0Rows.map Grid.ofRows
private theorem box12133_2_gram101_run0_eq : (box12133_2_gram100_left.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081ba51a2518031b58051a951b8b198b098509851a48143ba71a9419031803154b89384b1849184)) = box12133_2_gram101_run0 := by decide +kernel

private theorem box12133_2_gram101_run : box12133_2_gram100_left.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081ba51a2518031b58051a951b8b198b098509851a48143ba71a9419031803154b89384b1849184) = box12133_2_gram101_run0 :=
  box12133_2_gram101_run0_eq

def box12133_2_gram101 : Tree 12 := .close 23 0xb052b2a1b5815081ba51a2518031b58051a951b8b198b098509851a48143ba71a9419031803154b89384b1849184
private theorem box12133_2_gram101_checked : box12133_2_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram100_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram101_run (by decide +kernel)

private def box12133_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram100_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b580b198ba8551a4ba94b184b0845183a941a841403154b8b498))).map Grid.toRows)
private def box12133_2_gram102_run0 : Option (Grid 12) := box12133_2_gram102_run0Rows.map Grid.ofRows
private theorem box12133_2_gram102_run0_eq : (box12133_2_gram100_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b580b198ba8551a4ba94b184b0845183a941a841403154b8b498)) = box12133_2_gram102_run0 := by decide +kernel

private theorem box12133_2_gram102_run : box12133_2_gram100_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b580b198ba8551a4ba94b184b0845183a941a841403154b8b498) = box12133_2_gram102_run0 :=
  box12133_2_gram102_run0_eq

def box12133_2_gram102 : Tree 12 := .close 18 0x108551a454b8b5a1ba41b580b198ba8551a4ba94b184b0845183a941a841403154b8b498
private theorem box12133_2_gram102_checked : box12133_2_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram100_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram102_run (by decide +kernel)

def box12133_2_gram100 : Tree 12 := .split 0 0x0 4 8 (42463144795356) box12133_2_gram101 box12133_2_gram102
private theorem box12133_2_gram100_checked : box12133_2_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram94_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram100_run box12133_2_gram100_left_eq box12133_2_gram100_right_eq box12133_2_gram101_checked box12133_2_gram102_checked

def box12133_2_gram94 : Tree 12 := .split 12 0xb5805398814393814381b0318031b498b198918481434381 1 10 (39396362540814) box12133_2_gram95 box12133_2_gram100
private theorem box12133_2_gram94_checked : box12133_2_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram93_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram94_run box12133_2_gram94_left_eq box12133_2_gram94_right_eq box12133_2_gram95_checked box12133_2_gram100_checked

private def box12133_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram93_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_2_gram103_run0 : Option (Grid 12) := box12133_2_gram103_run0Rows.map Grid.ofRows
private theorem box12133_2_gram103_run0_eq : (box12133_2_gram93_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_2_gram103_run0 := by decide +kernel

private theorem box12133_2_gram103_run : box12133_2_gram93_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_2_gram103_run0 :=
  box12133_2_gram103_run0_eq

private def box12133_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram103_run0 0 0 1 10 (39396362540814) false).map Grid.toRows)
private def box12133_2_gram103_left : Option (Grid 12) := box12133_2_gram103_leftRows.map Grid.ofRows
private theorem box12133_2_gram103_left_eq : splitChild? row12133Orientation.signs box12133_2_gram103_run0 0 0 1 10 (39396362540814) false = box12133_2_gram103_left := by decide +kernel

private def box12133_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram103_run0 0 0 1 10 (39396362540814) true).map Grid.toRows)
private def box12133_2_gram103_right : Option (Grid 12) := box12133_2_gram103_rightRows.map Grid.ofRows
private theorem box12133_2_gram103_right_eq : splitChild? row12133Orientation.signs box12133_2_gram103_run0 0 0 1 10 (39396362540814) true = box12133_2_gram103_right := by decide +kernel

private def box12133_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram103_left.bind (run row12133Orientation.signs 2 0x97b442a1))).map Grid.toRows)
private def box12133_2_gram104_run0 : Option (Grid 12) := box12133_2_gram104_run0Rows.map Grid.ofRows
private theorem box12133_2_gram104_run0_eq : (box12133_2_gram103_left.bind (run row12133Orientation.signs 2 0x97b442a1)) = box12133_2_gram104_run0 := by decide +kernel

private theorem box12133_2_gram104_run : box12133_2_gram103_left.bind (run row12133Orientation.signs 2 0x97b442a1) = box12133_2_gram104_run0 :=
  box12133_2_gram104_run0_eq

private def box12133_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram104_run0 0 0 1 8 (181844881671515) false).map Grid.toRows)
private def box12133_2_gram104_left : Option (Grid 12) := box12133_2_gram104_leftRows.map Grid.ofRows
private theorem box12133_2_gram104_left_eq : splitChild? row12133Orientation.signs box12133_2_gram104_run0 0 0 1 8 (181844881671515) false = box12133_2_gram104_left := by decide +kernel

private def box12133_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram104_run0 0 0 1 8 (181844881671515) true).map Grid.toRows)
private def box12133_2_gram104_right : Option (Grid 12) := box12133_2_gram104_rightRows.map Grid.ofRows
private theorem box12133_2_gram104_right_eq : splitChild? row12133Orientation.signs box12133_2_gram104_run0 0 0 1 8 (181844881671515) true = box12133_2_gram104_right := by decide +kernel

private def box12133_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram104_left.bind (run row12133Orientation.signs 9 0x8795975175a1518353989384918443818031))).map Grid.toRows)
private def box12133_2_gram105_run0 : Option (Grid 12) := box12133_2_gram105_run0Rows.map Grid.ofRows
private theorem box12133_2_gram105_run0_eq : (box12133_2_gram104_left.bind (run row12133Orientation.signs 9 0x8795975175a1518353989384918443818031)) = box12133_2_gram105_run0 := by decide +kernel

private theorem box12133_2_gram105_run : box12133_2_gram104_left.bind (run row12133Orientation.signs 9 0x8795975175a1518353989384918443818031) = box12133_2_gram105_run0 :=
  box12133_2_gram105_run0_eq

private def box12133_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram105_run0 0 0 4 8 (77102350466422) false).map Grid.toRows)
private def box12133_2_gram105_left : Option (Grid 12) := box12133_2_gram105_leftRows.map Grid.ofRows
private theorem box12133_2_gram105_left_eq : splitChild? row12133Orientation.signs box12133_2_gram105_run0 0 0 4 8 (77102350466422) false = box12133_2_gram105_left := by decide +kernel

private def box12133_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram105_run0 0 0 4 8 (77102350466422) true).map Grid.toRows)
private def box12133_2_gram105_right : Option (Grid 12) := box12133_2_gram105_rightRows.map Grid.ofRows
private theorem box12133_2_gram105_right_eq : splitChild? row12133Orientation.signs box12133_2_gram105_run0 0 0 4 8 (77102350466422) true = box12133_2_gram105_right := by decide +kernel

private def box12133_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram105_left.bind (run row12133Orientation.signs 32 0x40b880b4b062b27172b660b3b043b7a1b271ba51403172b6ba8563b4b38443b1b5a1ba71a871b751ba4164a78795b384b1845183b24374b19751b73164b9b4985398b198ba84b384938491844381a841))).map Grid.toRows)
private def box12133_2_gram106_run0 : Option (Grid 12) := box12133_2_gram106_run0Rows.map Grid.ofRows
private theorem box12133_2_gram106_run0_eq : (box12133_2_gram105_left.bind (run row12133Orientation.signs 32 0x40b880b4b062b27172b660b3b043b7a1b271ba51403172b6ba8563b4b38443b1b5a1ba71a871b751ba4164a78795b384b1845183b24374b19751b73164b9b4985398b198ba84b384938491844381a841)) = box12133_2_gram106_run0 := by decide +kernel

private def box12133_2_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram106_run0.bind (run row12133Orientation.signs 8 0x40b880b4b062b27172b660b3b043b7a1))).map Grid.toRows)
private def box12133_2_gram106_run32 : Option (Grid 12) := box12133_2_gram106_run32Rows.map Grid.ofRows
private theorem box12133_2_gram106_run32_eq : (box12133_2_gram106_run0.bind (run row12133Orientation.signs 8 0x40b880b4b062b27172b660b3b043b7a1)) = box12133_2_gram106_run32 := by decide +kernel

private theorem box12133_2_gram106_run : box12133_2_gram105_left.bind (run row12133Orientation.signs 40 0x40b880b4b062b27172b660b3b043b7a1b271ba51403172b6ba8563b4b38443b1b5a1ba71a871b751ba4164a78795b384b1845183b24374b19751b73164b9b4985398b198ba84b384938491844381a841) = box12133_2_gram106_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x40b880b4b062b27172b660b3b043b7a1b271ba51403172b6ba8563b4b38443b1b5a1ba71a871b751ba4164a78795b384b1845183b24374b19751b73164b9b4985398b198ba84b384938491844381a841 box12133_2_gram106_run0_eq (box12133_2_gram106_run32_eq)

def box12133_2_gram106 : Tree 12 := .close 40 0x40b880b4b062b27172b660b3b043b7a1b271ba51403172b6ba8563b4b38443b1b5a1ba71a871b751ba4164a78795b384b1845183b24374b19751b73164b9b4985398b198ba84b384938491844381a841
private theorem box12133_2_gram106_checked : box12133_2_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram105_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram106_run (by decide +kernel)

private def box12133_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram105_right.bind (run row12133Orientation.signs 28 0x40b8b07670b360b3b04343b1b7a1ba51b7a663b4b3845183ba71ba41b731b58064b9b4985398b19864a7ba8493849184b084748143814081))).map Grid.toRows)
private def box12133_2_gram107_run0 : Option (Grid 12) := box12133_2_gram107_run0Rows.map Grid.ofRows
private theorem box12133_2_gram107_run0_eq : (box12133_2_gram105_right.bind (run row12133Orientation.signs 28 0x40b8b07670b360b3b04343b1b7a1ba51b7a663b4b3845183ba71ba41b731b58064b9b4985398b19864a7ba8493849184b084748143814081)) = box12133_2_gram107_run0 := by decide +kernel

private theorem box12133_2_gram107_run : box12133_2_gram105_right.bind (run row12133Orientation.signs 28 0x40b8b07670b360b3b04343b1b7a1ba51b7a663b4b3845183ba71ba41b731b58064b9b4985398b19864a7ba8493849184b084748143814081) = box12133_2_gram107_run0 :=
  box12133_2_gram107_run0_eq

def box12133_2_gram107 : Tree 12 := .close 28 0x40b8b07670b360b3b04343b1b7a1ba51b7a663b4b3845183ba71ba41b731b58064b9b4985398b19864a7ba8493849184b084748143814081
private theorem box12133_2_gram107_checked : box12133_2_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram105_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram107_run (by decide +kernel)

def box12133_2_gram105 : Tree 12 := .split 9 0x8795975175a1518353989384918443818031 4 8 (77102350466422) box12133_2_gram106 box12133_2_gram107
private theorem box12133_2_gram105_checked : box12133_2_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram105_run box12133_2_gram105_left_eq box12133_2_gram105_right_eq box12133_2_gram106_checked box12133_2_gram107_checked

private def box12133_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram104_right.bind (run row12133Orientation.signs 8 0x403143b1b198b3849184408343818031))).map Grid.toRows)
private def box12133_2_gram108_run0 : Option (Grid 12) := box12133_2_gram108_run0Rows.map Grid.ofRows
private theorem box12133_2_gram108_run0_eq : (box12133_2_gram104_right.bind (run row12133Orientation.signs 8 0x403143b1b198b3849184408343818031)) = box12133_2_gram108_run0 := by decide +kernel

private theorem box12133_2_gram108_run : box12133_2_gram104_right.bind (run row12133Orientation.signs 8 0x403143b1b198b3849184408343818031) = box12133_2_gram108_run0 :=
  box12133_2_gram108_run0_eq

private def box12133_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram108_run0 0 0 4 8 (77102350466422) false).map Grid.toRows)
private def box12133_2_gram108_left : Option (Grid 12) := box12133_2_gram108_leftRows.map Grid.ofRows
private theorem box12133_2_gram108_left_eq : splitChild? row12133Orientation.signs box12133_2_gram108_run0 0 0 4 8 (77102350466422) false = box12133_2_gram108_left := by decide +kernel

private def box12133_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram108_run0 0 0 4 8 (77102350466422) true).map Grid.toRows)
private def box12133_2_gram108_right : Option (Grid 12) := box12133_2_gram108_rightRows.map Grid.ofRows
private theorem box12133_2_gram108_right_eq : splitChild? row12133Orientation.signs box12133_2_gram108_run0 0 0 4 8 (77102350466422) true = box12133_2_gram108_right := by decide +kernel

private def box12133_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram108_left.bind (run row12133Orientation.signs 19 0xb0626032b2312130321021b33240214042b3b04343b1b2313240b198b3844083438180318143))).map Grid.toRows)
private def box12133_2_gram109_run0 : Option (Grid 12) := box12133_2_gram109_run0Rows.map Grid.ofRows
private theorem box12133_2_gram109_run0_eq : (box12133_2_gram108_left.bind (run row12133Orientation.signs 19 0xb0626032b2312130321021b33240214042b3b04343b1b2313240b198b3844083438180318143)) = box12133_2_gram109_run0 := by decide +kernel

private theorem box12133_2_gram109_run : box12133_2_gram108_left.bind (run row12133Orientation.signs 19 0xb0626032b2312130321021b33240214042b3b04343b1b2313240b198b3844083438180318143) = box12133_2_gram109_run0 :=
  box12133_2_gram109_run0_eq

def box12133_2_gram109 : Tree 12 := .close 19 0xb0626032b2312130321021b33240214042b3b04343b1b2313240b198b3844083438180318143
private theorem box12133_2_gram109_checked : box12133_2_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram108_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram109_run (by decide +kernel)

private def box12133_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram108_right.bind (run row12133Orientation.signs 32 0xb48040b880b440b3b06260b3b243421063b4213064a7743070b3b04343b1b7a1ba51b5983295ba85a871879575a19751958092809084b593518375a14031958053985098b38493849084518343b1903140315398ba84b3849384b18443b164b9b498b198b3849184a841))).map Grid.toRows)
private def box12133_2_gram110_run0 : Option (Grid 12) := box12133_2_gram110_run0Rows.map Grid.ofRows
private theorem box12133_2_gram110_run0_eq : (box12133_2_gram108_right.bind (run row12133Orientation.signs 32 0xb48040b880b440b3b06260b3b243421063b4213064a7743070b3b04343b1b7a1ba51b5983295ba85a871879575a19751958092809084b593518375a14031958053985098b38493849084518343b1903140315398ba84b3849384b18443b164b9b498b198b3849184a841)) = box12133_2_gram110_run0 := by decide +kernel

private def box12133_2_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram110_run0.bind (run row12133Orientation.signs 21 0xb48040b880b440b3b06260b3b243421063b4213064a7743070b3b04343b1b7a1ba51b5983295ba85a871))).map Grid.toRows)
private def box12133_2_gram110_run32 : Option (Grid 12) := box12133_2_gram110_run32Rows.map Grid.ofRows
private theorem box12133_2_gram110_run32_eq : (box12133_2_gram110_run0.bind (run row12133Orientation.signs 21 0xb48040b880b440b3b06260b3b243421063b4213064a7743070b3b04343b1b7a1ba51b5983295ba85a871)) = box12133_2_gram110_run32 := by decide +kernel

private theorem box12133_2_gram110_run : box12133_2_gram108_right.bind (run row12133Orientation.signs 53 0xb48040b880b440b3b06260b3b243421063b4213064a7743070b3b04343b1b7a1ba51b5983295ba85a871879575a19751958092809084b593518375a14031958053985098b38493849084518343b1903140315398ba84b3849384b18443b164b9b498b198b3849184a841) = box12133_2_gram110_run32 :=
  run_from_eq row12133Orientation.signs 32 21 0xb48040b880b440b3b06260b3b243421063b4213064a7743070b3b04343b1b7a1ba51b5983295ba85a871879575a19751958092809084b593518375a14031958053985098b38493849084518343b1903140315398ba84b3849384b18443b164b9b498b198b3849184a841 box12133_2_gram110_run0_eq (box12133_2_gram110_run32_eq)

def box12133_2_gram110 : Tree 12 := .close 53 0xb48040b880b440b3b06260b3b243421063b4213064a7743070b3b04343b1b7a1ba51b5983295ba85a871879575a19751958092809084b593518375a14031958053985098b38493849084518343b1903140315398ba84b3849384b18443b164b9b498b198b3849184a841
private theorem box12133_2_gram110_checked : box12133_2_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram108_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram110_run (by decide +kernel)

def box12133_2_gram108 : Tree 12 := .split 8 0x403143b1b198b3849184408343818031 4 8 (77102350466422) box12133_2_gram109 box12133_2_gram110
private theorem box12133_2_gram108_checked : box12133_2_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram104_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram108_run box12133_2_gram108_left_eq box12133_2_gram108_right_eq box12133_2_gram109_checked box12133_2_gram110_checked

def box12133_2_gram104 : Tree 12 := .split 2 0x97b442a1 1 8 (181844881671515) box12133_2_gram105 box12133_2_gram108
private theorem box12133_2_gram104_checked : box12133_2_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram103_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram104_run box12133_2_gram104_left_eq box12133_2_gram104_right_eq box12133_2_gram105_checked box12133_2_gram108_checked

private theorem box12133_2_gram111_run : box12133_2_gram103_right.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram103_right :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram103_right

private def box12133_2_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram103_right 0 0 1 8 (181844881671515) false).map Grid.toRows)
private def box12133_2_gram111_left : Option (Grid 12) := box12133_2_gram111_leftRows.map Grid.ofRows
private theorem box12133_2_gram111_left_eq : splitChild? row12133Orientation.signs box12133_2_gram103_right 0 0 1 8 (181844881671515) false = box12133_2_gram111_left := by decide +kernel

private def box12133_2_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram103_right 0 0 1 8 (181844881671515) true).map Grid.toRows)
private def box12133_2_gram111_right : Option (Grid 12) := box12133_2_gram111_rightRows.map Grid.ofRows
private theorem box12133_2_gram111_right_eq : splitChild? row12133Orientation.signs box12133_2_gram103_right 0 0 1 8 (181844881671515) true = box12133_2_gram111_right := by decide +kernel

private def box12133_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram111_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031))).map Grid.toRows)
private def box12133_2_gram112_run0 : Option (Grid 12) := box12133_2_gram112_run0Rows.map Grid.ofRows
private theorem box12133_2_gram112_run0_eq : (box12133_2_gram111_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031)) = box12133_2_gram112_run0 := by decide +kernel

private theorem box12133_2_gram112_run : box12133_2_gram111_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031) = box12133_2_gram112_run0 :=
  box12133_2_gram112_run0_eq

private def box12133_2_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram112_run0 0 0 4 8 (77102350466422) false).map Grid.toRows)
private def box12133_2_gram112_left : Option (Grid 12) := box12133_2_gram112_leftRows.map Grid.ofRows
private theorem box12133_2_gram112_left_eq : splitChild? row12133Orientation.signs box12133_2_gram112_run0 0 0 4 8 (77102350466422) false = box12133_2_gram112_left := by decide +kernel

private def box12133_2_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram112_run0 0 0 4 8 (77102350466422) true).map Grid.toRows)
private def box12133_2_gram112_right : Option (Grid 12) := box12133_2_gram112_rightRows.map Grid.ofRows
private theorem box12133_2_gram112_right_eq : splitChild? row12133Orientation.signs box12133_2_gram112_run0 0 0 4 8 (77102350466422) true = box12133_2_gram112_right := by decide +kernel

private def box12133_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram112_left.bind (run row12133Orientation.signs 31 0xb2a1ba51a2512130321021b772b6b7a6b1a451a4b7a1b2a1ba5154b851a4b1845483518343b1b5a1ba41b4985398b198ba85ba84b384938491844381a841))).map Grid.toRows)
private def box12133_2_gram113_run0 : Option (Grid 12) := box12133_2_gram113_run0Rows.map Grid.ofRows
private theorem box12133_2_gram113_run0_eq : (box12133_2_gram112_left.bind (run row12133Orientation.signs 31 0xb2a1ba51a2512130321021b772b6b7a6b1a451a4b7a1b2a1ba5154b851a4b1845483518343b1b5a1ba41b4985398b198ba85ba84b384938491844381a841)) = box12133_2_gram113_run0 := by decide +kernel

private theorem box12133_2_gram113_run : box12133_2_gram112_left.bind (run row12133Orientation.signs 31 0xb2a1ba51a2512130321021b772b6b7a6b1a451a4b7a1b2a1ba5154b851a4b1845483518343b1b5a1ba41b4985398b198ba85ba84b384938491844381a841) = box12133_2_gram113_run0 :=
  box12133_2_gram113_run0_eq

def box12133_2_gram113 : Tree 12 := .close 31 0xb2a1ba51a2512130321021b772b6b7a6b1a451a4b7a1b2a1ba5154b851a4b1845483518343b1b5a1ba41b4985398b198ba85ba84b384938491844381a841
private theorem box12133_2_gram113_checked : box12133_2_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram112_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram113_run (by decide +kernel)

private def box12133_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram112_right.bind (run row12133Orientation.signs 20 0x21a551a4a2b12130321054b821b772b6b7a6ba85b7a1b5a1b2a1ba41b498b198ba85ba849184a841))).map Grid.toRows)
private def box12133_2_gram114_run0 : Option (Grid 12) := box12133_2_gram114_run0Rows.map Grid.ofRows
private theorem box12133_2_gram114_run0_eq : (box12133_2_gram112_right.bind (run row12133Orientation.signs 20 0x21a551a4a2b12130321054b821b772b6b7a6ba85b7a1b5a1b2a1ba41b498b198ba85ba849184a841)) = box12133_2_gram114_run0 := by decide +kernel

private theorem box12133_2_gram114_run : box12133_2_gram112_right.bind (run row12133Orientation.signs 20 0x21a551a4a2b12130321054b821b772b6b7a6ba85b7a1b5a1b2a1ba41b498b198ba85ba849184a841) = box12133_2_gram114_run0 :=
  box12133_2_gram114_run0_eq

def box12133_2_gram114 : Tree 12 := .close 20 0x21a551a4a2b12130321054b821b772b6b7a6ba85b7a1b5a1b2a1ba41b498b198ba85ba849184a841
private theorem box12133_2_gram114_checked : box12133_2_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram112_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram114_run (by decide +kernel)

def box12133_2_gram112 : Tree 12 := .split 8 0xb580b084518340315398938443818031 4 8 (77102350466422) box12133_2_gram113 box12133_2_gram114
private theorem box12133_2_gram112_checked : box12133_2_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram111_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram112_run box12133_2_gram112_left_eq box12133_2_gram112_right_eq box12133_2_gram113_checked box12133_2_gram114_checked

private def box12133_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram111_right.bind (run row12133Orientation.signs 16 0x51a4b58054b8b0434031b580b04343b14031b38443b1b198b384918443818031))).map Grid.toRows)
private def box12133_2_gram115_run0 : Option (Grid 12) := box12133_2_gram115_run0Rows.map Grid.ofRows
private theorem box12133_2_gram115_run0_eq : (box12133_2_gram111_right.bind (run row12133Orientation.signs 16 0x51a4b58054b8b0434031b580b04343b14031b38443b1b198b384918443818031)) = box12133_2_gram115_run0 := by decide +kernel

private theorem box12133_2_gram115_run : box12133_2_gram111_right.bind (run row12133Orientation.signs 16 0x51a4b58054b8b0434031b580b04343b14031b38443b1b198b384918443818031) = box12133_2_gram115_run0 :=
  box12133_2_gram115_run0_eq

private def box12133_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram115_run0 0 0 4 8 (77102350466422) false).map Grid.toRows)
private def box12133_2_gram115_left : Option (Grid 12) := box12133_2_gram115_leftRows.map Grid.ofRows
private theorem box12133_2_gram115_left_eq : splitChild? row12133Orientation.signs box12133_2_gram115_run0 0 0 4 8 (77102350466422) false = box12133_2_gram115_left := by decide +kernel

private def box12133_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram115_run0 0 0 4 8 (77102350466422) true).map Grid.toRows)
private def box12133_2_gram115_right : Option (Grid 12) := box12133_2_gram115_rightRows.map Grid.ofRows
private theorem box12133_2_gram115_right_eq : splitChild? row12133Orientation.signs box12133_2_gram115_run0 0 0 4 8 (77102350466422) true = box12133_2_gram115_right := by decide +kernel

private def box12133_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram115_left.bind (run row12133Orientation.signs 21 0xb198b1a5ba8551a45183814343b1b5a1ba4154b8b4985398b1985198ba85ba84b384938491848143a841))).map Grid.toRows)
private def box12133_2_gram116_run0 : Option (Grid 12) := box12133_2_gram116_run0Rows.map Grid.ofRows
private theorem box12133_2_gram116_run0_eq : (box12133_2_gram115_left.bind (run row12133Orientation.signs 21 0xb198b1a5ba8551a45183814343b1b5a1ba4154b8b4985398b1985198ba85ba84b384938491848143a841)) = box12133_2_gram116_run0 := by decide +kernel

private theorem box12133_2_gram116_run : box12133_2_gram115_left.bind (run row12133Orientation.signs 21 0xb198b1a5ba8551a45183814343b1b5a1ba4154b8b4985398b1985198ba85ba84b384938491848143a841) = box12133_2_gram116_run0 :=
  box12133_2_gram116_run0_eq

def box12133_2_gram116 : Tree 12 := .close 21 0xb198b1a5ba8551a45183814343b1b5a1ba4154b8b4985398b1985198ba85ba84b384938491848143a841
private theorem box12133_2_gram116_checked : box12133_2_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram115_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram116_run (by decide +kernel)

private def box12133_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram115_right.bind (run row12133Orientation.signs 18 0xba85a8b4b5a1ba41ba85a8b4a1b4b1a4ba84b593ba51b498b1985198ba8593849184a841))).map Grid.toRows)
private def box12133_2_gram117_run0 : Option (Grid 12) := box12133_2_gram117_run0Rows.map Grid.ofRows
private theorem box12133_2_gram117_run0_eq : (box12133_2_gram115_right.bind (run row12133Orientation.signs 18 0xba85a8b4b5a1ba41ba85a8b4a1b4b1a4ba84b593ba51b498b1985198ba8593849184a841)) = box12133_2_gram117_run0 := by decide +kernel

private theorem box12133_2_gram117_run : box12133_2_gram115_right.bind (run row12133Orientation.signs 18 0xba85a8b4b5a1ba41ba85a8b4a1b4b1a4ba84b593ba51b498b1985198ba8593849184a841) = box12133_2_gram117_run0 :=
  box12133_2_gram117_run0_eq

def box12133_2_gram117 : Tree 12 := .close 18 0xba85a8b4b5a1ba41ba85a8b4a1b4b1a4ba84b593ba51b498b1985198ba8593849184a841
private theorem box12133_2_gram117_checked : box12133_2_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram115_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram117_run (by decide +kernel)

def box12133_2_gram115 : Tree 12 := .split 16 0x51a4b58054b8b0434031b580b04343b14031b38443b1b198b384918443818031 4 8 (77102350466422) box12133_2_gram116 box12133_2_gram117
private theorem box12133_2_gram115_checked : box12133_2_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram111_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram115_run box12133_2_gram115_left_eq box12133_2_gram115_right_eq box12133_2_gram116_checked box12133_2_gram117_checked

def box12133_2_gram111 : Tree 12 := .split 0 0x0 1 8 (181844881671515) box12133_2_gram112 box12133_2_gram115
private theorem box12133_2_gram111_checked : box12133_2_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram103_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram111_run box12133_2_gram111_left_eq box12133_2_gram111_right_eq box12133_2_gram112_checked box12133_2_gram115_checked

def box12133_2_gram103 : Tree 12 := .split 1 0xb498 1 10 (39396362540814) box12133_2_gram104 box12133_2_gram111
private theorem box12133_2_gram103_checked : box12133_2_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram93_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram103_run box12133_2_gram103_left_eq box12133_2_gram103_right_eq box12133_2_gram104_checked box12133_2_gram111_checked

def box12133_2_gram93 : Tree 12 := .split 1 0x8431 4 8 (59782747630889) box12133_2_gram94 box12133_2_gram103
theorem box12133_2_gram93_checked : box12133_2_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram61_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram93_run box12133_2_gram93_left_eq box12133_2_gram93_right_eq box12133_2_gram94_checked box12133_2_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
