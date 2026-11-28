module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

/-! # Gram checks for row 12133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram61_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_3_gram93_run0 : Option (Grid 12) := box12133_3_gram93_run0Rows.map Grid.ofRows
private theorem box12133_3_gram93_run0_eq : (box12133_3_gram61_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_3_gram93_run0 := by decide +kernel

private theorem box12133_3_gram93_run : box12133_3_gram61_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_3_gram93_run0 :=
  box12133_3_gram93_run0_eq

private def box12133_3_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram93_run0 0 0 4 8 (60581678151844) false).map Grid.toRows)
private def box12133_3_gram93_left : Option (Grid 12) := box12133_3_gram93_leftRows.map Grid.ofRows
private theorem box12133_3_gram93_left_eq : splitChild? row12133Orientation.signs box12133_3_gram93_run0 0 0 4 8 (60581678151844) false = box12133_3_gram93_left := by decide +kernel

private def box12133_3_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram93_run0 0 0 4 8 (60581678151844) true).map Grid.toRows)
private def box12133_3_gram93_right : Option (Grid 12) := box12133_3_gram93_rightRows.map Grid.ofRows
private theorem box12133_3_gram93_right_eq : splitChild? row12133Orientation.signs box12133_3_gram93_run0 0 0 4 8 (60581678151844) true = box12133_3_gram93_right := by decide +kernel

private def box12133_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram93_left.bind (run row12133Orientation.signs 14 0x8143938143814081b580b0848143438180314031b498918481434381))).map Grid.toRows)
private def box12133_3_gram94_run0 : Option (Grid 12) := box12133_3_gram94_run0Rows.map Grid.ofRows
private theorem box12133_3_gram94_run0_eq : (box12133_3_gram93_left.bind (run row12133Orientation.signs 14 0x8143938143814081b580b0848143438180314031b498918481434381)) = box12133_3_gram94_run0 := by decide +kernel

private theorem box12133_3_gram94_run : box12133_3_gram93_left.bind (run row12133Orientation.signs 14 0x8143938143814081b580b0848143438180314031b498918481434381) = box12133_3_gram94_run0 :=
  box12133_3_gram94_run0_eq

private def box12133_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram94_run0 0 0 1 10 (40382935357842) false).map Grid.toRows)
private def box12133_3_gram94_left : Option (Grid 12) := box12133_3_gram94_leftRows.map Grid.ofRows
private theorem box12133_3_gram94_left_eq : splitChild? row12133Orientation.signs box12133_3_gram94_run0 0 0 1 10 (40382935357842) false = box12133_3_gram94_left := by decide +kernel

private def box12133_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram94_run0 0 0 1 10 (40382935357842) true).map Grid.toRows)
private def box12133_3_gram94_right : Option (Grid 12) := box12133_3_gram94_rightRows.map Grid.ofRows
private theorem box12133_3_gram94_right_eq : splitChild? row12133Orientation.signs box12133_3_gram94_run0 0 0 1 10 (40382935357842) true = box12133_3_gram94_right := by decide +kernel

private def box12133_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram94_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_3_gram95_run0 : Option (Grid 12) := box12133_3_gram95_run0Rows.map Grid.ofRows
private theorem box12133_3_gram95_run0_eq : (box12133_3_gram94_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_3_gram95_run0 := by decide +kernel

private theorem box12133_3_gram95_run : box12133_3_gram94_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_3_gram95_run0 :=
  box12133_3_gram95_run0_eq

private def box12133_3_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram95_run0 0 0 4 8 (43269631292484) false).map Grid.toRows)
private def box12133_3_gram95_left : Option (Grid 12) := box12133_3_gram95_leftRows.map Grid.ofRows
private theorem box12133_3_gram95_left_eq : splitChild? row12133Orientation.signs box12133_3_gram95_run0 0 0 4 8 (43269631292484) false = box12133_3_gram95_left := by decide +kernel

private def box12133_3_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram95_run0 0 0 4 8 (43269631292484) true).map Grid.toRows)
private def box12133_3_gram95_right : Option (Grid 12) := box12133_3_gram95_rightRows.map Grid.ofRows
private theorem box12133_3_gram95_right_eq : splitChild? row12133Orientation.signs box12133_3_gram95_run0 0 0 4 8 (43269631292484) true = box12133_3_gram95_right := by decide +kernel

private def box12133_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram95_left.bind (run row12133Orientation.signs 23 0xb3212130321021b3324042b343b1b2313240b384b49343b19381408180314031b498b398b1989384918481434381))).map Grid.toRows)
private def box12133_3_gram96_run0 : Option (Grid 12) := box12133_3_gram96_run0Rows.map Grid.ofRows
private theorem box12133_3_gram96_run0_eq : (box12133_3_gram95_left.bind (run row12133Orientation.signs 23 0xb3212130321021b3324042b343b1b2313240b384b49343b19381408180314031b498b398b1989384918481434381)) = box12133_3_gram96_run0 := by decide +kernel

private theorem box12133_3_gram96_run : box12133_3_gram95_left.bind (run row12133Orientation.signs 23 0xb3212130321021b3324042b343b1b2313240b384b49343b19381408180314031b498b398b1989384918481434381) = box12133_3_gram96_run0 :=
  box12133_3_gram96_run0_eq

def box12133_3_gram96 : Tree 12 := .close 23 0xb3212130321021b3324042b343b1b2313240b384b49343b19381408180314031b498b398b1989384918481434381
private theorem box12133_3_gram96_checked : box12133_3_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram95_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram96_run (by decide +kernel)

private def box12133_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram95_right.bind (run row12133Orientation.signs 23 0x75a142a551a454b8b580b04340315398b38493845183814343b1b198ba84b384b184814343b18031b498b198b384))).map Grid.toRows)
private def box12133_3_gram97_run0 : Option (Grid 12) := box12133_3_gram97_run0Rows.map Grid.ofRows
private theorem box12133_3_gram97_run0_eq : (box12133_3_gram95_right.bind (run row12133Orientation.signs 23 0x75a142a551a454b8b580b04340315398b38493845183814343b1b198ba84b384b184814343b18031b498b198b384)) = box12133_3_gram97_run0 := by decide +kernel

private theorem box12133_3_gram97_run : box12133_3_gram95_right.bind (run row12133Orientation.signs 23 0x75a142a551a454b8b580b04340315398b38493845183814343b1b198ba84b384b184814343b18031b498b198b384) = box12133_3_gram97_run0 :=
  box12133_3_gram97_run0_eq

private def box12133_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram97_run0 0 0 1 8 (171459166708338) false).map Grid.toRows)
private def box12133_3_gram97_left : Option (Grid 12) := box12133_3_gram97_leftRows.map Grid.ofRows
private theorem box12133_3_gram97_left_eq : splitChild? row12133Orientation.signs box12133_3_gram97_run0 0 0 1 8 (171459166708338) false = box12133_3_gram97_left := by decide +kernel

private def box12133_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram97_run0 0 0 1 8 (171459166708338) true).map Grid.toRows)
private def box12133_3_gram97_right : Option (Grid 12) := box12133_3_gram97_rightRows.map Grid.ofRows
private theorem box12133_3_gram97_right_eq : splitChild? row12133Orientation.signs box12133_3_gram97_run0 0 0 1 8 (171459166708338) true = box12133_3_gram97_right := by decide +kernel

private def box12133_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram97_left.bind (run row12133Orientation.signs 13 0xb3212130321021b332402140213042b332404210b19840818031))).map Grid.toRows)
private def box12133_3_gram98_run0 : Option (Grid 12) := box12133_3_gram98_run0Rows.map Grid.ofRows
private theorem box12133_3_gram98_run0_eq : (box12133_3_gram97_left.bind (run row12133Orientation.signs 13 0xb3212130321021b332402140213042b332404210b19840818031)) = box12133_3_gram98_run0 := by decide +kernel

private theorem box12133_3_gram98_run : box12133_3_gram97_left.bind (run row12133Orientation.signs 13 0xb3212130321021b332402140213042b332404210b19840818031) = box12133_3_gram98_run0 :=
  box12133_3_gram98_run0_eq

def box12133_3_gram98 : Tree 12 := .close 13 0xb3212130321021b332402140213042b332404210b19840818031
private theorem box12133_3_gram98_checked : box12133_3_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram97_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram98_run (by decide +kernel)

private def box12133_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram97_right.bind (run row12133Orientation.signs 32 0x72a1a271a251218021308210321072b682a551a421b35172b7a1a271ba51b231803132402140213054b8b19872b6b38442b35183814343b1b7a1b5a1ba71ba51b751b731b231b580324042105398b198ba859384918451834083a84184318031))).map Grid.toRows)
private def box12133_3_gram99_run0 : Option (Grid 12) := box12133_3_gram99_run0Rows.map Grid.ofRows
private theorem box12133_3_gram99_run0_eq : (box12133_3_gram97_right.bind (run row12133Orientation.signs 32 0x72a1a271a251218021308210321072b682a551a421b35172b7a1a271ba51b231803132402140213054b8b19872b6b38442b35183814343b1b7a1b5a1ba71ba51b751b731b231b580324042105398b198ba859384918451834083a84184318031)) = box12133_3_gram99_run0 := by decide +kernel

private def box12133_3_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram99_run0.bind (run row12133Orientation.signs 16 0x72a1a271a251218021308210321072b682a551a421b35172b7a1a271ba51b231))).map Grid.toRows)
private def box12133_3_gram99_run32 : Option (Grid 12) := box12133_3_gram99_run32Rows.map Grid.ofRows
private theorem box12133_3_gram99_run32_eq : (box12133_3_gram99_run0.bind (run row12133Orientation.signs 16 0x72a1a271a251218021308210321072b682a551a421b35172b7a1a271ba51b231)) = box12133_3_gram99_run32 := by decide +kernel

private theorem box12133_3_gram99_run : box12133_3_gram97_right.bind (run row12133Orientation.signs 48 0x72a1a271a251218021308210321072b682a551a421b35172b7a1a271ba51b231803132402140213054b8b19872b6b38442b35183814343b1b7a1b5a1ba71ba51b751b731b231b580324042105398b198ba859384918451834083a84184318031) = box12133_3_gram99_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0x72a1a271a251218021308210321072b682a551a421b35172b7a1a271ba51b231803132402140213054b8b19872b6b38442b35183814343b1b7a1b5a1ba71ba51b751b731b231b580324042105398b198ba859384918451834083a84184318031 box12133_3_gram99_run0_eq (box12133_3_gram99_run32_eq)

def box12133_3_gram99 : Tree 12 := .close 48 0x72a1a271a251218021308210321072b682a551a421b35172b7a1a271ba51b231803132402140213054b8b19872b6b38442b35183814343b1b7a1b5a1ba71ba51b751b731b231b580324042105398b198ba859384918451834083a84184318031
private theorem box12133_3_gram99_checked : box12133_3_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram97_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram99_run (by decide +kernel)

def box12133_3_gram97 : Tree 12 := .split 23 0x75a142a551a454b8b580b04340315398b38493845183814343b1b198ba84b384b184814343b18031b498b198b384 1 8 (171459166708338) box12133_3_gram98 box12133_3_gram99
private theorem box12133_3_gram97_checked : box12133_3_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram95_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram97_run box12133_3_gram97_left_eq box12133_3_gram97_right_eq box12133_3_gram98_checked box12133_3_gram99_checked

def box12133_3_gram95 : Tree 12 := .split 1 0x42a1 4 8 (43269631292484) box12133_3_gram96 box12133_3_gram97
private theorem box12133_3_gram95_checked : box12133_3_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram94_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram95_run box12133_3_gram95_left_eq box12133_3_gram95_right_eq box12133_3_gram96_checked box12133_3_gram97_checked

private theorem box12133_3_gram100_run : box12133_3_gram94_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram94_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram94_right

private def box12133_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram94_right 0 0 4 8 (43269631292484) false).map Grid.toRows)
private def box12133_3_gram100_left : Option (Grid 12) := box12133_3_gram100_leftRows.map Grid.ofRows
private theorem box12133_3_gram100_left_eq : splitChild? row12133Orientation.signs box12133_3_gram94_right 0 0 4 8 (43269631292484) false = box12133_3_gram100_left := by decide +kernel

private def box12133_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram94_right 0 0 4 8 (43269631292484) true).map Grid.toRows)
private def box12133_3_gram100_right : Option (Grid 12) := box12133_3_gram100_rightRows.map Grid.ofRows
private theorem box12133_3_gram100_right_eq : splitChild? row12133Orientation.signs box12133_3_gram94_right 0 0 4 8 (43269631292484) true = box12133_3_gram100_right := by decide +kernel

private def box12133_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram100_left.bind (run row12133Orientation.signs 22 0xb052b2a1b5815081a251803151a951b8b198b0985098ba8551a48143a941a8419031803154b8b49893849184))).map Grid.toRows)
private def box12133_3_gram101_run0 : Option (Grid 12) := box12133_3_gram101_run0Rows.map Grid.ofRows
private theorem box12133_3_gram101_run0_eq : (box12133_3_gram100_left.bind (run row12133Orientation.signs 22 0xb052b2a1b5815081a251803151a951b8b198b0985098ba8551a48143a941a8419031803154b8b49893849184)) = box12133_3_gram101_run0 := by decide +kernel

private theorem box12133_3_gram101_run : box12133_3_gram100_left.bind (run row12133Orientation.signs 22 0xb052b2a1b5815081a251803151a951b8b198b0985098ba8551a48143a941a8419031803154b8b49893849184) = box12133_3_gram101_run0 :=
  box12133_3_gram101_run0_eq

def box12133_3_gram101 : Tree 12 := .close 22 0xb052b2a1b5815081a251803151a951b8b198b0985098ba8551a48143a941a8419031803154b8b49893849184
private theorem box12133_3_gram101_checked : box12133_3_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram100_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram101_run (by decide +kernel)

private def box12133_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram100_right.bind (run row12133Orientation.signs 27 0x108551a454b8b5a1ba41b580b198ba8551a4ba94b18451838143b04343b1a9414031b58054b8b4985398b198b3849384b0844381a841))).map Grid.toRows)
private def box12133_3_gram102_run0 : Option (Grid 12) := box12133_3_gram102_run0Rows.map Grid.ofRows
private theorem box12133_3_gram102_run0_eq : (box12133_3_gram100_right.bind (run row12133Orientation.signs 27 0x108551a454b8b5a1ba41b580b198ba8551a4ba94b18451838143b04343b1a9414031b58054b8b4985398b198b3849384b0844381a841)) = box12133_3_gram102_run0 := by decide +kernel

private theorem box12133_3_gram102_run : box12133_3_gram100_right.bind (run row12133Orientation.signs 27 0x108551a454b8b5a1ba41b580b198ba8551a4ba94b18451838143b04343b1a9414031b58054b8b4985398b198b3849384b0844381a841) = box12133_3_gram102_run0 :=
  box12133_3_gram102_run0_eq

def box12133_3_gram102 : Tree 12 := .close 27 0x108551a454b8b5a1ba41b580b198ba8551a4ba94b18451838143b04343b1a9414031b58054b8b4985398b198b3849384b0844381a841
private theorem box12133_3_gram102_checked : box12133_3_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram100_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram102_run (by decide +kernel)

def box12133_3_gram100 : Tree 12 := .split 0 0x0 4 8 (43269631292484) box12133_3_gram101 box12133_3_gram102
private theorem box12133_3_gram100_checked : box12133_3_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram94_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram100_run box12133_3_gram100_left_eq box12133_3_gram100_right_eq box12133_3_gram101_checked box12133_3_gram102_checked

def box12133_3_gram94 : Tree 12 := .split 14 0x8143938143814081b580b0848143438180314031b498918481434381 1 10 (40382935357842) box12133_3_gram95 box12133_3_gram100
private theorem box12133_3_gram94_checked : box12133_3_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram93_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram94_run box12133_3_gram94_left_eq box12133_3_gram94_right_eq box12133_3_gram95_checked box12133_3_gram100_checked

private def box12133_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram93_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_3_gram103_run0 : Option (Grid 12) := box12133_3_gram103_run0Rows.map Grid.ofRows
private theorem box12133_3_gram103_run0_eq : (box12133_3_gram93_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_3_gram103_run0 := by decide +kernel

private theorem box12133_3_gram103_run : box12133_3_gram93_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_3_gram103_run0 :=
  box12133_3_gram103_run0_eq

private def box12133_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram103_run0 0 0 1 10 (40382935357842) false).map Grid.toRows)
private def box12133_3_gram103_left : Option (Grid 12) := box12133_3_gram103_leftRows.map Grid.ofRows
private theorem box12133_3_gram103_left_eq : splitChild? row12133Orientation.signs box12133_3_gram103_run0 0 0 1 10 (40382935357842) false = box12133_3_gram103_left := by decide +kernel

private def box12133_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram103_run0 0 0 1 10 (40382935357842) true).map Grid.toRows)
private def box12133_3_gram103_right : Option (Grid 12) := box12133_3_gram103_rightRows.map Grid.ofRows
private theorem box12133_3_gram103_right_eq : splitChild? row12133Orientation.signs box12133_3_gram103_run0 0 0 1 10 (40382935357842) true = box12133_3_gram103_right := by decide +kernel

private def box12133_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram103_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_3_gram104_run0 : Option (Grid 12) := box12133_3_gram104_run0Rows.map Grid.ofRows
private theorem box12133_3_gram104_run0_eq : (box12133_3_gram103_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_3_gram104_run0 := by decide +kernel

private theorem box12133_3_gram104_run : box12133_3_gram103_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_3_gram104_run0 :=
  box12133_3_gram104_run0_eq

private def box12133_3_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram104_run0 0 0 1 8 (182293738467435) false).map Grid.toRows)
private def box12133_3_gram104_left : Option (Grid 12) := box12133_3_gram104_leftRows.map Grid.ofRows
private theorem box12133_3_gram104_left_eq : splitChild? row12133Orientation.signs box12133_3_gram104_run0 0 0 1 8 (182293738467435) false = box12133_3_gram104_left := by decide +kernel

private def box12133_3_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram104_run0 0 0 1 8 (182293738467435) true).map Grid.toRows)
private def box12133_3_gram104_right : Option (Grid 12) := box12133_3_gram104_rightRows.map Grid.ofRows
private theorem box12133_3_gram104_right_eq : splitChild? row12133Orientation.signs box12133_3_gram104_run0 0 0 1 8 (182293738467435) true = box12133_3_gram104_right := by decide +kernel

private def box12133_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram104_left.bind (run row12133Orientation.signs 7 0x75a197b451835398938443818031))).map Grid.toRows)
private def box12133_3_gram105_run0 : Option (Grid 12) := box12133_3_gram105_run0Rows.map Grid.ofRows
private theorem box12133_3_gram105_run0_eq : (box12133_3_gram104_left.bind (run row12133Orientation.signs 7 0x75a197b451835398938443818031)) = box12133_3_gram105_run0 := by decide +kernel

private theorem box12133_3_gram105_run : box12133_3_gram104_left.bind (run row12133Orientation.signs 7 0x75a197b451835398938443818031) = box12133_3_gram105_run0 :=
  box12133_3_gram105_run0_eq

private def box12133_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram105_run0 0 0 4 8 (77893725011204) false).map Grid.toRows)
private def box12133_3_gram105_left : Option (Grid 12) := box12133_3_gram105_leftRows.map Grid.ofRows
private theorem box12133_3_gram105_left_eq : splitChild? row12133Orientation.signs box12133_3_gram105_run0 0 0 4 8 (77893725011204) false = box12133_3_gram105_left := by decide +kernel

private def box12133_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram105_run0 0 0 4 8 (77893725011204) true).map Grid.toRows)
private def box12133_3_gram105_right : Option (Grid 12) := box12133_3_gram105_rightRows.map Grid.ofRows
private theorem box12133_3_gram105_right_eq : splitChild? row12133Orientation.signs box12133_3_gram105_run0 0 0 4 8 (77893725011204) true = box12133_3_gram105_right := by decide +kernel

private def box12133_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram105_left.bind (run row12133Orientation.signs 32 0x9430931090b880b49384908440b3b06243b1b271b731b13072b660b3b043b062b7a1b271ba5172b6ba8563b4b38460b35183b243b04343b1a871b571b751903140315398879563b4b3849384518343b175a1ba719751b731539864a7ba84b3849384b184518374b143b1b73164b9b4985398b198b384938491844381a841))).map Grid.toRows)
private def box12133_3_gram106_run0 : Option (Grid 12) := box12133_3_gram106_run0Rows.map Grid.ofRows
private theorem box12133_3_gram106_run0_eq : (box12133_3_gram105_left.bind (run row12133Orientation.signs 32 0x9430931090b880b49384908440b3b06243b1b271b731b13072b660b3b043b062b7a1b271ba5172b6ba8563b4b38460b35183b243b04343b1a871b571b751903140315398879563b4b3849384518343b175a1ba719751b731539864a7ba84b3849384b184518374b143b1b73164b9b4985398b198b384938491844381a841)) = box12133_3_gram106_run0 := by decide +kernel

private def box12133_3_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram106_run0.bind (run row12133Orientation.signs 31 0x9430931090b880b49384908440b3b06243b1b271b731b13072b660b3b043b062b7a1b271ba5172b6ba8563b4b38460b35183b243b04343b1a871b571b751))).map Grid.toRows)
private def box12133_3_gram106_run32 : Option (Grid 12) := box12133_3_gram106_run32Rows.map Grid.ofRows
private theorem box12133_3_gram106_run32_eq : (box12133_3_gram106_run0.bind (run row12133Orientation.signs 31 0x9430931090b880b49384908440b3b06243b1b271b731b13072b660b3b043b062b7a1b271ba5172b6ba8563b4b38460b35183b243b04343b1a871b571b751)) = box12133_3_gram106_run32 := by decide +kernel

private theorem box12133_3_gram106_run : box12133_3_gram105_left.bind (run row12133Orientation.signs 63 0x9430931090b880b49384908440b3b06243b1b271b731b13072b660b3b043b062b7a1b271ba5172b6ba8563b4b38460b35183b243b04343b1a871b571b751903140315398879563b4b3849384518343b175a1ba719751b731539864a7ba84b3849384b184518374b143b1b73164b9b4985398b198b384938491844381a841) = box12133_3_gram106_run32 :=
  run_from_eq row12133Orientation.signs 32 31 0x9430931090b880b49384908440b3b06243b1b271b731b13072b660b3b043b062b7a1b271ba5172b6ba8563b4b38460b35183b243b04343b1a871b571b751903140315398879563b4b3849384518343b175a1ba719751b731539864a7ba84b3849384b184518374b143b1b73164b9b4985398b198b384938491844381a841 box12133_3_gram106_run0_eq (box12133_3_gram106_run32_eq)

def box12133_3_gram106 : Tree 12 := .close 63 0x9430931090b880b49384908440b3b06243b1b271b731b13072b660b3b043b062b7a1b271ba5172b6ba8563b4b38460b35183b243b04343b1a871b571b751903140315398879563b4b3849384518343b175a1ba719751b731539864a7ba84b3849384b184518374b143b1b73164b9b4985398b198b384938491844381a841
private theorem box12133_3_gram106_checked : box12133_3_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram105_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram106_run (by decide +kernel)

private def box12133_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram105_right.bind (run row12133Orientation.signs 24 0xb3212130321021b772b6b7a6b7a1ba71b271ba51a6b772b6b7a6b384b7a1b5a1b2a1ba71ba41b731b498b198ba849184))).map Grid.toRows)
private def box12133_3_gram107_run0 : Option (Grid 12) := box12133_3_gram107_run0Rows.map Grid.ofRows
private theorem box12133_3_gram107_run0_eq : (box12133_3_gram105_right.bind (run row12133Orientation.signs 24 0xb3212130321021b772b6b7a6b7a1ba71b271ba51a6b772b6b7a6b384b7a1b5a1b2a1ba71ba41b731b498b198ba849184)) = box12133_3_gram107_run0 := by decide +kernel

private theorem box12133_3_gram107_run : box12133_3_gram105_right.bind (run row12133Orientation.signs 24 0xb3212130321021b772b6b7a6b7a1ba71b271ba51a6b772b6b7a6b384b7a1b5a1b2a1ba71ba41b731b498b198ba849184) = box12133_3_gram107_run0 :=
  box12133_3_gram107_run0_eq

def box12133_3_gram107 : Tree 12 := .close 24 0xb3212130321021b772b6b7a6b7a1ba71b271ba51a6b772b6b7a6b384b7a1b5a1b2a1ba71ba41b731b498b198ba849184
private theorem box12133_3_gram107_checked : box12133_3_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram105_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram107_run (by decide +kernel)

def box12133_3_gram105 : Tree 12 := .split 7 0x75a197b451835398938443818031 4 8 (77893725011204) box12133_3_gram106 box12133_3_gram107
private theorem box12133_3_gram105_checked : box12133_3_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram104_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram105_run box12133_3_gram105_left_eq box12133_3_gram105_right_eq box12133_3_gram106_checked box12133_3_gram107_checked

private def box12133_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram104_right.bind (run row12133Orientation.signs 7 0x403143b1b1989184408343818031))).map Grid.toRows)
private def box12133_3_gram108_run0 : Option (Grid 12) := box12133_3_gram108_run0Rows.map Grid.ofRows
private theorem box12133_3_gram108_run0_eq : (box12133_3_gram104_right.bind (run row12133Orientation.signs 7 0x403143b1b1989184408343818031)) = box12133_3_gram108_run0 := by decide +kernel

private theorem box12133_3_gram108_run : box12133_3_gram104_right.bind (run row12133Orientation.signs 7 0x403143b1b1989184408343818031) = box12133_3_gram108_run0 :=
  box12133_3_gram108_run0_eq

private def box12133_3_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram108_run0 0 0 4 8 (77893725011204) false).map Grid.toRows)
private def box12133_3_gram108_left : Option (Grid 12) := box12133_3_gram108_leftRows.map Grid.ofRows
private theorem box12133_3_gram108_left_eq : splitChild? row12133Orientation.signs box12133_3_gram108_run0 0 0 4 8 (77893725011204) false = box12133_3_gram108_left := by decide +kernel

private def box12133_3_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram108_run0 0 0 4 8 (77893725011204) true).map Grid.toRows)
private def box12133_3_gram108_right : Option (Grid 12) := box12133_3_gram108_rightRows.map Grid.ofRows
private theorem box12133_3_gram108_right_eq : splitChild? row12133Orientation.signs box12133_3_gram108_run0 0 0 4 8 (77893725011204) true = box12133_3_gram108_right := by decide +kernel

private def box12133_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram108_left.bind (run row12133Orientation.signs 24 0xb06260323241b2312140213042b3b04332404210b19842b3814340313240b384408343b18031b498b198b384b1848143))).map Grid.toRows)
private def box12133_3_gram109_run0 : Option (Grid 12) := box12133_3_gram109_run0Rows.map Grid.ofRows
private theorem box12133_3_gram109_run0_eq : (box12133_3_gram108_left.bind (run row12133Orientation.signs 24 0xb06260323241b2312140213042b3b04332404210b19842b3814340313240b384408343b18031b498b198b384b1848143)) = box12133_3_gram109_run0 := by decide +kernel

private theorem box12133_3_gram109_run : box12133_3_gram108_left.bind (run row12133Orientation.signs 24 0xb06260323241b2312140213042b3b04332404210b19842b3814340313240b384408343b18031b498b198b384b1848143) = box12133_3_gram109_run0 :=
  box12133_3_gram109_run0_eq

def box12133_3_gram109 : Tree 12 := .close 24 0xb06260323241b2312140213042b3b04332404210b19842b3814340313240b384408343b18031b498b198b384b1848143
private theorem box12133_3_gram109_checked : box12133_3_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram108_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram109_run (by decide +kernel)

private def box12133_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram108_right.bind (run row12133Orientation.signs 32 0x5183a073b243a3414031421054b853983295938470b3b593b04343b140319580928053985098b3849384908443b190314031b3849384b18443b164b9b498b198b3849184))).map Grid.toRows)
private def box12133_3_gram110_run0 : Option (Grid 12) := box12133_3_gram110_run0Rows.map Grid.ofRows
private theorem box12133_3_gram110_run0_eq : (box12133_3_gram108_right.bind (run row12133Orientation.signs 32 0x5183a073b243a3414031421054b853983295938470b3b593b04343b140319580928053985098b3849384908443b190314031b3849384b18443b164b9b498b198b3849184)) = box12133_3_gram110_run0 := by decide +kernel

private def box12133_3_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram110_run0.bind (run row12133Orientation.signs 2 0x5183a073))).map Grid.toRows)
private def box12133_3_gram110_run32 : Option (Grid 12) := box12133_3_gram110_run32Rows.map Grid.ofRows
private theorem box12133_3_gram110_run32_eq : (box12133_3_gram110_run0.bind (run row12133Orientation.signs 2 0x5183a073)) = box12133_3_gram110_run32 := by decide +kernel

private theorem box12133_3_gram110_run : box12133_3_gram108_right.bind (run row12133Orientation.signs 34 0x5183a073b243a3414031421054b853983295938470b3b593b04343b140319580928053985098b3849384908443b190314031b3849384b18443b164b9b498b198b3849184) = box12133_3_gram110_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x5183a073b243a3414031421054b853983295938470b3b593b04343b140319580928053985098b3849384908443b190314031b3849384b18443b164b9b498b198b3849184 box12133_3_gram110_run0_eq (box12133_3_gram110_run32_eq)

private def box12133_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram110_run32 0 0 1 10 (28605600257242) false).map Grid.toRows)
private def box12133_3_gram110_left : Option (Grid 12) := box12133_3_gram110_leftRows.map Grid.ofRows
private theorem box12133_3_gram110_left_eq : splitChild? row12133Orientation.signs box12133_3_gram110_run32 0 0 1 10 (28605600257242) false = box12133_3_gram110_left := by decide +kernel

private def box12133_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram110_run32 0 0 1 10 (28605600257242) true).map Grid.toRows)
private def box12133_3_gram110_right : Option (Grid 12) := box12133_3_gram110_rightRows.map Grid.ofRows
private theorem box12133_3_gram110_right_eq : splitChild? row12133Orientation.signs box12133_3_gram110_run32 0 0 1 10 (28605600257242) true = box12133_3_gram110_right := by decide +kernel

private def box12133_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram110_left.bind (run row12133Orientation.signs 17 0xb062b24040b36073b06263b4607364a763b470a1743064a7a07374a170a1a341a041))).map Grid.toRows)
private def box12133_3_gram111_run0 : Option (Grid 12) := box12133_3_gram111_run0Rows.map Grid.ofRows
private theorem box12133_3_gram111_run0_eq : (box12133_3_gram110_left.bind (run row12133Orientation.signs 17 0xb062b24040b36073b06263b4607364a763b470a1743064a7a07374a170a1a341a041)) = box12133_3_gram111_run0 := by decide +kernel

private theorem box12133_3_gram111_run : box12133_3_gram110_left.bind (run row12133Orientation.signs 17 0xb062b24040b36073b06263b4607364a763b470a1743064a7a07374a170a1a341a041) = box12133_3_gram111_run0 :=
  box12133_3_gram111_run0_eq

def box12133_3_gram111 : Tree 12 := .close 17 0xb062b24040b36073b06263b4607364a763b470a1743064a7a07374a170a1a341a041
private theorem box12133_3_gram111_checked : box12133_3_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram110_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram111_run (by decide +kernel)

private def box12133_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram110_right.bind (run row12133Orientation.signs 18 0xb07670b3b043607243b1b7a1b73172b6ba85a8b4b1a470b3b7a1ba51ba8551a4ba84a841))).map Grid.toRows)
private def box12133_3_gram112_run0 : Option (Grid 12) := box12133_3_gram112_run0Rows.map Grid.ofRows
private theorem box12133_3_gram112_run0_eq : (box12133_3_gram110_right.bind (run row12133Orientation.signs 18 0xb07670b3b043607243b1b7a1b73172b6ba85a8b4b1a470b3b7a1ba51ba8551a4ba84a841)) = box12133_3_gram112_run0 := by decide +kernel

private theorem box12133_3_gram112_run : box12133_3_gram110_right.bind (run row12133Orientation.signs 18 0xb07670b3b043607243b1b7a1b73172b6ba85a8b4b1a470b3b7a1ba51ba8551a4ba84a841) = box12133_3_gram112_run0 :=
  box12133_3_gram112_run0_eq

def box12133_3_gram112 : Tree 12 := .close 18 0xb07670b3b043607243b1b7a1b73172b6ba85a8b4b1a470b3b7a1ba51ba8551a4ba84a841
private theorem box12133_3_gram112_checked : box12133_3_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram110_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram112_run (by decide +kernel)

def box12133_3_gram110 : Tree 12 := .split 34 0x5183a073b243a3414031421054b853983295938470b3b593b04343b140319580928053985098b3849384908443b190314031b3849384b18443b164b9b498b198b3849184 1 10 (28605600257242) box12133_3_gram111 box12133_3_gram112
private theorem box12133_3_gram110_checked : box12133_3_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram108_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram110_run box12133_3_gram110_left_eq box12133_3_gram110_right_eq box12133_3_gram111_checked box12133_3_gram112_checked

def box12133_3_gram108 : Tree 12 := .split 7 0x403143b1b1989184408343818031 4 8 (77893725011204) box12133_3_gram109 box12133_3_gram110
private theorem box12133_3_gram108_checked : box12133_3_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram104_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram108_run box12133_3_gram108_left_eq box12133_3_gram108_right_eq box12133_3_gram109_checked box12133_3_gram110_checked

def box12133_3_gram104 : Tree 12 := .split 1 0x42a1 1 8 (182293738467435) box12133_3_gram105 box12133_3_gram108
private theorem box12133_3_gram104_checked : box12133_3_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram103_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram104_run box12133_3_gram104_left_eq box12133_3_gram104_right_eq box12133_3_gram105_checked box12133_3_gram108_checked

private theorem box12133_3_gram113_run : box12133_3_gram103_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram103_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram103_right

private def box12133_3_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram103_right 0 0 1 8 (182293738467435) false).map Grid.toRows)
private def box12133_3_gram113_left : Option (Grid 12) := box12133_3_gram113_leftRows.map Grid.ofRows
private theorem box12133_3_gram113_left_eq : splitChild? row12133Orientation.signs box12133_3_gram103_right 0 0 1 8 (182293738467435) false = box12133_3_gram113_left := by decide +kernel

private def box12133_3_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram103_right 0 0 1 8 (182293738467435) true).map Grid.toRows)
private def box12133_3_gram113_right : Option (Grid 12) := box12133_3_gram113_rightRows.map Grid.ofRows
private theorem box12133_3_gram113_right_eq : splitChild? row12133Orientation.signs box12133_3_gram103_right 0 0 1 8 (182293738467435) true = box12133_3_gram113_right := by decide +kernel

private def box12133_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram113_left.bind (run row12133Orientation.signs 7 0xb580b08451834031539893844381))).map Grid.toRows)
private def box12133_3_gram114_run0 : Option (Grid 12) := box12133_3_gram114_run0Rows.map Grid.ofRows
private theorem box12133_3_gram114_run0_eq : (box12133_3_gram113_left.bind (run row12133Orientation.signs 7 0xb580b08451834031539893844381)) = box12133_3_gram114_run0 := by decide +kernel

private theorem box12133_3_gram114_run : box12133_3_gram113_left.bind (run row12133Orientation.signs 7 0xb580b08451834031539893844381) = box12133_3_gram114_run0 :=
  box12133_3_gram114_run0_eq

private def box12133_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram114_run0 0 0 4 8 (77893725011204) false).map Grid.toRows)
private def box12133_3_gram114_left : Option (Grid 12) := box12133_3_gram114_leftRows.map Grid.ofRows
private theorem box12133_3_gram114_left_eq : splitChild? row12133Orientation.signs box12133_3_gram114_run0 0 0 4 8 (77893725011204) false = box12133_3_gram114_left := by decide +kernel

private def box12133_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram114_run0 0 0 4 8 (77893725011204) true).map Grid.toRows)
private def box12133_3_gram114_right : Option (Grid 12) := box12133_3_gram114_rightRows.map Grid.ofRows
private theorem box12133_3_gram114_right_eq : splitChild? row12133Orientation.signs box12133_3_gram114_run0 0 0 4 8 (77893725011204) true = box12133_3_gram114_right := by decide +kernel

private def box12133_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram114_left.bind (run row12133Orientation.signs 31 0xb1a4b1a2b2a1ba51a251b1a451a45183ba5154b85398ba8551a49384b1845483518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841))).map Grid.toRows)
private def box12133_3_gram115_run0 : Option (Grid 12) := box12133_3_gram115_run0Rows.map Grid.ofRows
private theorem box12133_3_gram115_run0_eq : (box12133_3_gram114_left.bind (run row12133Orientation.signs 31 0xb1a4b1a2b2a1ba51a251b1a451a45183ba5154b85398ba8551a49384b1845483518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841)) = box12133_3_gram115_run0 := by decide +kernel

private theorem box12133_3_gram115_run : box12133_3_gram114_left.bind (run row12133Orientation.signs 31 0xb1a4b1a2b2a1ba51a251b1a451a45183ba5154b85398ba8551a49384b1845483518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841) = box12133_3_gram115_run0 :=
  box12133_3_gram115_run0_eq

def box12133_3_gram115 : Tree 12 := .close 31 0xb1a4b1a2b2a1ba51a251b1a451a45183ba5154b85398ba8551a49384b1845483518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841
private theorem box12133_3_gram115_checked : box12133_3_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram114_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram115_run (by decide +kernel)

private def box12133_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram114_right.bind (run row12133Orientation.signs 20 0xb3212130321021b772b6b7a6b1a4b7a1a6b7ba85b384b5a1b2a1ba41b498b198ba85ba849184a841))).map Grid.toRows)
private def box12133_3_gram116_run0 : Option (Grid 12) := box12133_3_gram116_run0Rows.map Grid.ofRows
private theorem box12133_3_gram116_run0_eq : (box12133_3_gram114_right.bind (run row12133Orientation.signs 20 0xb3212130321021b772b6b7a6b1a4b7a1a6b7ba85b384b5a1b2a1ba41b498b198ba85ba849184a841)) = box12133_3_gram116_run0 := by decide +kernel

private theorem box12133_3_gram116_run : box12133_3_gram114_right.bind (run row12133Orientation.signs 20 0xb3212130321021b772b6b7a6b1a4b7a1a6b7ba85b384b5a1b2a1ba41b498b198ba85ba849184a841) = box12133_3_gram116_run0 :=
  box12133_3_gram116_run0_eq

def box12133_3_gram116 : Tree 12 := .close 20 0xb3212130321021b772b6b7a6b1a4b7a1a6b7ba85b384b5a1b2a1ba41b498b198ba85ba849184a841
private theorem box12133_3_gram116_checked : box12133_3_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram114_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram116_run (by decide +kernel)

def box12133_3_gram114 : Tree 12 := .split 7 0xb580b08451834031539893844381 4 8 (77893725011204) box12133_3_gram115 box12133_3_gram116
private theorem box12133_3_gram114_checked : box12133_3_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram113_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram114_run box12133_3_gram114_left_eq box12133_3_gram114_right_eq box12133_3_gram115_checked box12133_3_gram116_checked

private def box12133_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram113_right.bind (run row12133Orientation.signs 13 0x51a454b8b580b043403143b1b38443b1b198b384918443818031))).map Grid.toRows)
private def box12133_3_gram117_run0 : Option (Grid 12) := box12133_3_gram117_run0Rows.map Grid.ofRows
private theorem box12133_3_gram117_run0_eq : (box12133_3_gram113_right.bind (run row12133Orientation.signs 13 0x51a454b8b580b043403143b1b38443b1b198b384918443818031)) = box12133_3_gram117_run0 := by decide +kernel

private theorem box12133_3_gram117_run : box12133_3_gram113_right.bind (run row12133Orientation.signs 13 0x51a454b8b580b043403143b1b38443b1b198b384918443818031) = box12133_3_gram117_run0 :=
  box12133_3_gram117_run0_eq

private def box12133_3_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram117_run0 0 0 4 8 (77893725011204) false).map Grid.toRows)
private def box12133_3_gram117_left : Option (Grid 12) := box12133_3_gram117_leftRows.map Grid.ofRows
private theorem box12133_3_gram117_left_eq : splitChild? row12133Orientation.signs box12133_3_gram117_run0 0 0 4 8 (77893725011204) false = box12133_3_gram117_left := by decide +kernel

private def box12133_3_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram117_run0 0 0 4 8 (77893725011204) true).map Grid.toRows)
private def box12133_3_gram117_right : Option (Grid 12) := box12133_3_gram117_rightRows.map Grid.ofRows
private theorem box12133_3_gram117_right_eq : splitChild? row12133Orientation.signs box12133_3_gram117_run0 0 0 4 8 (77893725011204) true = box12133_3_gram117_right := by decide +kernel

private def box12133_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram117_left.bind (run row12133Orientation.signs 23 0x81b991b8b1a5ba8551a45183814343b1b5a1ba41a84154b8b4985398b1985198ba85ba84b384938491848143a841))).map Grid.toRows)
private def box12133_3_gram118_run0 : Option (Grid 12) := box12133_3_gram118_run0Rows.map Grid.ofRows
private theorem box12133_3_gram118_run0_eq : (box12133_3_gram117_left.bind (run row12133Orientation.signs 23 0x81b991b8b1a5ba8551a45183814343b1b5a1ba41a84154b8b4985398b1985198ba85ba84b384938491848143a841)) = box12133_3_gram118_run0 := by decide +kernel

private theorem box12133_3_gram118_run : box12133_3_gram117_left.bind (run row12133Orientation.signs 23 0x81b991b8b1a5ba8551a45183814343b1b5a1ba41a84154b8b4985398b1985198ba85ba84b384938491848143a841) = box12133_3_gram118_run0 :=
  box12133_3_gram118_run0_eq

def box12133_3_gram118 : Tree 12 := .close 23 0x81b991b8b1a5ba8551a45183814343b1b5a1ba41a84154b8b4985398b1985198ba85ba84b384938491848143a841
private theorem box12133_3_gram118_checked : box12133_3_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram117_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram118_run (by decide +kernel)

private def box12133_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram117_right.bind (run row12133Orientation.signs 20 0x54ba54b8ba85a8b4b5a154a1ba41ba85a8b4b1a4b5935183b4985398b198ba85ba8493849184a841))).map Grid.toRows)
private def box12133_3_gram119_run0 : Option (Grid 12) := box12133_3_gram119_run0Rows.map Grid.ofRows
private theorem box12133_3_gram119_run0_eq : (box12133_3_gram117_right.bind (run row12133Orientation.signs 20 0x54ba54b8ba85a8b4b5a154a1ba41ba85a8b4b1a4b5935183b4985398b198ba85ba8493849184a841)) = box12133_3_gram119_run0 := by decide +kernel

private theorem box12133_3_gram119_run : box12133_3_gram117_right.bind (run row12133Orientation.signs 20 0x54ba54b8ba85a8b4b5a154a1ba41ba85a8b4b1a4b5935183b4985398b198ba85ba8493849184a841) = box12133_3_gram119_run0 :=
  box12133_3_gram119_run0_eq

def box12133_3_gram119 : Tree 12 := .close 20 0x54ba54b8ba85a8b4b5a154a1ba41ba85a8b4b1a4b5935183b4985398b198ba85ba8493849184a841
private theorem box12133_3_gram119_checked : box12133_3_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram117_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram119_run (by decide +kernel)

def box12133_3_gram117 : Tree 12 := .split 13 0x51a454b8b580b043403143b1b38443b1b198b384918443818031 4 8 (77893725011204) box12133_3_gram118 box12133_3_gram119
private theorem box12133_3_gram117_checked : box12133_3_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram113_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram117_run box12133_3_gram117_left_eq box12133_3_gram117_right_eq box12133_3_gram118_checked box12133_3_gram119_checked

def box12133_3_gram113 : Tree 12 := .split 0 0x0 1 8 (182293738467435) box12133_3_gram114 box12133_3_gram117
private theorem box12133_3_gram113_checked : box12133_3_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram103_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram113_run box12133_3_gram113_left_eq box12133_3_gram113_right_eq box12133_3_gram114_checked box12133_3_gram117_checked

def box12133_3_gram103 : Tree 12 := .split 1 0xb498 1 10 (40382935357842) box12133_3_gram104 box12133_3_gram113
private theorem box12133_3_gram103_checked : box12133_3_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram93_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram103_run box12133_3_gram103_left_eq box12133_3_gram103_right_eq box12133_3_gram104_checked box12133_3_gram113_checked

def box12133_3_gram93 : Tree 12 := .split 1 0x8431 4 8 (60581678151844) box12133_3_gram94 box12133_3_gram103
theorem box12133_3_gram93_checked : box12133_3_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram61_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram93_run box12133_3_gram93_left_eq box12133_3_gram93_right_eq box12133_3_gram94_checked box12133_3_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
