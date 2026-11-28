module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram65_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_4_gram105_run0 : Option (Grid 12) := box12133_4_gram105_run0Rows.map Grid.ofRows
private theorem box12133_4_gram105_run0_eq : (box12133_4_gram65_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_4_gram105_run0 := by decide +kernel

private theorem box12133_4_gram105_run : box12133_4_gram65_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_4_gram105_run0 :=
  box12133_4_gram105_run0_eq

private def box12133_4_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram105_run0 0 0 4 8 (61383056090922) false).map Grid.toRows)
private def box12133_4_gram105_left : Option (Grid 12) := box12133_4_gram105_leftRows.map Grid.ofRows
private theorem box12133_4_gram105_left_eq : splitChild? row12133Orientation.signs box12133_4_gram105_run0 0 0 4 8 (61383056090922) false = box12133_4_gram105_left := by decide +kernel

private def box12133_4_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram105_run0 0 0 4 8 (61383056090922) true).map Grid.toRows)
private def box12133_4_gram105_right : Option (Grid 12) := box12133_4_gram105_rightRows.map Grid.ofRows
private theorem box12133_4_gram105_right_eq : splitChild? row12133Orientation.signs box12133_4_gram105_run0 0 0 4 8 (61383056090922) true = box12133_4_gram105_right := by decide +kernel

private def box12133_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram105_left.bind (run row12133Orientation.signs 16 0xb5805398938181434381b03180318143438181434381b498b198918481434381))).map Grid.toRows)
private def box12133_4_gram106_run0 : Option (Grid 12) := box12133_4_gram106_run0Rows.map Grid.ofRows
private theorem box12133_4_gram106_run0_eq : (box12133_4_gram105_left.bind (run row12133Orientation.signs 16 0xb5805398938181434381b03180318143438181434381b498b198918481434381)) = box12133_4_gram106_run0 := by decide +kernel

private theorem box12133_4_gram106_run : box12133_4_gram105_left.bind (run row12133Orientation.signs 16 0xb5805398938181434381b03180318143438181434381b498b198918481434381) = box12133_4_gram106_run0 :=
  box12133_4_gram106_run0_eq

private def box12133_4_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram106_run0 0 0 1 10 (41371205271068) false).map Grid.toRows)
private def box12133_4_gram106_left : Option (Grid 12) := box12133_4_gram106_leftRows.map Grid.ofRows
private theorem box12133_4_gram106_left_eq : splitChild? row12133Orientation.signs box12133_4_gram106_run0 0 0 1 10 (41371205271068) false = box12133_4_gram106_left := by decide +kernel

private def box12133_4_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram106_run0 0 0 1 10 (41371205271068) true).map Grid.toRows)
private def box12133_4_gram106_right : Option (Grid 12) := box12133_4_gram106_rightRows.map Grid.ofRows
private theorem box12133_4_gram106_right_eq : splitChild? row12133Orientation.signs box12133_4_gram106_run0 0 0 1 10 (41371205271068) true = box12133_4_gram106_right := by decide +kernel

private def box12133_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram106_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_4_gram107_run0 : Option (Grid 12) := box12133_4_gram107_run0Rows.map Grid.ofRows
private theorem box12133_4_gram107_run0_eq : (box12133_4_gram106_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_4_gram107_run0 := by decide +kernel

private theorem box12133_4_gram107_run : box12133_4_gram106_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_4_gram107_run0 :=
  box12133_4_gram107_run0_eq

private def box12133_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram107_run0 0 0 4 8 (44079209973366) false).map Grid.toRows)
private def box12133_4_gram107_left : Option (Grid 12) := box12133_4_gram107_leftRows.map Grid.ofRows
private theorem box12133_4_gram107_left_eq : splitChild? row12133Orientation.signs box12133_4_gram107_run0 0 0 4 8 (44079209973366) false = box12133_4_gram107_left := by decide +kernel

private def box12133_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram107_run0 0 0 4 8 (44079209973366) true).map Grid.toRows)
private def box12133_4_gram107_right : Option (Grid 12) := box12133_4_gram107_rightRows.map Grid.ofRows
private theorem box12133_4_gram107_right_eq : splitChild? row12133Orientation.signs box12133_4_gram107_run0 0 0 4 8 (44079209973366) true = box12133_4_gram107_right := by decide +kernel

private def box12133_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram107_left.bind (run row12133Orientation.signs 32 0x207670b360b2b062b7a1ba51b231b0313240214021304210b19872b651a4b38442b360b3b4935183814343b1b7a19381ba51b231b031403132402130421054b85398b19842a5ba8551a4b3849384b493814343b19381408180314031324054b851b8b198b3849384b493814343b1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841))).map Grid.toRows)
private def box12133_4_gram108_run0 : Option (Grid 12) := box12133_4_gram108_run0Rows.map Grid.ofRows
private theorem box12133_4_gram108_run0_eq : (box12133_4_gram107_left.bind (run row12133Orientation.signs 32 0x207670b360b2b062b7a1ba51b231b0313240214021304210b19872b651a4b38442b360b3b4935183814343b1b7a19381ba51b231b031403132402130421054b85398b19842a5ba8551a4b3849384b493814343b19381408180314031324054b851b8b198b3849384b493814343b1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841)) = box12133_4_gram108_run0 := by decide +kernel

private def box12133_4_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram108_run0.bind (run row12133Orientation.signs 32 0x207670b360b2b062b7a1ba51b231b0313240214021304210b19872b651a4b38442b360b3b4935183814343b1b7a19381ba51b231b031403132402130421054b85398b19842a5ba8551a4b3849384b493814343b1))).map Grid.toRows)
private def box12133_4_gram108_run32 : Option (Grid 12) := box12133_4_gram108_run32Rows.map Grid.ofRows
private theorem box12133_4_gram108_run32_eq : (box12133_4_gram108_run0.bind (run row12133Orientation.signs 32 0x207670b360b2b062b7a1ba51b231b0313240214021304210b19872b651a4b38442b360b3b4935183814343b1b7a19381ba51b231b031403132402130421054b85398b19842a5ba8551a4b3849384b493814343b1)) = box12133_4_gram108_run32 := by decide +kernel

private def box12133_4_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram108_run32.bind (run row12133Orientation.signs 10 0x207670b360b2b062b7a1ba51b231b03132402140))).map Grid.toRows)
private def box12133_4_gram108_run64 : Option (Grid 12) := box12133_4_gram108_run64Rows.map Grid.ofRows
private theorem box12133_4_gram108_run64_eq : (box12133_4_gram108_run32.bind (run row12133Orientation.signs 10 0x207670b360b2b062b7a1ba51b231b03132402140)) = box12133_4_gram108_run64 := by decide +kernel

private theorem box12133_4_gram108_run : box12133_4_gram107_left.bind (run row12133Orientation.signs 74 0x207670b360b2b062b7a1ba51b231b0313240214021304210b19872b651a4b38442b360b3b4935183814343b1b7a19381ba51b231b031403132402130421054b85398b19842a5ba8551a4b3849384b493814343b19381408180314031324054b851b8b198b3849384b493814343b1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841) = box12133_4_gram108_run64 :=
  run_from_eq row12133Orientation.signs 32 42 0x207670b360b2b062b7a1ba51b231b0313240214021304210b19872b651a4b38442b360b3b4935183814343b1b7a19381ba51b231b031403132402130421054b85398b19842a5ba8551a4b3849384b493814343b19381408180314031324054b851b8b198b3849384b493814343b1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841 box12133_4_gram108_run0_eq (run_from_eq row12133Orientation.signs 32 10 0x207670b360b2b062b7a1ba51b231b0313240214021304210b19872b651a4b38442b360b3b4935183814343b1b7a19381ba51b231b031403132402130421054b85398b19842a5ba8551a4b3849384b493814343b1 box12133_4_gram108_run32_eq (box12133_4_gram108_run64_eq))

def box12133_4_gram108 : Tree 12 := .close 74 0x207670b360b2b062b7a1ba51b231b0313240214021304210b19872b651a4b38442b360b3b4935183814343b1b7a19381ba51b231b031403132402130421054b85398b19842a5ba8551a4b3849384b493814343b19381408180314031324054b851b8b198b3849384b493814343b1b5a193814081ba71ba41b7318031403151b8b498b398b198ba8493849184518381434381a841
private theorem box12133_4_gram108_checked : box12133_4_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram107_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram108_run (by decide +kernel)

private def box12133_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram107_right.bind (run row12133Orientation.signs 29 0x879575a1975142a551a475a154b8b5805183b04340315398b384938443b18031b19897b4ba84b384b184814343b1b498b198b384b18491844381))).map Grid.toRows)
private def box12133_4_gram109_run0 : Option (Grid 12) := box12133_4_gram109_run0Rows.map Grid.ofRows
private theorem box12133_4_gram109_run0_eq : (box12133_4_gram107_right.bind (run row12133Orientation.signs 29 0x879575a1975142a551a475a154b8b5805183b04340315398b384938443b18031b19897b4ba84b384b184814343b1b498b198b384b18491844381)) = box12133_4_gram109_run0 := by decide +kernel

private theorem box12133_4_gram109_run : box12133_4_gram107_right.bind (run row12133Orientation.signs 29 0x879575a1975142a551a475a154b8b5805183b04340315398b384938443b18031b19897b4ba84b384b184814343b1b498b198b384b18491844381) = box12133_4_gram109_run0 :=
  box12133_4_gram109_run0_eq

private def box12133_4_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram109_run0 0 0 1 8 (171981182162877) false).map Grid.toRows)
private def box12133_4_gram109_left : Option (Grid 12) := box12133_4_gram109_leftRows.map Grid.ofRows
private theorem box12133_4_gram109_left_eq : splitChild? row12133Orientation.signs box12133_4_gram109_run0 0 0 1 8 (171981182162877) false = box12133_4_gram109_left := by decide +kernel

private def box12133_4_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram109_run0 0 0 1 8 (171981182162877) true).map Grid.toRows)
private def box12133_4_gram109_right : Option (Grid 12) := box12133_4_gram109_rightRows.map Grid.ofRows
private theorem box12133_4_gram109_right_eq : splitChild? row12133Orientation.signs box12133_4_gram109_run0 0 0 1 8 (171981182162877) true = box12133_4_gram109_right := by decide +kernel

private def box12133_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram109_left.bind (run row12133Orientation.signs 32 0x7152713232b175a17251b3212130321072b651a421b3b23132402140213054b8b38442b343b1b7a1b5a1ba71ba51b751b731b58032404210b198ba85b0844081a871a8418031))).map Grid.toRows)
private def box12133_4_gram110_run0 : Option (Grid 12) := box12133_4_gram110_run0Rows.map Grid.ofRows
private theorem box12133_4_gram110_run0_eq : (box12133_4_gram109_left.bind (run row12133Orientation.signs 32 0x7152713232b175a17251b3212130321072b651a421b3b23132402140213054b8b38442b343b1b7a1b5a1ba71ba51b751b731b58032404210b198ba85b0844081a871a8418031)) = box12133_4_gram110_run0 := by decide +kernel

private def box12133_4_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram110_run0.bind (run row12133Orientation.signs 3 0x7152713232b1))).map Grid.toRows)
private def box12133_4_gram110_run32 : Option (Grid 12) := box12133_4_gram110_run32Rows.map Grid.ofRows
private theorem box12133_4_gram110_run32_eq : (box12133_4_gram110_run0.bind (run row12133Orientation.signs 3 0x7152713232b1)) = box12133_4_gram110_run32 := by decide +kernel

private theorem box12133_4_gram110_run : box12133_4_gram109_left.bind (run row12133Orientation.signs 35 0x7152713232b175a17251b3212130321072b651a421b3b23132402140213054b8b38442b343b1b7a1b5a1ba71ba51b751b731b58032404210b198ba85b0844081a871a8418031) = box12133_4_gram110_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x7152713232b175a17251b3212130321072b651a421b3b23132402140213054b8b38442b343b1b7a1b5a1ba71ba51b751b731b58032404210b198ba85b0844081a871a8418031 box12133_4_gram110_run0_eq (box12133_4_gram110_run32_eq)

def box12133_4_gram110 : Tree 12 := .close 35 0x7152713232b175a17251b3212130321072b651a421b3b23132402140213054b8b38442b343b1b7a1b5a1ba71ba51b751b731b58032404210b198ba85b0844081a871a8418031
private theorem box12133_4_gram110_checked : box12133_4_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram109_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram110_run (by decide +kernel)

private def box12133_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram109_right.bind (run row12133Orientation.signs 32 0x7152713232b175a172a1a271a2512130321072b651a421b35172b7a1ba51b731b23132402140213054b8b19872b6b38442b35183814343b1b7a1ba71ba51b751b731b231b58032404210b4985398b198ba859384918451834083a84184318031))).map Grid.toRows)
private def box12133_4_gram111_run0 : Option (Grid 12) := box12133_4_gram111_run0Rows.map Grid.ofRows
private theorem box12133_4_gram111_run0_eq : (box12133_4_gram109_right.bind (run row12133Orientation.signs 32 0x7152713232b175a172a1a271a2512130321072b651a421b35172b7a1ba51b731b23132402140213054b8b19872b6b38442b35183814343b1b7a1ba71ba51b751b731b231b58032404210b4985398b198ba859384918451834083a84184318031)) = box12133_4_gram111_run0 := by decide +kernel

private def box12133_4_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram111_run0.bind (run row12133Orientation.signs 16 0x7152713232b175a172a1a271a2512130321072b651a421b35172b7a1ba51b731))).map Grid.toRows)
private def box12133_4_gram111_run32 : Option (Grid 12) := box12133_4_gram111_run32Rows.map Grid.ofRows
private theorem box12133_4_gram111_run32_eq : (box12133_4_gram111_run0.bind (run row12133Orientation.signs 16 0x7152713232b175a172a1a271a2512130321072b651a421b35172b7a1ba51b731)) = box12133_4_gram111_run32 := by decide +kernel

private theorem box12133_4_gram111_run : box12133_4_gram109_right.bind (run row12133Orientation.signs 48 0x7152713232b175a172a1a271a2512130321072b651a421b35172b7a1ba51b731b23132402140213054b8b19872b6b38442b35183814343b1b7a1ba71ba51b751b731b231b58032404210b4985398b198ba859384918451834083a84184318031) = box12133_4_gram111_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0x7152713232b175a172a1a271a2512130321072b651a421b35172b7a1ba51b731b23132402140213054b8b19872b6b38442b35183814343b1b7a1ba71ba51b751b731b231b58032404210b4985398b198ba859384918451834083a84184318031 box12133_4_gram111_run0_eq (box12133_4_gram111_run32_eq)

def box12133_4_gram111 : Tree 12 := .close 48 0x7152713232b175a172a1a271a2512130321072b651a421b35172b7a1ba51b731b23132402140213054b8b19872b6b38442b35183814343b1b7a1ba71ba51b751b731b231b58032404210b4985398b198ba859384918451834083a84184318031
private theorem box12133_4_gram111_checked : box12133_4_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram109_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram111_run (by decide +kernel)

def box12133_4_gram109 : Tree 12 := .split 29 0x879575a1975142a551a475a154b8b5805183b04340315398b384938443b18031b19897b4ba84b384b184814343b1b498b198b384b18491844381 1 8 (171981182162877) box12133_4_gram110 box12133_4_gram111
private theorem box12133_4_gram109_checked : box12133_4_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram107_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram109_run box12133_4_gram109_left_eq box12133_4_gram109_right_eq box12133_4_gram110_checked box12133_4_gram111_checked

def box12133_4_gram107 : Tree 12 := .split 1 0x42a1 4 8 (44079209973366) box12133_4_gram108 box12133_4_gram109
private theorem box12133_4_gram107_checked : box12133_4_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram106_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram107_run box12133_4_gram107_left_eq box12133_4_gram107_right_eq box12133_4_gram108_checked box12133_4_gram109_checked

private theorem box12133_4_gram112_run : box12133_4_gram106_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram106_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram106_right

private def box12133_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram106_right 0 0 4 8 (44079209973366) false).map Grid.toRows)
private def box12133_4_gram112_left : Option (Grid 12) := box12133_4_gram112_leftRows.map Grid.ofRows
private theorem box12133_4_gram112_left_eq : splitChild? row12133Orientation.signs box12133_4_gram106_right 0 0 4 8 (44079209973366) false = box12133_4_gram112_left := by decide +kernel

private def box12133_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram106_right 0 0 4 8 (44079209973366) true).map Grid.toRows)
private def box12133_4_gram112_right : Option (Grid 12) := box12133_4_gram112_rightRows.map Grid.ofRows
private theorem box12133_4_gram112_right_eq : splitChild? row12133Orientation.signs box12133_4_gram106_right 0 0 4 8 (44079209973366) true = box12133_4_gram112_right := by decide +kernel

private def box12133_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram112_left.bind (run row12133Orientation.signs 20 0xb052b5815081b231b031803151a9b198509851a4b384814343b1a941903154b851b89384b1849184))).map Grid.toRows)
private def box12133_4_gram113_run0 : Option (Grid 12) := box12133_4_gram113_run0Rows.map Grid.ofRows
private theorem box12133_4_gram113_run0_eq : (box12133_4_gram112_left.bind (run row12133Orientation.signs 20 0xb052b5815081b231b031803151a9b198509851a4b384814343b1a941903154b851b89384b1849184)) = box12133_4_gram113_run0 := by decide +kernel

private theorem box12133_4_gram113_run : box12133_4_gram112_left.bind (run row12133Orientation.signs 20 0xb052b5815081b231b031803151a9b198509851a4b384814343b1a941903154b851b89384b1849184) = box12133_4_gram113_run0 :=
  box12133_4_gram113_run0_eq

def box12133_4_gram113 : Tree 12 := .close 20 0xb052b5815081b231b031803151a9b198509851a4b384814343b1a941903154b851b89384b1849184
private theorem box12133_4_gram113_checked : box12133_4_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram112_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram113_run (by decide +kernel)

private def box12133_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram112_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a84154b8b498b198))).map Grid.toRows)
private def box12133_4_gram114_run0 : Option (Grid 12) := box12133_4_gram114_run0Rows.map Grid.ofRows
private theorem box12133_4_gram114_run0_eq : (box12133_4_gram112_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a84154b8b498b198)) = box12133_4_gram114_run0 := by decide +kernel

private theorem box12133_4_gram114_run : box12133_4_gram112_right.bind (run row12133Orientation.signs 18 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a84154b8b498b198) = box12133_4_gram114_run0 :=
  box12133_4_gram114_run0_eq

def box12133_4_gram114 : Tree 12 := .close 18 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a84154b8b498b198
private theorem box12133_4_gram114_checked : box12133_4_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram112_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram114_run (by decide +kernel)

def box12133_4_gram112 : Tree 12 := .split 0 0x0 4 8 (44079209973366) box12133_4_gram113 box12133_4_gram114
private theorem box12133_4_gram112_checked : box12133_4_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram106_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram112_run box12133_4_gram112_left_eq box12133_4_gram112_right_eq box12133_4_gram113_checked box12133_4_gram114_checked

def box12133_4_gram106 : Tree 12 := .split 16 0xb5805398938181434381b03180318143438181434381b498b198918481434381 1 10 (41371205271068) box12133_4_gram107 box12133_4_gram112
private theorem box12133_4_gram106_checked : box12133_4_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram105_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram106_run box12133_4_gram106_left_eq box12133_4_gram106_right_eq box12133_4_gram107_checked box12133_4_gram112_checked

private def box12133_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram105_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_4_gram115_run0 : Option (Grid 12) := box12133_4_gram115_run0Rows.map Grid.ofRows
private theorem box12133_4_gram115_run0_eq : (box12133_4_gram105_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_4_gram115_run0 := by decide +kernel

private theorem box12133_4_gram115_run : box12133_4_gram105_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_4_gram115_run0 :=
  box12133_4_gram115_run0_eq

private def box12133_4_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram115_run0 0 0 1 10 (41371205271068) false).map Grid.toRows)
private def box12133_4_gram115_left : Option (Grid 12) := box12133_4_gram115_leftRows.map Grid.ofRows
private theorem box12133_4_gram115_left_eq : splitChild? row12133Orientation.signs box12133_4_gram115_run0 0 0 1 10 (41371205271068) false = box12133_4_gram115_left := by decide +kernel

private def box12133_4_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram115_run0 0 0 1 10 (41371205271068) true).map Grid.toRows)
private def box12133_4_gram115_right : Option (Grid 12) := box12133_4_gram115_rightRows.map Grid.ofRows
private theorem box12133_4_gram115_right_eq : splitChild? row12133Orientation.signs box12133_4_gram115_run0 0 0 1 10 (41371205271068) true = box12133_4_gram115_right := by decide +kernel

private def box12133_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram115_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_4_gram116_run0 : Option (Grid 12) := box12133_4_gram116_run0Rows.map Grid.ofRows
private theorem box12133_4_gram116_run0_eq : (box12133_4_gram115_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_4_gram116_run0 := by decide +kernel

private theorem box12133_4_gram116_run : box12133_4_gram115_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_4_gram116_run0 :=
  box12133_4_gram116_run0_eq

private def box12133_4_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram116_run0 0 0 1 8 (182742926806589) false).map Grid.toRows)
private def box12133_4_gram116_left : Option (Grid 12) := box12133_4_gram116_leftRows.map Grid.ofRows
private theorem box12133_4_gram116_left_eq : splitChild? row12133Orientation.signs box12133_4_gram116_run0 0 0 1 8 (182742926806589) false = box12133_4_gram116_left := by decide +kernel

private def box12133_4_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram116_run0 0 0 1 8 (182742926806589) true).map Grid.toRows)
private def box12133_4_gram116_right : Option (Grid 12) := box12133_4_gram116_rightRows.map Grid.ofRows
private theorem box12133_4_gram116_right_eq : splitChild? row12133Orientation.signs box12133_4_gram116_run0 0 0 1 8 (182742926806589) true = box12133_4_gram116_right := by decide +kernel

private def box12133_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram116_left.bind (run row12133Orientation.signs 7 0x75a197b451835398938443818031))).map Grid.toRows)
private def box12133_4_gram117_run0 : Option (Grid 12) := box12133_4_gram117_run0Rows.map Grid.ofRows
private theorem box12133_4_gram117_run0_eq : (box12133_4_gram116_left.bind (run row12133Orientation.signs 7 0x75a197b451835398938443818031)) = box12133_4_gram117_run0 := by decide +kernel

private theorem box12133_4_gram117_run : box12133_4_gram116_left.bind (run row12133Orientation.signs 7 0x75a197b451835398938443818031) = box12133_4_gram117_run0 :=
  box12133_4_gram117_run0_eq

private def box12133_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram117_run0 0 0 4 8 (78686902208478) false).map Grid.toRows)
private def box12133_4_gram117_left : Option (Grid 12) := box12133_4_gram117_leftRows.map Grid.ofRows
private theorem box12133_4_gram117_left_eq : splitChild? row12133Orientation.signs box12133_4_gram117_run0 0 0 4 8 (78686902208478) false = box12133_4_gram117_left := by decide +kernel

private def box12133_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram117_run0 0 0 4 8 (78686902208478) true).map Grid.toRows)
private def box12133_4_gram117_right : Option (Grid 12) := box12133_4_gram117_rightRows.map Grid.ofRows
private theorem box12133_4_gram117_right_eq : splitChild? row12133Orientation.signs box12133_4_gram117_run0 0 0 4 8 (78686902208478) true = box12133_4_gram117_right := by decide +kernel

private def box12133_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram117_left.bind (run row12133Orientation.signs 32 0xb0626072b27172b670b3b27172b6b7a1ba51b580ba855183b243b043a871403153988795b384938443b1b5a175a1ba719751ba41b731ba84b384b1845183b4985398b198938491844381a841))).map Grid.toRows)
private def box12133_4_gram118_run0 : Option (Grid 12) := box12133_4_gram118_run0Rows.map Grid.ofRows
private theorem box12133_4_gram118_run0_eq : (box12133_4_gram117_left.bind (run row12133Orientation.signs 32 0xb0626072b27172b670b3b27172b6b7a1ba51b580ba855183b243b043a871403153988795b384938443b1b5a175a1ba719751ba41b731ba84b384b1845183b4985398b198938491844381a841)) = box12133_4_gram118_run0 := by decide +kernel

private def box12133_4_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram118_run0.bind (run row12133Orientation.signs 6 0xb0626072b27172b670b3b271))).map Grid.toRows)
private def box12133_4_gram118_run32 : Option (Grid 12) := box12133_4_gram118_run32Rows.map Grid.ofRows
private theorem box12133_4_gram118_run32_eq : (box12133_4_gram118_run0.bind (run row12133Orientation.signs 6 0xb0626072b27172b670b3b271)) = box12133_4_gram118_run32 := by decide +kernel

private theorem box12133_4_gram118_run : box12133_4_gram117_left.bind (run row12133Orientation.signs 38 0xb0626072b27172b670b3b27172b6b7a1ba51b580ba855183b243b043a871403153988795b384938443b1b5a175a1ba719751ba41b731ba84b384b1845183b4985398b198938491844381a841) = box12133_4_gram118_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb0626072b27172b670b3b27172b6b7a1ba51b580ba855183b243b043a871403153988795b384938443b1b5a175a1ba719751ba41b731ba84b384b1845183b4985398b198938491844381a841 box12133_4_gram118_run0_eq (box12133_4_gram118_run32_eq)

def box12133_4_gram118 : Tree 12 := .close 38 0xb0626072b27172b670b3b27172b6b7a1ba51b580ba855183b243b043a871403153988795b384938443b1b5a175a1ba719751ba41b731ba84b384b1845183b4985398b198938491844381a841
private theorem box12133_4_gram118_checked : box12133_4_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram117_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram118_run (by decide +kernel)

private def box12133_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram117_right.bind (run row12133Orientation.signs 32 0xb2a1ba71a271ba51a251b731b3212130321021b7518772b6b7a687b474b3518374b1b7a175a1ba71b271ba515398a6b772b6b7a69384518343b1b7a1b5a1b2a1ba71ba41b731b4985398b198ba84b38493849184))).map Grid.toRows)
private def box12133_4_gram119_run0 : Option (Grid 12) := box12133_4_gram119_run0Rows.map Grid.ofRows
private theorem box12133_4_gram119_run0_eq : (box12133_4_gram117_right.bind (run row12133Orientation.signs 32 0xb2a1ba71a271ba51a251b731b3212130321021b7518772b6b7a687b474b3518374b1b7a175a1ba71b271ba515398a6b772b6b7a69384518343b1b7a1b5a1b2a1ba71ba41b731b4985398b198ba84b38493849184)) = box12133_4_gram119_run0 := by decide +kernel

private def box12133_4_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram119_run0.bind (run row12133Orientation.signs 10 0xb2a1ba71a271ba51a251b731b3212130321021b7))).map Grid.toRows)
private def box12133_4_gram119_run32 : Option (Grid 12) := box12133_4_gram119_run32Rows.map Grid.ofRows
private theorem box12133_4_gram119_run32_eq : (box12133_4_gram119_run0.bind (run row12133Orientation.signs 10 0xb2a1ba71a271ba51a251b731b3212130321021b7)) = box12133_4_gram119_run32 := by decide +kernel

private theorem box12133_4_gram119_run : box12133_4_gram117_right.bind (run row12133Orientation.signs 42 0xb2a1ba71a271ba51a251b731b3212130321021b7518772b6b7a687b474b3518374b1b7a175a1ba71b271ba515398a6b772b6b7a69384518343b1b7a1b5a1b2a1ba71ba41b731b4985398b198ba84b38493849184) = box12133_4_gram119_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0xb2a1ba71a271ba51a251b731b3212130321021b7518772b6b7a687b474b3518374b1b7a175a1ba71b271ba515398a6b772b6b7a69384518343b1b7a1b5a1b2a1ba71ba41b731b4985398b198ba84b38493849184 box12133_4_gram119_run0_eq (box12133_4_gram119_run32_eq)

def box12133_4_gram119 : Tree 12 := .close 42 0xb2a1ba71a271ba51a251b731b3212130321021b7518772b6b7a687b474b3518374b1b7a175a1ba71b271ba515398a6b772b6b7a69384518343b1b7a1b5a1b2a1ba71ba41b731b4985398b198ba84b38493849184
private theorem box12133_4_gram119_checked : box12133_4_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram117_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram119_run (by decide +kernel)

def box12133_4_gram117 : Tree 12 := .split 7 0x75a197b451835398938443818031 4 8 (78686902208478) box12133_4_gram118 box12133_4_gram119
private theorem box12133_4_gram117_checked : box12133_4_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram116_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram117_run box12133_4_gram117_left_eq box12133_4_gram117_right_eq box12133_4_gram118_checked box12133_4_gram119_checked

private def box12133_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram116_right.bind (run row12133Orientation.signs 7 0x403143b1b1989184408343818031))).map Grid.toRows)
private def box12133_4_gram120_run0 : Option (Grid 12) := box12133_4_gram120_run0Rows.map Grid.ofRows
private theorem box12133_4_gram120_run0_eq : (box12133_4_gram116_right.bind (run row12133Orientation.signs 7 0x403143b1b1989184408343818031)) = box12133_4_gram120_run0 := by decide +kernel

private theorem box12133_4_gram120_run : box12133_4_gram116_right.bind (run row12133Orientation.signs 7 0x403143b1b1989184408343818031) = box12133_4_gram120_run0 :=
  box12133_4_gram120_run0_eq

private def box12133_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram120_run0 0 0 4 8 (78686902208478) false).map Grid.toRows)
private def box12133_4_gram120_left : Option (Grid 12) := box12133_4_gram120_leftRows.map Grid.ofRows
private theorem box12133_4_gram120_left_eq : splitChild? row12133Orientation.signs box12133_4_gram120_run0 0 0 4 8 (78686902208478) false = box12133_4_gram120_left := by decide +kernel

private def box12133_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram120_run0 0 0 4 8 (78686902208478) true).map Grid.toRows)
private def box12133_4_gram120_right : Option (Grid 12) := box12133_4_gram120_rightRows.map Grid.ofRows
private theorem box12133_4_gram120_right_eq : splitChild? row12133Orientation.signs box12133_4_gram120_run0 0 0 4 8 (78686902208478) true = box12133_4_gram120_right := by decide +kernel

private def box12133_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram120_left.bind (run row12133Orientation.signs 21 0xb0626032b2312130321021b3324042b3b243b04343b13240b384408343b18031b498b198b38491848143))).map Grid.toRows)
private def box12133_4_gram121_run0 : Option (Grid 12) := box12133_4_gram121_run0Rows.map Grid.ofRows
private theorem box12133_4_gram121_run0_eq : (box12133_4_gram120_left.bind (run row12133Orientation.signs 21 0xb0626032b2312130321021b3324042b3b243b04343b13240b384408343b18031b498b198b38491848143)) = box12133_4_gram121_run0 := by decide +kernel

private theorem box12133_4_gram121_run : box12133_4_gram120_left.bind (run row12133Orientation.signs 21 0xb0626032b2312130321021b3324042b3b243b04343b13240b384408343b18031b498b198b38491848143) = box12133_4_gram121_run0 :=
  box12133_4_gram121_run0_eq

def box12133_4_gram121 : Tree 12 := .close 21 0xb0626032b2312130321021b3324042b3b243b04343b13240b384408343b18031b498b198b38491848143
private theorem box12133_4_gram121_checked : box12133_4_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram120_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram121_run (by decide +kernel)

private def box12133_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram120_right.bind (run row12133Orientation.signs 29 0xb2434210213054b83295b593518395809280539850989384908470b3b04343b14031b38443b1b384b18443b1903164b9b498b198b38493849184))).map Grid.toRows)
private def box12133_4_gram122_run0 : Option (Grid 12) := box12133_4_gram122_run0Rows.map Grid.ofRows
private theorem box12133_4_gram122_run0_eq : (box12133_4_gram120_right.bind (run row12133Orientation.signs 29 0xb2434210213054b83295b593518395809280539850989384908470b3b04343b14031b38443b1b384b18443b1903164b9b498b198b38493849184)) = box12133_4_gram122_run0 := by decide +kernel

private theorem box12133_4_gram122_run : box12133_4_gram120_right.bind (run row12133Orientation.signs 29 0xb2434210213054b83295b593518395809280539850989384908470b3b04343b14031b38443b1b384b18443b1903164b9b498b198b38493849184) = box12133_4_gram122_run0 :=
  box12133_4_gram122_run0_eq

private def box12133_4_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram122_run0 0 0 1 10 (29638072599489) false).map Grid.toRows)
private def box12133_4_gram122_left : Option (Grid 12) := box12133_4_gram122_leftRows.map Grid.ofRows
private theorem box12133_4_gram122_left_eq : splitChild? row12133Orientation.signs box12133_4_gram122_run0 0 0 1 10 (29638072599489) false = box12133_4_gram122_left := by decide +kernel

private def box12133_4_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram122_run0 0 0 1 10 (29638072599489) true).map Grid.toRows)
private def box12133_4_gram122_right : Option (Grid 12) := box12133_4_gram122_rightRows.map Grid.ofRows
private theorem box12133_4_gram122_right_eq : splitChild? row12133Orientation.signs box12133_4_gram122_run0 0 0 1 10 (29638072599489) true = box12133_4_gram122_right := by decide +kernel

private def box12133_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram122_left.bind (run row12133Orientation.signs 18 0x40b880b440b3b062607363b470a164a7a0737430a3b470a1ba51ba85a073a841a341a041))).map Grid.toRows)
private def box12133_4_gram123_run0 : Option (Grid 12) := box12133_4_gram123_run0Rows.map Grid.ofRows
private theorem box12133_4_gram123_run0_eq : (box12133_4_gram122_left.bind (run row12133Orientation.signs 18 0x40b880b440b3b062607363b470a164a7a0737430a3b470a1ba51ba85a073a841a341a041)) = box12133_4_gram123_run0 := by decide +kernel

private theorem box12133_4_gram123_run : box12133_4_gram122_left.bind (run row12133Orientation.signs 18 0x40b880b440b3b062607363b470a164a7a0737430a3b470a1ba51ba85a073a841a341a041) = box12133_4_gram123_run0 :=
  box12133_4_gram123_run0_eq

def box12133_4_gram123 : Tree 12 := .close 18 0x40b880b440b3b062607363b470a164a7a0737430a3b470a1ba51ba85a073a841a341a041
private theorem box12133_4_gram123_checked : box12133_4_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram122_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram123_run (by decide +kernel)

private def box12133_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram122_right.bind (run row12133Orientation.signs 32 0xb620b21060ba60a9a6b721b7b7a6b076ba85a8b4a0b4b1a470b3a0736072b7a1b271ba41a6b772b6b7a6ba85a8b4a3b4b1a470b3b7a1b5a1ba51a6b7b7a6ba8551a4ba84a941a841))).map Grid.toRows)
private def box12133_4_gram124_run0 : Option (Grid 12) := box12133_4_gram124_run0Rows.map Grid.ofRows
private theorem box12133_4_gram124_run0_eq : (box12133_4_gram122_right.bind (run row12133Orientation.signs 32 0xb620b21060ba60a9a6b721b7b7a6b076ba85a8b4a0b4b1a470b3a0736072b7a1b271ba41a6b772b6b7a6ba85a8b4a3b4b1a470b3b7a1b5a1ba51a6b7b7a6ba8551a4ba84a941a841)) = box12133_4_gram124_run0 := by decide +kernel

private def box12133_4_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram124_run0.bind (run row12133Orientation.signs 4 0xb620b21060ba60a9))).map Grid.toRows)
private def box12133_4_gram124_run32 : Option (Grid 12) := box12133_4_gram124_run32Rows.map Grid.ofRows
private theorem box12133_4_gram124_run32_eq : (box12133_4_gram124_run0.bind (run row12133Orientation.signs 4 0xb620b21060ba60a9)) = box12133_4_gram124_run32 := by decide +kernel

private theorem box12133_4_gram124_run : box12133_4_gram122_right.bind (run row12133Orientation.signs 36 0xb620b21060ba60a9a6b721b7b7a6b076ba85a8b4a0b4b1a470b3a0736072b7a1b271ba41a6b772b6b7a6ba85a8b4a3b4b1a470b3b7a1b5a1ba51a6b7b7a6ba8551a4ba84a941a841) = box12133_4_gram124_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb620b21060ba60a9a6b721b7b7a6b076ba85a8b4a0b4b1a470b3a0736072b7a1b271ba41a6b772b6b7a6ba85a8b4a3b4b1a470b3b7a1b5a1ba51a6b7b7a6ba8551a4ba84a941a841 box12133_4_gram124_run0_eq (box12133_4_gram124_run32_eq)

def box12133_4_gram124 : Tree 12 := .close 36 0xb620b21060ba60a9a6b721b7b7a6b076ba85a8b4a0b4b1a470b3a0736072b7a1b271ba41a6b772b6b7a6ba85a8b4a3b4b1a470b3b7a1b5a1ba51a6b7b7a6ba8551a4ba84a941a841
private theorem box12133_4_gram124_checked : box12133_4_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram122_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram124_run (by decide +kernel)

def box12133_4_gram122 : Tree 12 := .split 29 0xb2434210213054b83295b593518395809280539850989384908470b3b04343b14031b38443b1b384b18443b1903164b9b498b198b38493849184 1 10 (29638072599489) box12133_4_gram123 box12133_4_gram124
private theorem box12133_4_gram122_checked : box12133_4_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram120_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram122_run box12133_4_gram122_left_eq box12133_4_gram122_right_eq box12133_4_gram123_checked box12133_4_gram124_checked

def box12133_4_gram120 : Tree 12 := .split 7 0x403143b1b1989184408343818031 4 8 (78686902208478) box12133_4_gram121 box12133_4_gram122
private theorem box12133_4_gram120_checked : box12133_4_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram116_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram120_run box12133_4_gram120_left_eq box12133_4_gram120_right_eq box12133_4_gram121_checked box12133_4_gram122_checked

def box12133_4_gram116 : Tree 12 := .split 1 0x42a1 1 8 (182742926806589) box12133_4_gram117 box12133_4_gram120
private theorem box12133_4_gram116_checked : box12133_4_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram115_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram116_run box12133_4_gram116_left_eq box12133_4_gram116_right_eq box12133_4_gram117_checked box12133_4_gram120_checked

private theorem box12133_4_gram125_run : box12133_4_gram115_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram115_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram115_right

private def box12133_4_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram115_right 0 0 1 8 (182742926806589) false).map Grid.toRows)
private def box12133_4_gram125_left : Option (Grid 12) := box12133_4_gram125_leftRows.map Grid.ofRows
private theorem box12133_4_gram125_left_eq : splitChild? row12133Orientation.signs box12133_4_gram115_right 0 0 1 8 (182742926806589) false = box12133_4_gram125_left := by decide +kernel

private def box12133_4_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram115_right 0 0 1 8 (182742926806589) true).map Grid.toRows)
private def box12133_4_gram125_right : Option (Grid 12) := box12133_4_gram125_rightRows.map Grid.ofRows
private theorem box12133_4_gram125_right_eq : splitChild? row12133Orientation.signs box12133_4_gram115_right 0 0 1 8 (182742926806589) true = box12133_4_gram125_right := by decide +kernel

private def box12133_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram125_left.bind (run row12133Orientation.signs 8 0xb580b084518353989384438140818031))).map Grid.toRows)
private def box12133_4_gram126_run0 : Option (Grid 12) := box12133_4_gram126_run0Rows.map Grid.ofRows
private theorem box12133_4_gram126_run0_eq : (box12133_4_gram125_left.bind (run row12133Orientation.signs 8 0xb580b084518353989384438140818031)) = box12133_4_gram126_run0 := by decide +kernel

private theorem box12133_4_gram126_run : box12133_4_gram125_left.bind (run row12133Orientation.signs 8 0xb580b084518353989384438140818031) = box12133_4_gram126_run0 :=
  box12133_4_gram126_run0_eq

private def box12133_4_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram126_run0 0 0 4 8 (78686902208478) false).map Grid.toRows)
private def box12133_4_gram126_left : Option (Grid 12) := box12133_4_gram126_leftRows.map Grid.ofRows
private theorem box12133_4_gram126_left_eq : splitChild? row12133Orientation.signs box12133_4_gram126_run0 0 0 4 8 (78686902208478) false = box12133_4_gram126_left := by decide +kernel

private def box12133_4_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram126_run0 0 0 4 8 (78686902208478) true).map Grid.toRows)
private def box12133_4_gram126_right : Option (Grid 12) := box12133_4_gram126_rightRows.map Grid.ofRows
private theorem box12133_4_gram126_right_eq : splitChild? row12133Orientation.signs box12133_4_gram126_run0 0 0 4 8 (78686902208478) true = box12133_4_gram126_right := by decide +kernel

private def box12133_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram126_left.bind (run row12133Orientation.signs 27 0x21a772b6b7a6b276a1b4b7a1b2a172a1ba51a25151a4518354b853989384b18443b1b5a1ba41b498b198ba85ba84b384b1849184a841))).map Grid.toRows)
private def box12133_4_gram127_run0 : Option (Grid 12) := box12133_4_gram127_run0Rows.map Grid.ofRows
private theorem box12133_4_gram127_run0_eq : (box12133_4_gram126_left.bind (run row12133Orientation.signs 27 0x21a772b6b7a6b276a1b4b7a1b2a172a1ba51a25151a4518354b853989384b18443b1b5a1ba41b498b198ba85ba84b384b1849184a841)) = box12133_4_gram127_run0 := by decide +kernel

private theorem box12133_4_gram127_run : box12133_4_gram126_left.bind (run row12133Orientation.signs 27 0x21a772b6b7a6b276a1b4b7a1b2a172a1ba51a25151a4518354b853989384b18443b1b5a1ba41b498b198ba85ba84b384b1849184a841) = box12133_4_gram127_run0 :=
  box12133_4_gram127_run0_eq

def box12133_4_gram127 : Tree 12 := .close 27 0x21a772b6b7a6b276a1b4b7a1b2a172a1ba51a25151a4518354b853989384b18443b1b5a1ba41b498b198ba85ba84b384b1849184a841
private theorem box12133_4_gram127_checked : box12133_4_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram126_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram127_run (by decide +kernel)

private def box12133_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram126_right.bind (run row12133Orientation.signs 24 0xb3212130321021b772b6b7a6b7a1b271a6b772b6b7a6ba85a8b4b384b7a1b5a1b2a1ba41b498b198ba85ba849184a841))).map Grid.toRows)
private def box12133_4_gram128_run0 : Option (Grid 12) := box12133_4_gram128_run0Rows.map Grid.ofRows
private theorem box12133_4_gram128_run0_eq : (box12133_4_gram126_right.bind (run row12133Orientation.signs 24 0xb3212130321021b772b6b7a6b7a1b271a6b772b6b7a6ba85a8b4b384b7a1b5a1b2a1ba41b498b198ba85ba849184a841)) = box12133_4_gram128_run0 := by decide +kernel

private theorem box12133_4_gram128_run : box12133_4_gram126_right.bind (run row12133Orientation.signs 24 0xb3212130321021b772b6b7a6b7a1b271a6b772b6b7a6ba85a8b4b384b7a1b5a1b2a1ba41b498b198ba85ba849184a841) = box12133_4_gram128_run0 :=
  box12133_4_gram128_run0_eq

def box12133_4_gram128 : Tree 12 := .close 24 0xb3212130321021b772b6b7a6b7a1b271a6b772b6b7a6ba85a8b4b384b7a1b5a1b2a1ba41b498b198ba85ba849184a841
private theorem box12133_4_gram128_checked : box12133_4_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram126_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram128_run (by decide +kernel)

def box12133_4_gram126 : Tree 12 := .split 8 0xb580b084518353989384438140818031 4 8 (78686902208478) box12133_4_gram127 box12133_4_gram128
private theorem box12133_4_gram126_checked : box12133_4_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram125_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram126_run box12133_4_gram126_left_eq box12133_4_gram126_right_eq box12133_4_gram127_checked box12133_4_gram128_checked

private def box12133_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram125_right.bind (run row12133Orientation.signs 18 0xb58051a454b8b04343b14031b580b384b04343b190414031b198b3849184408343818031))).map Grid.toRows)
private def box12133_4_gram129_run0 : Option (Grid 12) := box12133_4_gram129_run0Rows.map Grid.ofRows
private theorem box12133_4_gram129_run0_eq : (box12133_4_gram125_right.bind (run row12133Orientation.signs 18 0xb58051a454b8b04343b14031b580b384b04343b190414031b198b3849184408343818031)) = box12133_4_gram129_run0 := by decide +kernel

private theorem box12133_4_gram129_run : box12133_4_gram125_right.bind (run row12133Orientation.signs 18 0xb58051a454b8b04343b14031b580b384b04343b190414031b198b3849184408343818031) = box12133_4_gram129_run0 :=
  box12133_4_gram129_run0_eq

private def box12133_4_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram129_run0 0 0 4 8 (78686902208478) false).map Grid.toRows)
private def box12133_4_gram129_left : Option (Grid 12) := box12133_4_gram129_leftRows.map Grid.ofRows
private theorem box12133_4_gram129_left_eq : splitChild? row12133Orientation.signs box12133_4_gram129_run0 0 0 4 8 (78686902208478) false = box12133_4_gram129_left := by decide +kernel

private def box12133_4_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram129_run0 0 0 4 8 (78686902208478) true).map Grid.toRows)
private def box12133_4_gram129_right : Option (Grid 12) := box12133_4_gram129_rightRows.map Grid.ofRows
private theorem box12133_4_gram129_right_eq : splitChild? row12133Orientation.signs box12133_4_gram129_run0 0 0 4 8 (78686902208478) true = box12133_4_gram129_right := by decide +kernel

private def box12133_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram129_left.bind (run row12133Orientation.signs 16 0xba41b1a5ba8551a4b5a1ba41a84154b8b498b1985198ba85ba8491848143a841))).map Grid.toRows)
private def box12133_4_gram130_run0 : Option (Grid 12) := box12133_4_gram130_run0Rows.map Grid.ofRows
private theorem box12133_4_gram130_run0_eq : (box12133_4_gram129_left.bind (run row12133Orientation.signs 16 0xba41b1a5ba8551a4b5a1ba41a84154b8b498b1985198ba85ba8491848143a841)) = box12133_4_gram130_run0 := by decide +kernel

private theorem box12133_4_gram130_run : box12133_4_gram129_left.bind (run row12133Orientation.signs 16 0xba41b1a5ba8551a4b5a1ba41a84154b8b498b1985198ba85ba8491848143a841) = box12133_4_gram130_run0 :=
  box12133_4_gram130_run0_eq

def box12133_4_gram130 : Tree 12 := .close 16 0xba41b1a5ba8551a4b5a1ba41a84154b8b498b1985198ba85ba8491848143a841
private theorem box12133_4_gram130_checked : box12133_4_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram129_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram130_run (by decide +kernel)

private def box12133_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram129_right.bind (run row12133Orientation.signs 32 0xb062b2a1a251b031215051ba60a9a6b7b7a6ba85a9b4a8b4a1b4a0b4b1a451a4b3849084b052b7a1b5a1ba41a0419031403154b8a6b7b7a6ba85a8b4b1a4ba84b593518343b1b4985398b1985098ba85938491849084a841))).map Grid.toRows)
private def box12133_4_gram131_run0 : Option (Grid 12) := box12133_4_gram131_run0Rows.map Grid.ofRows
private theorem box12133_4_gram131_run0_eq : (box12133_4_gram129_right.bind (run row12133Orientation.signs 32 0xb062b2a1a251b031215051ba60a9a6b7b7a6ba85a9b4a8b4a1b4a0b4b1a451a4b3849084b052b7a1b5a1ba41a0419031403154b8a6b7b7a6ba85a8b4b1a4ba84b593518343b1b4985398b1985098ba85938491849084a841)) = box12133_4_gram131_run0 := by decide +kernel

private def box12133_4_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram131_run0.bind (run row12133Orientation.signs 12 0xb062b2a1a251b031215051ba60a9a6b7b7a6ba85a9b4a8b4))).map Grid.toRows)
private def box12133_4_gram131_run32 : Option (Grid 12) := box12133_4_gram131_run32Rows.map Grid.ofRows
private theorem box12133_4_gram131_run32_eq : (box12133_4_gram131_run0.bind (run row12133Orientation.signs 12 0xb062b2a1a251b031215051ba60a9a6b7b7a6ba85a9b4a8b4)) = box12133_4_gram131_run32 := by decide +kernel

private theorem box12133_4_gram131_run : box12133_4_gram129_right.bind (run row12133Orientation.signs 44 0xb062b2a1a251b031215051ba60a9a6b7b7a6ba85a9b4a8b4a1b4a0b4b1a451a4b3849084b052b7a1b5a1ba41a0419031403154b8a6b7b7a6ba85a8b4b1a4ba84b593518343b1b4985398b1985098ba85938491849084a841) = box12133_4_gram131_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xb062b2a1a251b031215051ba60a9a6b7b7a6ba85a9b4a8b4a1b4a0b4b1a451a4b3849084b052b7a1b5a1ba41a0419031403154b8a6b7b7a6ba85a8b4b1a4ba84b593518343b1b4985398b1985098ba85938491849084a841 box12133_4_gram131_run0_eq (box12133_4_gram131_run32_eq)

def box12133_4_gram131 : Tree 12 := .close 44 0xb062b2a1a251b031215051ba60a9a6b7b7a6ba85a9b4a8b4a1b4a0b4b1a451a4b3849084b052b7a1b5a1ba41a0419031403154b8a6b7b7a6ba85a8b4b1a4ba84b593518343b1b4985398b1985098ba85938491849084a841
private theorem box12133_4_gram131_checked : box12133_4_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram129_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram131_run (by decide +kernel)

def box12133_4_gram129 : Tree 12 := .split 18 0xb58051a454b8b04343b14031b580b384b04343b190414031b198b3849184408343818031 4 8 (78686902208478) box12133_4_gram130 box12133_4_gram131
private theorem box12133_4_gram129_checked : box12133_4_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram125_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram129_run box12133_4_gram129_left_eq box12133_4_gram129_right_eq box12133_4_gram130_checked box12133_4_gram131_checked

def box12133_4_gram125 : Tree 12 := .split 0 0x0 1 8 (182742926806589) box12133_4_gram126 box12133_4_gram129
private theorem box12133_4_gram125_checked : box12133_4_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram115_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram125_run box12133_4_gram125_left_eq box12133_4_gram125_right_eq box12133_4_gram126_checked box12133_4_gram129_checked

def box12133_4_gram115 : Tree 12 := .split 1 0xb498 1 10 (41371205271068) box12133_4_gram116 box12133_4_gram125
private theorem box12133_4_gram115_checked : box12133_4_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram105_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram115_run box12133_4_gram115_left_eq box12133_4_gram115_right_eq box12133_4_gram116_checked box12133_4_gram125_checked

def box12133_4_gram105 : Tree 12 := .split 1 0x8431 4 8 (61383056090922) box12133_4_gram106 box12133_4_gram115
theorem box12133_4_gram105_checked : box12133_4_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram65_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram105_run box12133_4_gram105_left_eq box12133_4_gram105_right_eq box12133_4_gram106_checked box12133_4_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
