module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

/-! # Gram checks for row 12133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram69_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_5_gram111_run0 : Option (Grid 12) := box12133_5_gram111_run0Rows.map Grid.ofRows
private theorem box12133_5_gram111_run0_eq : (box12133_5_gram69_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_5_gram111_run0 := by decide +kernel

private theorem box12133_5_gram111_run : box12133_5_gram69_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_5_gram111_run0 :=
  box12133_5_gram111_run0_eq

private def box12133_5_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram111_run0 0 0 4 8 (62186883104299) false).map Grid.toRows)
private def box12133_5_gram111_left : Option (Grid 12) := box12133_5_gram111_leftRows.map Grid.ofRows
private theorem box12133_5_gram111_left_eq : splitChild? row12133Orientation.signs box12133_5_gram111_run0 0 0 4 8 (62186883104299) false = box12133_5_gram111_left := by decide +kernel

private def box12133_5_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram111_run0 0 0 4 8 (62186883104299) true).map Grid.toRows)
private def box12133_5_gram111_right : Option (Grid 12) := box12133_5_gram111_rightRows.map Grid.ofRows
private theorem box12133_5_gram111_right_eq : splitChild? row12133Orientation.signs box12133_5_gram111_run0 0 0 4 8 (62186883104299) true = box12133_5_gram111_right := by decide +kernel

private def box12133_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram111_left.bind (run row12133Orientation.signs 14 0x80314031b5805398938181434381b0318031b498b198918481434381))).map Grid.toRows)
private def box12133_5_gram112_run0 : Option (Grid 12) := box12133_5_gram112_run0Rows.map Grid.ofRows
private theorem box12133_5_gram112_run0_eq : (box12133_5_gram111_left.bind (run row12133Orientation.signs 14 0x80314031b5805398938181434381b0318031b498b198918481434381)) = box12133_5_gram112_run0 := by decide +kernel

private theorem box12133_5_gram112_run : box12133_5_gram111_left.bind (run row12133Orientation.signs 14 0x80314031b5805398938181434381b0318031b498b198918481434381) = box12133_5_gram112_run0 :=
  box12133_5_gram112_run0_eq

private def box12133_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram112_run0 0 0 1 10 (42361172280489) false).map Grid.toRows)
private def box12133_5_gram112_left : Option (Grid 12) := box12133_5_gram112_leftRows.map Grid.ofRows
private theorem box12133_5_gram112_left_eq : splitChild? row12133Orientation.signs box12133_5_gram112_run0 0 0 1 10 (42361172280489) false = box12133_5_gram112_left := by decide +kernel

private def box12133_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram112_run0 0 0 1 10 (42361172280489) true).map Grid.toRows)
private def box12133_5_gram112_right : Option (Grid 12) := box12133_5_gram112_rightRows.map Grid.ofRows
private theorem box12133_5_gram112_right_eq : splitChild? row12133Orientation.signs box12133_5_gram112_run0 0 0 1 10 (42361172280489) true = box12133_5_gram112_right := by decide +kernel

private def box12133_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram112_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_5_gram113_run0 : Option (Grid 12) := box12133_5_gram113_run0Rows.map Grid.ofRows
private theorem box12133_5_gram113_run0_eq : (box12133_5_gram112_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_5_gram113_run0 := by decide +kernel

private theorem box12133_5_gram113_run : box12133_5_gram112_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_5_gram113_run0 :=
  box12133_5_gram113_run0_eq

private def box12133_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram113_run0 0 0 4 8 (44891883535399) false).map Grid.toRows)
private def box12133_5_gram113_left : Option (Grid 12) := box12133_5_gram113_leftRows.map Grid.ofRows
private theorem box12133_5_gram113_left_eq : splitChild? row12133Orientation.signs box12133_5_gram113_run0 0 0 4 8 (44891883535399) false = box12133_5_gram113_left := by decide +kernel

private def box12133_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram113_run0 0 0 4 8 (44891883535399) true).map Grid.toRows)
private def box12133_5_gram113_right : Option (Grid 12) := box12133_5_gram113_rightRows.map Grid.ofRows
private theorem box12133_5_gram113_right_eq : splitChild? row12133Orientation.signs box12133_5_gram113_run0 0 0 4 8 (44891883535399) true = box12133_5_gram113_right := by decide +kernel

private def box12133_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram113_left.bind (run row12133Orientation.signs 32 0x8021218021308210321082a521b3a271324021402130421072b642b3b49343b1b7a1ba51b2314031b580324021304210b19842a5ba8551a4b384b493518343b193814081a841b03180314031b580324054b85398b3849384b493814343b1b5a193814081ba71ba41b731b0318031403151b8b498b398b198ba8493849184518381434381a841))).map Grid.toRows)
private def box12133_5_gram114_run0 : Option (Grid 12) := box12133_5_gram114_run0Rows.map Grid.ofRows
private theorem box12133_5_gram114_run0_eq : (box12133_5_gram113_left.bind (run row12133Orientation.signs 32 0x8021218021308210321082a521b3a271324021402130421072b642b3b49343b1b7a1ba51b2314031b580324021304210b19842a5ba8551a4b384b493518343b193814081a841b03180314031b580324054b85398b3849384b493814343b1b5a193814081ba71ba41b731b0318031403151b8b498b398b198ba8493849184518381434381a841)) = box12133_5_gram114_run0 := by decide +kernel

private def box12133_5_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram114_run0.bind (run row12133Orientation.signs 32 0x8021218021308210321082a521b3a271324021402130421072b642b3b49343b1b7a1ba51b2314031b580324021304210b19842a5ba8551a4b384b493518343b193814081a841))).map Grid.toRows)
private def box12133_5_gram114_run32 : Option (Grid 12) := box12133_5_gram114_run32Rows.map Grid.ofRows
private theorem box12133_5_gram114_run32_eq : (box12133_5_gram114_run0.bind (run row12133Orientation.signs 32 0x8021218021308210321082a521b3a271324021402130421072b642b3b49343b1b7a1ba51b2314031b580324021304210b19842a5ba8551a4b384b493518343b193814081a841)) = box12133_5_gram114_run32 := by decide +kernel

private def box12133_5_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram114_run32.bind (run row12133Orientation.signs 3 0x802121802130))).map Grid.toRows)
private def box12133_5_gram114_run64 : Option (Grid 12) := box12133_5_gram114_run64Rows.map Grid.ofRows
private theorem box12133_5_gram114_run64_eq : (box12133_5_gram114_run32.bind (run row12133Orientation.signs 3 0x802121802130)) = box12133_5_gram114_run64 := by decide +kernel

private theorem box12133_5_gram114_run : box12133_5_gram113_left.bind (run row12133Orientation.signs 67 0x8021218021308210321082a521b3a271324021402130421072b642b3b49343b1b7a1ba51b2314031b580324021304210b19842a5ba8551a4b384b493518343b193814081a841b03180314031b580324054b85398b3849384b493814343b1b5a193814081ba71ba41b731b0318031403151b8b498b398b198ba8493849184518381434381a841) = box12133_5_gram114_run64 :=
  run_from_eq row12133Orientation.signs 32 35 0x8021218021308210321082a521b3a271324021402130421072b642b3b49343b1b7a1ba51b2314031b580324021304210b19842a5ba8551a4b384b493518343b193814081a841b03180314031b580324054b85398b3849384b493814343b1b5a193814081ba71ba41b731b0318031403151b8b498b398b198ba8493849184518381434381a841 box12133_5_gram114_run0_eq (run_from_eq row12133Orientation.signs 32 3 0x8021218021308210321082a521b3a271324021402130421072b642b3b49343b1b7a1ba51b2314031b580324021304210b19842a5ba8551a4b384b493518343b193814081a841 box12133_5_gram114_run32_eq (box12133_5_gram114_run64_eq))

def box12133_5_gram114 : Tree 12 := .close 67 0x8021218021308210321082a521b3a271324021402130421072b642b3b49343b1b7a1ba51b2314031b580324021304210b19842a5ba8551a4b384b493518343b193814081a841b03180314031b580324054b85398b3849384b493814343b1b5a193814081ba71ba41b731b0318031403151b8b498b398b198ba8493849184518381434381a841
private theorem box12133_5_gram114_checked : box12133_5_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram113_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram114_run (by decide +kernel)

private def box12133_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram113_right.bind (run row12133Orientation.signs 16 0x42a554b8b580b0434031b38443b1b38443b1b384b184b498b198918481434381))).map Grid.toRows)
private def box12133_5_gram115_run0 : Option (Grid 12) := box12133_5_gram115_run0Rows.map Grid.ofRows
private theorem box12133_5_gram115_run0_eq : (box12133_5_gram113_right.bind (run row12133Orientation.signs 16 0x42a554b8b580b0434031b38443b1b38443b1b384b184b498b198918481434381)) = box12133_5_gram115_run0 := by decide +kernel

private theorem box12133_5_gram115_run : box12133_5_gram113_right.bind (run row12133Orientation.signs 16 0x42a554b8b580b0434031b38443b1b38443b1b384b184b498b198918481434381) = box12133_5_gram115_run0 :=
  box12133_5_gram115_run0_eq

private def box12133_5_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram115_run0 0 0 1 8 (172504118515557) false).map Grid.toRows)
private def box12133_5_gram115_left : Option (Grid 12) := box12133_5_gram115_leftRows.map Grid.ofRows
private theorem box12133_5_gram115_left_eq : splitChild? row12133Orientation.signs box12133_5_gram115_run0 0 0 1 8 (172504118515557) false = box12133_5_gram115_left := by decide +kernel

private def box12133_5_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram115_run0 0 0 1 8 (172504118515557) true).map Grid.toRows)
private def box12133_5_gram115_right : Option (Grid 12) := box12133_5_gram115_rightRows.map Grid.ofRows
private theorem box12133_5_gram115_right_eq : splitChild? row12133Orientation.signs box12133_5_gram115_run0 0 0 1 8 (172504118515557) true = box12133_5_gram115_right := by decide +kernel

private def box12133_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram115_left.bind (run row12133Orientation.signs 20 0xb3212130321021b332402130421040313240213042b3b24343b132404210b198b384438140818031))).map Grid.toRows)
private def box12133_5_gram116_run0 : Option (Grid 12) := box12133_5_gram116_run0Rows.map Grid.ofRows
private theorem box12133_5_gram116_run0_eq : (box12133_5_gram115_left.bind (run row12133Orientation.signs 20 0xb3212130321021b332402130421040313240213042b3b24343b132404210b198b384438140818031)) = box12133_5_gram116_run0 := by decide +kernel

private theorem box12133_5_gram116_run : box12133_5_gram115_left.bind (run row12133Orientation.signs 20 0xb3212130321021b332402130421040313240213042b3b24343b132404210b198b384438140818031) = box12133_5_gram116_run0 :=
  box12133_5_gram116_run0_eq

def box12133_5_gram116 : Tree 12 := .close 20 0xb3212130321021b332402130421040313240213042b3b24343b132404210b198b384438140818031
private theorem box12133_5_gram116_checked : box12133_5_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram115_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram116_run (by decide +kernel)

private def box12133_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram115_right.bind (run row12133Orientation.signs 12 0xb0626032b2312130321021b33240214042b3324042104081))).map Grid.toRows)
private def box12133_5_gram117_run0 : Option (Grid 12) := box12133_5_gram117_run0Rows.map Grid.ofRows
private theorem box12133_5_gram117_run0_eq : (box12133_5_gram115_right.bind (run row12133Orientation.signs 12 0xb0626032b2312130321021b33240214042b3324042104081)) = box12133_5_gram117_run0 := by decide +kernel

private theorem box12133_5_gram117_run : box12133_5_gram115_right.bind (run row12133Orientation.signs 12 0xb0626032b2312130321021b33240214042b3324042104081) = box12133_5_gram117_run0 :=
  box12133_5_gram117_run0_eq

def box12133_5_gram117 : Tree 12 := .close 12 0xb0626032b2312130321021b33240214042b3324042104081
private theorem box12133_5_gram117_checked : box12133_5_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram115_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram117_run (by decide +kernel)

def box12133_5_gram115 : Tree 12 := .split 16 0x42a554b8b580b0434031b38443b1b38443b1b384b184b498b198918481434381 1 8 (172504118515557) box12133_5_gram116 box12133_5_gram117
private theorem box12133_5_gram115_checked : box12133_5_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram113_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram115_run box12133_5_gram115_left_eq box12133_5_gram115_right_eq box12133_5_gram116_checked box12133_5_gram117_checked

def box12133_5_gram113 : Tree 12 := .split 1 0x42a1 4 8 (44891883535399) box12133_5_gram114 box12133_5_gram115
private theorem box12133_5_gram113_checked : box12133_5_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram112_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram113_run box12133_5_gram113_left_eq box12133_5_gram113_right_eq box12133_5_gram114_checked box12133_5_gram115_checked

private theorem box12133_5_gram118_run : box12133_5_gram112_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram112_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram112_right

private def box12133_5_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram112_right 0 0 4 8 (44891883535399) false).map Grid.toRows)
private def box12133_5_gram118_left : Option (Grid 12) := box12133_5_gram118_leftRows.map Grid.ofRows
private theorem box12133_5_gram118_left_eq : splitChild? row12133Orientation.signs box12133_5_gram112_right 0 0 4 8 (44891883535399) false = box12133_5_gram118_left := by decide +kernel

private def box12133_5_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram112_right 0 0 4 8 (44891883535399) true).map Grid.toRows)
private def box12133_5_gram118_right : Option (Grid 12) := box12133_5_gram118_rightRows.map Grid.ofRows
private theorem box12133_5_gram118_right_eq : splitChild? row12133Orientation.signs box12133_5_gram112_right 0 0 4 8 (44891883535399) true = box12133_5_gram118_right := by decide +kernel

private def box12133_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram118_left.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a251b031803151a9b1985098ba8551a48143a941a841903154b851b8b498b3989384b1849184))).map Grid.toRows)
private def box12133_5_gram119_run0 : Option (Grid 12) := box12133_5_gram119_run0Rows.map Grid.ofRows
private theorem box12133_5_gram119_run0_eq : (box12133_5_gram118_left.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a251b031803151a9b1985098ba8551a48143a941a841903154b851b8b498b3989384b1849184)) = box12133_5_gram119_run0 := by decide +kernel

private theorem box12133_5_gram119_run : box12133_5_gram118_left.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a251b031803151a9b1985098ba8551a48143a941a841903154b851b8b498b3989384b1849184) = box12133_5_gram119_run0 :=
  box12133_5_gram119_run0_eq

def box12133_5_gram119 : Tree 12 := .close 23 0xb052b2a1b5815081a251b031803151a9b1985098ba8551a48143a941a841903154b851b8b498b3989384b1849184
private theorem box12133_5_gram119_checked : box12133_5_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram118_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram119_run (by decide +kernel)

private def box12133_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram118_right.bind (run row12133Orientation.signs 24 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a841b58054b8b498b384b1849184b08481434381))).map Grid.toRows)
private def box12133_5_gram120_run0 : Option (Grid 12) := box12133_5_gram120_run0Rows.map Grid.ofRows
private theorem box12133_5_gram120_run0_eq : (box12133_5_gram118_right.bind (run row12133Orientation.signs 24 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a841b58054b8b498b384b1849184b08481434381)) = box12133_5_gram120_run0 := by decide +kernel

private theorem box12133_5_gram120_run : box12133_5_gram118_right.bind (run row12133Orientation.signs 24 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a841b58054b8b498b384b1849184b08481434381) = box12133_5_gram120_run0 :=
  box12133_5_gram120_run0_eq

def box12133_5_gram120 : Tree 12 := .close 24 0x108551a454b8b5a1ba41b198ba8551a4ba94b1845183814343b1a941a841b58054b8b498b384b1849184b08481434381
private theorem box12133_5_gram120_checked : box12133_5_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram118_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram120_run (by decide +kernel)

def box12133_5_gram118 : Tree 12 := .split 0 0x0 4 8 (44891883535399) box12133_5_gram119 box12133_5_gram120
private theorem box12133_5_gram118_checked : box12133_5_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram112_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram118_run box12133_5_gram118_left_eq box12133_5_gram118_right_eq box12133_5_gram119_checked box12133_5_gram120_checked

def box12133_5_gram112 : Tree 12 := .split 14 0x80314031b5805398938181434381b0318031b498b198918481434381 1 10 (42361172280489) box12133_5_gram113 box12133_5_gram118
private theorem box12133_5_gram112_checked : box12133_5_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram111_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram112_run box12133_5_gram112_left_eq box12133_5_gram112_right_eq box12133_5_gram113_checked box12133_5_gram118_checked

private def box12133_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram111_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_5_gram121_run0 : Option (Grid 12) := box12133_5_gram121_run0Rows.map Grid.ofRows
private theorem box12133_5_gram121_run0_eq : (box12133_5_gram111_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_5_gram121_run0 := by decide +kernel

private theorem box12133_5_gram121_run : box12133_5_gram111_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_5_gram121_run0 :=
  box12133_5_gram121_run0_eq

private def box12133_5_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram121_run0 0 0 1 10 (42361172280489) false).map Grid.toRows)
private def box12133_5_gram121_left : Option (Grid 12) := box12133_5_gram121_leftRows.map Grid.ofRows
private theorem box12133_5_gram121_left_eq : splitChild? row12133Orientation.signs box12133_5_gram121_run0 0 0 1 10 (42361172280489) false = box12133_5_gram121_left := by decide +kernel

private def box12133_5_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram121_run0 0 0 1 10 (42361172280489) true).map Grid.toRows)
private def box12133_5_gram121_right : Option (Grid 12) := box12133_5_gram121_rightRows.map Grid.ofRows
private theorem box12133_5_gram121_right_eq : splitChild? row12133Orientation.signs box12133_5_gram121_run0 0 0 1 10 (42361172280489) true = box12133_5_gram121_right := by decide +kernel

private def box12133_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram121_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_5_gram122_run0 : Option (Grid 12) := box12133_5_gram122_run0Rows.map Grid.ofRows
private theorem box12133_5_gram122_run0_eq : (box12133_5_gram121_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_5_gram122_run0 := by decide +kernel

private theorem box12133_5_gram122_run : box12133_5_gram121_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_5_gram122_run0 :=
  box12133_5_gram122_run0_eq

private def box12133_5_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram122_run0 0 0 1 8 (183192446181761) false).map Grid.toRows)
private def box12133_5_gram122_left : Option (Grid 12) := box12133_5_gram122_leftRows.map Grid.ofRows
private theorem box12133_5_gram122_left_eq : splitChild? row12133Orientation.signs box12133_5_gram122_run0 0 0 1 8 (183192446181761) false = box12133_5_gram122_left := by decide +kernel

private def box12133_5_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram122_run0 0 0 1 8 (183192446181761) true).map Grid.toRows)
private def box12133_5_gram122_right : Option (Grid 12) := box12133_5_gram122_rightRows.map Grid.ofRows
private theorem box12133_5_gram122_right_eq : splitChild? row12133Orientation.signs box12133_5_gram122_run0 0 0 1 8 (183192446181761) true = box12133_5_gram122_right := by decide +kernel

private def box12133_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram122_left.bind (run row12133Orientation.signs 2 0x97b48031))).map Grid.toRows)
private def box12133_5_gram123_run0 : Option (Grid 12) := box12133_5_gram123_run0Rows.map Grid.ofRows
private theorem box12133_5_gram123_run0_eq : (box12133_5_gram122_left.bind (run row12133Orientation.signs 2 0x97b48031)) = box12133_5_gram123_run0 := by decide +kernel

private theorem box12133_5_gram123_run : box12133_5_gram122_left.bind (run row12133Orientation.signs 2 0x97b48031) = box12133_5_gram123_run0 :=
  box12133_5_gram123_run0_eq

private def box12133_5_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram123_run0 0 0 4 8 (79481882673199) false).map Grid.toRows)
private def box12133_5_gram123_left : Option (Grid 12) := box12133_5_gram123_leftRows.map Grid.ofRows
private theorem box12133_5_gram123_left_eq : splitChild? row12133Orientation.signs box12133_5_gram123_run0 0 0 4 8 (79481882673199) false = box12133_5_gram123_left := by decide +kernel

private def box12133_5_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram123_run0 0 0 4 8 (79481882673199) true).map Grid.toRows)
private def box12133_5_gram123_right : Option (Grid 12) := box12133_5_gram123_rightRows.map Grid.ofRows
private theorem box12133_5_gram123_right_eq : splitChild? row12133Orientation.signs box12133_5_gram123_run0 0 0 4 8 (79481882673199) true = box12133_5_gram123_right := by decide +kernel

private def box12133_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram123_left.bind (run row12133Orientation.signs 32 0x40b880b440b3b0626072b27172b670b3b043b271403172b6b7a1b271ba5172b65183b243b7a1ba515398ba85a871b5808795b04375a19751b3849384518343b175a1ba71b73140315398ba84b3849384b184518343b1b4985398b198b384938491844381a841))).map Grid.toRows)
private def box12133_5_gram124_run0 : Option (Grid 12) := box12133_5_gram124_run0Rows.map Grid.ofRows
private theorem box12133_5_gram124_run0_eq : (box12133_5_gram123_left.bind (run row12133Orientation.signs 32 0x40b880b440b3b0626072b27172b670b3b043b271403172b6b7a1b271ba5172b65183b243b7a1ba515398ba85a871b5808795b04375a19751b3849384518343b175a1ba71b73140315398ba84b3849384b184518343b1b4985398b198b384938491844381a841)) = box12133_5_gram124_run0 := by decide +kernel

private def box12133_5_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram124_run0.bind (run row12133Orientation.signs 19 0x40b880b440b3b0626072b27172b670b3b043b271403172b6b7a1b271ba5172b65183b243b7a1))).map Grid.toRows)
private def box12133_5_gram124_run32 : Option (Grid 12) := box12133_5_gram124_run32Rows.map Grid.ofRows
private theorem box12133_5_gram124_run32_eq : (box12133_5_gram124_run0.bind (run row12133Orientation.signs 19 0x40b880b440b3b0626072b27172b670b3b043b271403172b6b7a1b271ba5172b65183b243b7a1)) = box12133_5_gram124_run32 := by decide +kernel

private theorem box12133_5_gram124_run : box12133_5_gram123_left.bind (run row12133Orientation.signs 51 0x40b880b440b3b0626072b27172b670b3b043b271403172b6b7a1b271ba5172b65183b243b7a1ba515398ba85a871b5808795b04375a19751b3849384518343b175a1ba71b73140315398ba84b3849384b184518343b1b4985398b198b384938491844381a841) = box12133_5_gram124_run32 :=
  run_from_eq row12133Orientation.signs 32 19 0x40b880b440b3b0626072b27172b670b3b043b271403172b6b7a1b271ba5172b65183b243b7a1ba515398ba85a871b5808795b04375a19751b3849384518343b175a1ba71b73140315398ba84b3849384b184518343b1b4985398b198b384938491844381a841 box12133_5_gram124_run0_eq (box12133_5_gram124_run32_eq)

def box12133_5_gram124 : Tree 12 := .close 51 0x40b880b440b3b0626072b27172b670b3b043b271403172b6b7a1b271ba5172b65183b243b7a1ba515398ba85a871b5808795b04375a19751b3849384518343b175a1ba71b73140315398ba84b3849384b184518343b1b4985398b198b384938491844381a841
private theorem box12133_5_gram124_checked : box12133_5_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram123_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram124_run (by decide +kernel)

private def box12133_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram123_right.bind (run row12133Orientation.signs 32 0x703272b132b172a1a2512130321021b7518772b6b7a687b4b38474b370b3b04374b143b1b7a175a1b2a1ba71ba51a6b7b7a6b384518343b1b7a1ba71ba41b731b580b4985398b198ba84b38493849184b08443814081))).map Grid.toRows)
private def box12133_5_gram125_run0 : Option (Grid 12) := box12133_5_gram125_run0Rows.map Grid.ofRows
private theorem box12133_5_gram125_run0_eq : (box12133_5_gram123_right.bind (run row12133Orientation.signs 32 0x703272b132b172a1a2512130321021b7518772b6b7a687b4b38474b370b3b04374b143b1b7a175a1b2a1ba71ba51a6b7b7a6b384518343b1b7a1ba71ba41b731b580b4985398b198ba84b38493849184b08443814081)) = box12133_5_gram125_run0 := by decide +kernel

private def box12133_5_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram125_run0.bind (run row12133Orientation.signs 11 0x703272b132b172a1a2512130321021b7518772b6b7a6))).map Grid.toRows)
private def box12133_5_gram125_run32 : Option (Grid 12) := box12133_5_gram125_run32Rows.map Grid.ofRows
private theorem box12133_5_gram125_run32_eq : (box12133_5_gram125_run0.bind (run row12133Orientation.signs 11 0x703272b132b172a1a2512130321021b7518772b6b7a6)) = box12133_5_gram125_run32 := by decide +kernel

private theorem box12133_5_gram125_run : box12133_5_gram123_right.bind (run row12133Orientation.signs 43 0x703272b132b172a1a2512130321021b7518772b6b7a687b4b38474b370b3b04374b143b1b7a175a1b2a1ba71ba51a6b7b7a6b384518343b1b7a1ba71ba41b731b580b4985398b198ba84b38493849184b08443814081) = box12133_5_gram125_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0x703272b132b172a1a2512130321021b7518772b6b7a687b4b38474b370b3b04374b143b1b7a175a1b2a1ba71ba51a6b7b7a6b384518343b1b7a1ba71ba41b731b580b4985398b198ba84b38493849184b08443814081 box12133_5_gram125_run0_eq (box12133_5_gram125_run32_eq)

def box12133_5_gram125 : Tree 12 := .close 43 0x703272b132b172a1a2512130321021b7518772b6b7a687b4b38474b370b3b04374b143b1b7a175a1b2a1ba71ba51a6b7b7a6b384518343b1b7a1ba71ba41b731b580b4985398b198ba84b38493849184b08443814081
private theorem box12133_5_gram125_checked : box12133_5_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram123_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram125_run (by decide +kernel)

def box12133_5_gram123 : Tree 12 := .split 2 0x97b48031 4 8 (79481882673199) box12133_5_gram124 box12133_5_gram125
private theorem box12133_5_gram123_checked : box12133_5_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram122_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram123_run box12133_5_gram123_left_eq box12133_5_gram123_right_eq box12133_5_gram124_checked box12133_5_gram125_checked

private def box12133_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram122_right.bind (run row12133Orientation.signs 8 0x403143b1b198b3849184408343818031))).map Grid.toRows)
private def box12133_5_gram126_run0 : Option (Grid 12) := box12133_5_gram126_run0Rows.map Grid.ofRows
private theorem box12133_5_gram126_run0_eq : (box12133_5_gram122_right.bind (run row12133Orientation.signs 8 0x403143b1b198b3849184408343818031)) = box12133_5_gram126_run0 := by decide +kernel

private theorem box12133_5_gram126_run : box12133_5_gram122_right.bind (run row12133Orientation.signs 8 0x403143b1b198b3849184408343818031) = box12133_5_gram126_run0 :=
  box12133_5_gram126_run0_eq

private def box12133_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram126_run0 0 0 4 8 (79481882673199) false).map Grid.toRows)
private def box12133_5_gram126_left : Option (Grid 12) := box12133_5_gram126_leftRows.map Grid.ofRows
private theorem box12133_5_gram126_left_eq : splitChild? row12133Orientation.signs box12133_5_gram126_run0 0 0 4 8 (79481882673199) false = box12133_5_gram126_left := by decide +kernel

private def box12133_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram126_run0 0 0 4 8 (79481882673199) true).map Grid.toRows)
private def box12133_5_gram126_right : Option (Grid 12) := box12133_5_gram126_rightRows.map Grid.ofRows
private theorem box12133_5_gram126_right_eq : splitChild? row12133Orientation.signs box12133_5_gram126_run0 0 0 4 8 (79481882673199) true = box12133_5_gram126_right := by decide +kernel

private def box12133_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram126_left.bind (run row12133Orientation.signs 22 0xb0626032b2312130321021b3324042b3b243b04343b140313240b384408343b18031b498b198b38491848143))).map Grid.toRows)
private def box12133_5_gram127_run0 : Option (Grid 12) := box12133_5_gram127_run0Rows.map Grid.ofRows
private theorem box12133_5_gram127_run0_eq : (box12133_5_gram126_left.bind (run row12133Orientation.signs 22 0xb0626032b2312130321021b3324042b3b243b04343b140313240b384408343b18031b498b198b38491848143)) = box12133_5_gram127_run0 := by decide +kernel

private theorem box12133_5_gram127_run : box12133_5_gram126_left.bind (run row12133Orientation.signs 22 0xb0626032b2312130321021b3324042b3b243b04343b140313240b384408343b18031b498b198b38491848143) = box12133_5_gram127_run0 :=
  box12133_5_gram127_run0_eq

def box12133_5_gram127 : Tree 12 := .close 22 0xb0626032b2312130321021b3324042b3b243b04343b140313240b384408343b18031b498b198b38491848143
private theorem box12133_5_gram127_checked : box12133_5_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram126_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram127_run (by decide +kernel)

private def box12133_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram126_right.bind (run row12133Orientation.signs 26 0xb2434210213032955183b58095809280539850989384908470b3b04343b14031b38443b1b38443b1903164b9b498b19893849184))).map Grid.toRows)
private def box12133_5_gram128_run0 : Option (Grid 12) := box12133_5_gram128_run0Rows.map Grid.ofRows
private theorem box12133_5_gram128_run0_eq : (box12133_5_gram126_right.bind (run row12133Orientation.signs 26 0xb2434210213032955183b58095809280539850989384908470b3b04343b14031b38443b1b38443b1903164b9b498b19893849184)) = box12133_5_gram128_run0 := by decide +kernel

private theorem box12133_5_gram128_run : box12133_5_gram126_right.bind (run row12133Orientation.signs 26 0xb2434210213032955183b58095809280539850989384908470b3b04343b14031b38443b1b38443b1903164b9b498b19893849184) = box12133_5_gram128_run0 :=
  box12133_5_gram128_run0_eq

private def box12133_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram128_run0 0 0 1 10 (30672363259087) false).map Grid.toRows)
private def box12133_5_gram128_left : Option (Grid 12) := box12133_5_gram128_leftRows.map Grid.ofRows
private theorem box12133_5_gram128_left_eq : splitChild? row12133Orientation.signs box12133_5_gram128_run0 0 0 1 10 (30672363259087) false = box12133_5_gram128_left := by decide +kernel

private def box12133_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram128_run0 0 0 1 10 (30672363259087) true).map Grid.toRows)
private def box12133_5_gram128_right : Option (Grid 12) := box12133_5_gram128_rightRows.map Grid.ofRows
private theorem box12133_5_gram128_right_eq : splitChild? row12133Orientation.signs box12133_5_gram128_run0 0 0 1 10 (30672363259087) true = box12133_5_gram128_right := by decide +kernel

private def box12133_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram128_left.bind (run row12133Orientation.signs 24 0x40b8b062b2313240213042b3324040b3b062607363b470a164a7a0737430a3b470a1ba51ba85a07342a1a841a341a041))).map Grid.toRows)
private def box12133_5_gram129_run0 : Option (Grid 12) := box12133_5_gram129_run0Rows.map Grid.ofRows
private theorem box12133_5_gram129_run0_eq : (box12133_5_gram128_left.bind (run row12133Orientation.signs 24 0x40b8b062b2313240213042b3324040b3b062607363b470a164a7a0737430a3b470a1ba51ba85a07342a1a841a341a041)) = box12133_5_gram129_run0 := by decide +kernel

private theorem box12133_5_gram129_run : box12133_5_gram128_left.bind (run row12133Orientation.signs 24 0x40b8b062b2313240213042b3324040b3b062607363b470a164a7a0737430a3b470a1ba51ba85a07342a1a841a341a041) = box12133_5_gram129_run0 :=
  box12133_5_gram129_run0_eq

def box12133_5_gram129 : Tree 12 := .close 24 0x40b8b062b2313240213042b3324040b3b062607363b470a164a7a0737430a3b470a1ba51ba85a07342a1a841a341a041
private theorem box12133_5_gram129_checked : box12133_5_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram128_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram129_run (by decide +kernel)

private def box12133_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram128_right.bind (run row12133Orientation.signs 15 0xb3212130321021b772b6b7a6b1a4b7a1ba41ba85a8b4b1a4ba85ba84a841))).map Grid.toRows)
private def box12133_5_gram130_run0 : Option (Grid 12) := box12133_5_gram130_run0Rows.map Grid.ofRows
private theorem box12133_5_gram130_run0_eq : (box12133_5_gram128_right.bind (run row12133Orientation.signs 15 0xb3212130321021b772b6b7a6b1a4b7a1ba41ba85a8b4b1a4ba85ba84a841)) = box12133_5_gram130_run0 := by decide +kernel

private theorem box12133_5_gram130_run : box12133_5_gram128_right.bind (run row12133Orientation.signs 15 0xb3212130321021b772b6b7a6b1a4b7a1ba41ba85a8b4b1a4ba85ba84a841) = box12133_5_gram130_run0 :=
  box12133_5_gram130_run0_eq

def box12133_5_gram130 : Tree 12 := .close 15 0xb3212130321021b772b6b7a6b1a4b7a1ba41ba85a8b4b1a4ba85ba84a841
private theorem box12133_5_gram130_checked : box12133_5_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram128_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram130_run (by decide +kernel)

def box12133_5_gram128 : Tree 12 := .split 26 0xb2434210213032955183b58095809280539850989384908470b3b04343b14031b38443b1b38443b1903164b9b498b19893849184 1 10 (30672363259087) box12133_5_gram129 box12133_5_gram130
private theorem box12133_5_gram128_checked : box12133_5_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram126_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram128_run box12133_5_gram128_left_eq box12133_5_gram128_right_eq box12133_5_gram129_checked box12133_5_gram130_checked

def box12133_5_gram126 : Tree 12 := .split 8 0x403143b1b198b3849184408343818031 4 8 (79481882673199) box12133_5_gram127 box12133_5_gram128
private theorem box12133_5_gram126_checked : box12133_5_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram122_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram126_run box12133_5_gram126_left_eq box12133_5_gram126_right_eq box12133_5_gram127_checked box12133_5_gram128_checked

def box12133_5_gram122 : Tree 12 := .split 1 0x42a1 1 8 (183192446181761) box12133_5_gram123 box12133_5_gram126
private theorem box12133_5_gram122_checked : box12133_5_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram121_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram122_run box12133_5_gram122_left_eq box12133_5_gram122_right_eq box12133_5_gram123_checked box12133_5_gram126_checked

private theorem box12133_5_gram131_run : box12133_5_gram121_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram121_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram121_right

private def box12133_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram121_right 0 0 1 8 (183192446181761) false).map Grid.toRows)
private def box12133_5_gram131_left : Option (Grid 12) := box12133_5_gram131_leftRows.map Grid.ofRows
private theorem box12133_5_gram131_left_eq : splitChild? row12133Orientation.signs box12133_5_gram121_right 0 0 1 8 (183192446181761) false = box12133_5_gram131_left := by decide +kernel

private def box12133_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram121_right 0 0 1 8 (183192446181761) true).map Grid.toRows)
private def box12133_5_gram131_right : Option (Grid 12) := box12133_5_gram131_rightRows.map Grid.ofRows
private theorem box12133_5_gram131_right_eq : splitChild? row12133Orientation.signs box12133_5_gram121_right 0 0 1 8 (183192446181761) true = box12133_5_gram131_right := by decide +kernel

private def box12133_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram131_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031))).map Grid.toRows)
private def box12133_5_gram132_run0 : Option (Grid 12) := box12133_5_gram132_run0Rows.map Grid.ofRows
private theorem box12133_5_gram132_run0_eq : (box12133_5_gram131_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031)) = box12133_5_gram132_run0 := by decide +kernel

private theorem box12133_5_gram132_run : box12133_5_gram131_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031) = box12133_5_gram132_run0 :=
  box12133_5_gram132_run0_eq

private def box12133_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram132_run0 0 0 4 8 (79481882673199) false).map Grid.toRows)
private def box12133_5_gram132_left : Option (Grid 12) := box12133_5_gram132_leftRows.map Grid.ofRows
private theorem box12133_5_gram132_left_eq : splitChild? row12133Orientation.signs box12133_5_gram132_run0 0 0 4 8 (79481882673199) false = box12133_5_gram132_left := by decide +kernel

private def box12133_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram132_run0 0 0 4 8 (79481882673199) true).map Grid.toRows)
private def box12133_5_gram132_right : Option (Grid 12) := box12133_5_gram132_rightRows.map Grid.ofRows
private theorem box12133_5_gram132_right_eq : splitChild? row12133Orientation.signs box12133_5_gram132_run0 0 0 4 8 (79481882673199) true = box12133_5_gram132_right := by decide +kernel

private def box12133_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram132_left.bind (run row12133Orientation.signs 32 0x321021ba32a772b6b7a6ba85a8b4a3b4a1b4a3b1b7a1b5a1b2a1ba51a25151a4b384ba4154b8b184518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841))).map Grid.toRows)
private def box12133_5_gram133_run0 : Option (Grid 12) := box12133_5_gram133_run0Rows.map Grid.ofRows
private theorem box12133_5_gram133_run0_eq : (box12133_5_gram132_left.bind (run row12133Orientation.signs 32 0x321021ba32a772b6b7a6ba85a8b4a3b4a1b4a3b1b7a1b5a1b2a1ba51a25151a4b384ba4154b8b184518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841)) = box12133_5_gram133_run0 := by decide +kernel

private def box12133_5_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram133_run0.bind (run row12133Orientation.signs 3 0x321021ba32a7))).map Grid.toRows)
private def box12133_5_gram133_run32 : Option (Grid 12) := box12133_5_gram133_run32Rows.map Grid.ofRows
private theorem box12133_5_gram133_run32_eq : (box12133_5_gram133_run0.bind (run row12133Orientation.signs 3 0x321021ba32a7)) = box12133_5_gram133_run32 := by decide +kernel

private theorem box12133_5_gram133_run : box12133_5_gram132_left.bind (run row12133Orientation.signs 35 0x321021ba32a772b6b7a6ba85a8b4a3b4a1b4a3b1b7a1b5a1b2a1ba51a25151a4b384ba4154b8b184518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841) = box12133_5_gram133_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x321021ba32a772b6b7a6ba85a8b4a3b4a1b4a3b1b7a1b5a1b2a1ba51a25151a4b384ba4154b8b184518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841 box12133_5_gram133_run0_eq (box12133_5_gram133_run32_eq)

def box12133_5_gram133 : Tree 12 := .close 35 0x321021ba32a772b6b7a6ba85a8b4a3b4a1b4a3b1b7a1b5a1b2a1ba51a25151a4b384ba4154b8b184518343b1b5a1ba41b4985398b198ba85ba84b3849384b18491844381a841
private theorem box12133_5_gram133_checked : box12133_5_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram132_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram133_run (by decide +kernel)

private def box12133_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram132_right.bind (run row12133Orientation.signs 27 0xa2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a154b8a6b7ba85a8b4b5a1b2a1ba41b498b1985198ba85ba849184a841))).map Grid.toRows)
private def box12133_5_gram134_run0 : Option (Grid 12) := box12133_5_gram134_run0Rows.map Grid.ofRows
private theorem box12133_5_gram134_run0_eq : (box12133_5_gram132_right.bind (run row12133Orientation.signs 27 0xa2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a154b8a6b7ba85a8b4b5a1b2a1ba41b498b1985198ba85ba849184a841)) = box12133_5_gram134_run0 := by decide +kernel

private theorem box12133_5_gram134_run : box12133_5_gram132_right.bind (run row12133Orientation.signs 27 0xa2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a154b8a6b7ba85a8b4b5a1b2a1ba41b498b1985198ba85ba849184a841) = box12133_5_gram134_run0 :=
  box12133_5_gram134_run0_eq

def box12133_5_gram134 : Tree 12 := .close 27 0xa2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b7a154b8a6b7ba85a8b4b5a1b2a1ba41b498b1985198ba85ba849184a841
private theorem box12133_5_gram134_checked : box12133_5_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram132_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram134_run (by decide +kernel)

def box12133_5_gram132 : Tree 12 := .split 8 0xb580b084518340315398938443818031 4 8 (79481882673199) box12133_5_gram133 box12133_5_gram134
private theorem box12133_5_gram132_checked : box12133_5_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram131_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram132_run box12133_5_gram132_left_eq box12133_5_gram132_right_eq box12133_5_gram133_checked box12133_5_gram134_checked

private def box12133_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram131_right.bind (run row12133Orientation.signs 14 0x51a454b8b580b0434031b38443b19041b198b3849184438140818031))).map Grid.toRows)
private def box12133_5_gram135_run0 : Option (Grid 12) := box12133_5_gram135_run0Rows.map Grid.ofRows
private theorem box12133_5_gram135_run0_eq : (box12133_5_gram131_right.bind (run row12133Orientation.signs 14 0x51a454b8b580b0434031b38443b19041b198b3849184438140818031)) = box12133_5_gram135_run0 := by decide +kernel

private theorem box12133_5_gram135_run : box12133_5_gram131_right.bind (run row12133Orientation.signs 14 0x51a454b8b580b0434031b38443b19041b198b3849184438140818031) = box12133_5_gram135_run0 :=
  box12133_5_gram135_run0_eq

private def box12133_5_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram135_run0 0 0 4 8 (79481882673199) false).map Grid.toRows)
private def box12133_5_gram135_left : Option (Grid 12) := box12133_5_gram135_leftRows.map Grid.ofRows
private theorem box12133_5_gram135_left_eq : splitChild? row12133Orientation.signs box12133_5_gram135_run0 0 0 4 8 (79481882673199) false = box12133_5_gram135_left := by decide +kernel

private def box12133_5_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram135_run0 0 0 4 8 (79481882673199) true).map Grid.toRows)
private def box12133_5_gram135_right : Option (Grid 12) := box12133_5_gram135_rightRows.map Grid.ofRows
private theorem box12133_5_gram135_right_eq : splitChild? row12133Orientation.signs box12133_5_gram135_run0 0 0 4 8 (79481882673199) true = box12133_5_gram135_right := by decide +kernel

private def box12133_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram135_left.bind (run row12133Orientation.signs 24 0xb052b5a1b2a150a1ba51a251ba41a04151a9b19851985098ba8551a4ba9490844083a941a841803154b8b49891848143))).map Grid.toRows)
private def box12133_5_gram136_run0 : Option (Grid 12) := box12133_5_gram136_run0Rows.map Grid.ofRows
private theorem box12133_5_gram136_run0_eq : (box12133_5_gram135_left.bind (run row12133Orientation.signs 24 0xb052b5a1b2a150a1ba51a251ba41a04151a9b19851985098ba8551a4ba9490844083a941a841803154b8b49891848143)) = box12133_5_gram136_run0 := by decide +kernel

private theorem box12133_5_gram136_run : box12133_5_gram135_left.bind (run row12133Orientation.signs 24 0xb052b5a1b2a150a1ba51a251ba41a04151a9b19851985098ba8551a4ba9490844083a941a841803154b8b49891848143) = box12133_5_gram136_run0 :=
  box12133_5_gram136_run0_eq

def box12133_5_gram136 : Tree 12 := .close 24 0xb052b5a1b2a150a1ba51a251ba41a04151a9b19851985098ba8551a4ba9490844083a941a841803154b8b49891848143
private theorem box12133_5_gram136_checked : box12133_5_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram135_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram136_run (by decide +kernel)

private def box12133_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram135_right.bind (run row12133Orientation.signs 29 0xa194a95454a1a951a94151ba95b854b8ba85a8b4a1b4b1a451a4b5a1ba4154b8ba85a8b4b1a4b5935183b4985398b198ba85ba8493849184a841))).map Grid.toRows)
private def box12133_5_gram137_run0 : Option (Grid 12) := box12133_5_gram137_run0Rows.map Grid.ofRows
private theorem box12133_5_gram137_run0_eq : (box12133_5_gram135_right.bind (run row12133Orientation.signs 29 0xa194a95454a1a951a94151ba95b854b8ba85a8b4a1b4b1a451a4b5a1ba4154b8ba85a8b4b1a4b5935183b4985398b198ba85ba8493849184a841)) = box12133_5_gram137_run0 := by decide +kernel

private theorem box12133_5_gram137_run : box12133_5_gram135_right.bind (run row12133Orientation.signs 29 0xa194a95454a1a951a94151ba95b854b8ba85a8b4a1b4b1a451a4b5a1ba4154b8ba85a8b4b1a4b5935183b4985398b198ba85ba8493849184a841) = box12133_5_gram137_run0 :=
  box12133_5_gram137_run0_eq

def box12133_5_gram137 : Tree 12 := .close 29 0xa194a95454a1a951a94151ba95b854b8ba85a8b4a1b4b1a451a4b5a1ba4154b8ba85a8b4b1a4b5935183b4985398b198ba85ba8493849184a841
private theorem box12133_5_gram137_checked : box12133_5_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram135_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram137_run (by decide +kernel)

def box12133_5_gram135 : Tree 12 := .split 14 0x51a454b8b580b0434031b38443b19041b198b3849184438140818031 4 8 (79481882673199) box12133_5_gram136 box12133_5_gram137
private theorem box12133_5_gram135_checked : box12133_5_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram131_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram135_run box12133_5_gram135_left_eq box12133_5_gram135_right_eq box12133_5_gram136_checked box12133_5_gram137_checked

def box12133_5_gram131 : Tree 12 := .split 0 0x0 1 8 (183192446181761) box12133_5_gram132 box12133_5_gram135
private theorem box12133_5_gram131_checked : box12133_5_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram121_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram131_run box12133_5_gram131_left_eq box12133_5_gram131_right_eq box12133_5_gram132_checked box12133_5_gram135_checked

def box12133_5_gram121 : Tree 12 := .split 1 0xb498 1 10 (42361172280489) box12133_5_gram122 box12133_5_gram131
private theorem box12133_5_gram121_checked : box12133_5_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram111_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram121_run box12133_5_gram121_left_eq box12133_5_gram121_right_eq box12133_5_gram122_checked box12133_5_gram131_checked

def box12133_5_gram111 : Tree 12 := .split 1 0x8431 4 8 (62186883104299) box12133_5_gram112 box12133_5_gram121
theorem box12133_5_gram111_checked : box12133_5_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram69_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram111_run box12133_5_gram111_left_eq box12133_5_gram111_right_eq box12133_5_gram112_checked box12133_5_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
