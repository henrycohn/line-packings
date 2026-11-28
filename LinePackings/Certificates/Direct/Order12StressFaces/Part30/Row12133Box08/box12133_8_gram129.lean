module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram79_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_8_gram129_run0 : Option (Grid 12) := box12133_8_gram129_run0Rows.map Grid.ofRows
private theorem box12133_8_gram129_run0_eq : (box12133_8_gram79_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_8_gram129_run0 := by decide +kernel

private theorem box12133_8_gram129_run : box12133_8_gram79_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_8_gram129_run0 :=
  box12133_8_gram129_run0_eq

private def box12133_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram129_run0 0 0 4 8 (64613075098703) false).map Grid.toRows)
private def box12133_8_gram129_left : Option (Grid 12) := box12133_8_gram129_leftRows.map Grid.ofRows
private theorem box12133_8_gram129_left_eq : splitChild? row12133Orientation.signs box12133_8_gram129_run0 0 0 4 8 (64613075098703) false = box12133_8_gram129_left := by decide +kernel

private def box12133_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram129_run0 0 0 4 8 (64613075098703) true).map Grid.toRows)
private def box12133_8_gram129_right : Option (Grid 12) := box12133_8_gram129_rightRows.map Grid.ofRows
private theorem box12133_8_gram129_right_eq : splitChild? row12133Orientation.signs box12133_8_gram129_run0 0 0 4 8 (64613075098703) true = box12133_8_gram129_right := by decide +kernel

private def box12133_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram129_left.bind (run row12133Orientation.signs 12 0xb580b03180314031b198814393814381b498918481434381))).map Grid.toRows)
private def box12133_8_gram130_run0 : Option (Grid 12) := box12133_8_gram130_run0Rows.map Grid.ofRows
private theorem box12133_8_gram130_run0_eq : (box12133_8_gram129_left.bind (run row12133Orientation.signs 12 0xb580b03180314031b198814393814381b498918481434381)) = box12133_8_gram130_run0 := by decide +kernel

private theorem box12133_8_gram130_run : box12133_8_gram129_left.bind (run row12133Orientation.signs 12 0xb580b03180314031b198814393814381b498918481434381) = box12133_8_gram130_run0 :=
  box12133_8_gram130_run0_eq

private def box12133_8_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram130_run0 0 0 1 10 (45341255885944) false).map Grid.toRows)
private def box12133_8_gram130_left : Option (Grid 12) := box12133_8_gram130_leftRows.map Grid.ofRows
private theorem box12133_8_gram130_left_eq : splitChild? row12133Orientation.signs box12133_8_gram130_run0 0 0 1 10 (45341255885944) false = box12133_8_gram130_left := by decide +kernel

private def box12133_8_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram130_run0 0 0 1 10 (45341255885944) true).map Grid.toRows)
private def box12133_8_gram130_right : Option (Grid 12) := box12133_8_gram130_rightRows.map Grid.ofRows
private theorem box12133_8_gram130_right_eq : splitChild? row12133Orientation.signs box12133_8_gram130_run0 0 0 1 10 (45341255885944) true = box12133_8_gram130_right := by decide +kernel

private def box12133_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram130_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_8_gram131_run0 : Option (Grid 12) := box12133_8_gram131_run0Rows.map Grid.ofRows
private theorem box12133_8_gram131_run0_eq : (box12133_8_gram130_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_8_gram131_run0 := by decide +kernel

private theorem box12133_8_gram131_run : box12133_8_gram130_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_8_gram131_run0 :=
  box12133_8_gram131_run0_eq

private def box12133_8_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram131_run0 0 0 4 8 (47348500392591) false).map Grid.toRows)
private def box12133_8_gram131_left : Option (Grid 12) := box12133_8_gram131_leftRows.map Grid.ofRows
private theorem box12133_8_gram131_left_eq : splitChild? row12133Orientation.signs box12133_8_gram131_run0 0 0 4 8 (47348500392591) false = box12133_8_gram131_left := by decide +kernel

private def box12133_8_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram131_run0 0 0 4 8 (47348500392591) true).map Grid.toRows)
private def box12133_8_gram131_right : Option (Grid 12) := box12133_8_gram131_rightRows.map Grid.ofRows
private theorem box12133_8_gram131_right_eq : splitChild? row12133Orientation.signs box12133_8_gram131_run0 0 0 4 8 (47348500392591) true = box12133_8_gram131_right := by decide +kernel

private def box12133_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram131_left.bind (run row12133Orientation.signs 32 0xb13232b1b231b3212130321021b3324021304210b198b38442b3b493814343b14031324021304210b198b49343b193814081803140313240b3989384b493814343b19381408180314031b498b398b1989384918481434381))).map Grid.toRows)
private def box12133_8_gram132_run0 : Option (Grid 12) := box12133_8_gram132_run0Rows.map Grid.ofRows
private theorem box12133_8_gram132_run0_eq : (box12133_8_gram131_left.bind (run row12133Orientation.signs 32 0xb13232b1b231b3212130321021b3324021304210b198b38442b3b493814343b14031324021304210b198b49343b193814081803140313240b3989384b493814343b19381408180314031b498b398b1989384918481434381)) = box12133_8_gram132_run0 := by decide +kernel

private def box12133_8_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram132_run0.bind (run row12133Orientation.signs 12 0xb13232b1b231b3212130321021b3324021304210b198b384))).map Grid.toRows)
private def box12133_8_gram132_run32 : Option (Grid 12) := box12133_8_gram132_run32Rows.map Grid.ofRows
private theorem box12133_8_gram132_run32_eq : (box12133_8_gram132_run0.bind (run row12133Orientation.signs 12 0xb13232b1b231b3212130321021b3324021304210b198b384)) = box12133_8_gram132_run32 := by decide +kernel

private theorem box12133_8_gram132_run : box12133_8_gram131_left.bind (run row12133Orientation.signs 44 0xb13232b1b231b3212130321021b3324021304210b198b38442b3b493814343b14031324021304210b198b49343b193814081803140313240b3989384b493814343b19381408180314031b498b398b1989384918481434381) = box12133_8_gram132_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xb13232b1b231b3212130321021b3324021304210b198b38442b3b493814343b14031324021304210b198b49343b193814081803140313240b3989384b493814343b19381408180314031b498b398b1989384918481434381 box12133_8_gram132_run0_eq (box12133_8_gram132_run32_eq)

def box12133_8_gram132 : Tree 12 := .close 44 0xb13232b1b231b3212130321021b3324021304210b198b38442b3b493814343b14031324021304210b198b49343b193814081803140313240b3989384b493814343b19381408180314031b498b398b1989384918481434381
private theorem box12133_8_gram132_checked : box12133_8_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram131_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram132_run (by decide +kernel)

private def box12133_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram131_right.bind (run row12133Orientation.signs 6 0x4031814343b1b384b4984381))).map Grid.toRows)
private def box12133_8_gram133_run0 : Option (Grid 12) := box12133_8_gram133_run0Rows.map Grid.ofRows
private theorem box12133_8_gram133_run0_eq : (box12133_8_gram131_right.bind (run row12133Orientation.signs 6 0x4031814343b1b384b4984381)) = box12133_8_gram133_run0 := by decide +kernel

private theorem box12133_8_gram133_run : box12133_8_gram131_right.bind (run row12133Orientation.signs 6 0x4031814343b1b384b4984381) = box12133_8_gram133_run0 :=
  box12133_8_gram133_run0_eq

private def box12133_8_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram133_run0 0 0 1 8 (174078588110000) false).map Grid.toRows)
private def box12133_8_gram133_left : Option (Grid 12) := box12133_8_gram133_leftRows.map Grid.ofRows
private theorem box12133_8_gram133_left_eq : splitChild? row12133Orientation.signs box12133_8_gram133_run0 0 0 1 8 (174078588110000) false = box12133_8_gram133_left := by decide +kernel

private def box12133_8_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram133_run0 0 0 1 8 (174078588110000) true).map Grid.toRows)
private def box12133_8_gram133_right : Option (Grid 12) := box12133_8_gram133_rightRows.map Grid.ofRows
private theorem box12133_8_gram133_right_eq : splitChild? row12133Orientation.signs box12133_8_gram133_run0 0 0 1 8 (174078588110000) true = box12133_8_gram133_right := by decide +kernel

private def box12133_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram133_left.bind (run row12133Orientation.signs 26 0xb0626032b2312130321021b3214042b3324042b33240421042a5b231403154b8b38443b1b580b198b384b184b084438140818031))).map Grid.toRows)
private def box12133_8_gram134_run0 : Option (Grid 12) := box12133_8_gram134_run0Rows.map Grid.ofRows
private theorem box12133_8_gram134_run0_eq : (box12133_8_gram133_left.bind (run row12133Orientation.signs 26 0xb0626032b2312130321021b3214042b3324042b33240421042a5b231403154b8b38443b1b580b198b384b184b084438140818031)) = box12133_8_gram134_run0 := by decide +kernel

private theorem box12133_8_gram134_run : box12133_8_gram133_left.bind (run row12133Orientation.signs 26 0xb0626032b2312130321021b3214042b3324042b33240421042a5b231403154b8b38443b1b580b198b384b184b084438140818031) = box12133_8_gram134_run0 :=
  box12133_8_gram134_run0_eq

def box12133_8_gram134 : Tree 12 := .close 26 0xb0626032b2312130321021b3214042b3324042b33240421042a5b231403154b8b38443b1b580b198b384b184b084438140818031
private theorem box12133_8_gram134_checked : box12133_8_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram133_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram134_run (by decide +kernel)

private def box12133_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram133_right.bind (run row12133Orientation.signs 21 0xb062603232b1b2312130321021b33240b38442b343b1b2313240b498b198b3849184b084408384318031))).map Grid.toRows)
private def box12133_8_gram135_run0 : Option (Grid 12) := box12133_8_gram135_run0Rows.map Grid.ofRows
private theorem box12133_8_gram135_run0_eq : (box12133_8_gram133_right.bind (run row12133Orientation.signs 21 0xb062603232b1b2312130321021b33240b38442b343b1b2313240b498b198b3849184b084408384318031)) = box12133_8_gram135_run0 := by decide +kernel

private theorem box12133_8_gram135_run : box12133_8_gram133_right.bind (run row12133Orientation.signs 21 0xb062603232b1b2312130321021b33240b38442b343b1b2313240b498b198b3849184b084408384318031) = box12133_8_gram135_run0 :=
  box12133_8_gram135_run0_eq

def box12133_8_gram135 : Tree 12 := .close 21 0xb062603232b1b2312130321021b33240b38442b343b1b2313240b498b198b3849184b084408384318031
private theorem box12133_8_gram135_checked : box12133_8_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram133_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram135_run (by decide +kernel)

def box12133_8_gram133 : Tree 12 := .split 6 0x4031814343b1b384b4984381 1 8 (174078588110000) box12133_8_gram134 box12133_8_gram135
private theorem box12133_8_gram133_checked : box12133_8_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram131_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram133_run box12133_8_gram133_left_eq box12133_8_gram133_right_eq box12133_8_gram134_checked box12133_8_gram135_checked

def box12133_8_gram131 : Tree 12 := .split 1 0x42a1 4 8 (47348500392591) box12133_8_gram132 box12133_8_gram133
private theorem box12133_8_gram131_checked : box12133_8_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram130_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram131_run box12133_8_gram131_left_eq box12133_8_gram131_right_eq box12133_8_gram132_checked box12133_8_gram133_checked

private theorem box12133_8_gram136_run : box12133_8_gram130_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram130_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram130_right

private def box12133_8_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram130_right 0 0 4 8 (47348500392591) false).map Grid.toRows)
private def box12133_8_gram136_left : Option (Grid 12) := box12133_8_gram136_leftRows.map Grid.ofRows
private theorem box12133_8_gram136_left_eq : splitChild? row12133Orientation.signs box12133_8_gram130_right 0 0 4 8 (47348500392591) false = box12133_8_gram136_left := by decide +kernel

private def box12133_8_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram130_right 0 0 4 8 (47348500392591) true).map Grid.toRows)
private def box12133_8_gram136_right : Option (Grid 12) := box12133_8_gram136_rightRows.map Grid.ofRows
private theorem box12133_8_gram136_right_eq : splitChild? row12133Orientation.signs box12133_8_gram130_right 0 0 4 8 (47348500392591) true = box12133_8_gram136_right := by decide +kernel

private def box12133_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram136_left.bind (run row12133Orientation.signs 23 0xb052b2a150a1b581ba51a251ba41a04151a951b8b198b098509851a44081a9419031803154b8b498938491848143))).map Grid.toRows)
private def box12133_8_gram137_run0 : Option (Grid 12) := box12133_8_gram137_run0Rows.map Grid.ofRows
private theorem box12133_8_gram137_run0_eq : (box12133_8_gram136_left.bind (run row12133Orientation.signs 23 0xb052b2a150a1b581ba51a251ba41a04151a951b8b198b098509851a44081a9419031803154b8b498938491848143)) = box12133_8_gram137_run0 := by decide +kernel

private theorem box12133_8_gram137_run : box12133_8_gram136_left.bind (run row12133Orientation.signs 23 0xb052b2a150a1b581ba51a251ba41a04151a951b8b198b098509851a44081a9419031803154b8b498938491848143) = box12133_8_gram137_run0 :=
  box12133_8_gram137_run0_eq

def box12133_8_gram137 : Tree 12 := .close 23 0xb052b2a150a1b581ba51a251ba41a04151a951b8b198b098509851a44081a9419031803154b8b498938491848143
private theorem box12133_8_gram137_checked : box12133_8_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram136_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram137_run (by decide +kernel)

private def box12133_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram136_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a15081ba51a25151a45183b043403154b853985098ba85b3849384908443b1b5a14081ba41903180314031b198ba8551a4ba94b384b1845183814343b1a941b58054b8b4985398b3849384b1849184b0844381a841))).map Grid.toRows)
private def box12133_8_gram138_run0 : Option (Grid 12) := box12133_8_gram138_run0Rows.map Grid.ofRows
private theorem box12133_8_gram138_run0_eq : (box12133_8_gram136_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a15081ba51a25151a45183b043403154b853985098ba85b3849384908443b1b5a14081ba41903180314031b198ba8551a4ba94b384b1845183814343b1a941b58054b8b4985398b3849384b1849184b0844381a841)) = box12133_8_gram138_run0 := by decide +kernel

private def box12133_8_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram138_run0.bind (run row12133Orientation.signs 13 0xb052b5a1b2a15081ba51a25151a45183b043403154b853985098))).map Grid.toRows)
private def box12133_8_gram138_run32 : Option (Grid 12) := box12133_8_gram138_run32Rows.map Grid.ofRows
private theorem box12133_8_gram138_run32_eq : (box12133_8_gram138_run0.bind (run row12133Orientation.signs 13 0xb052b5a1b2a15081ba51a25151a45183b043403154b853985098)) = box12133_8_gram138_run32 := by decide +kernel

private theorem box12133_8_gram138_run : box12133_8_gram136_right.bind (run row12133Orientation.signs 45 0xb052b5a1b2a15081ba51a25151a45183b043403154b853985098ba85b3849384908443b1b5a14081ba41903180314031b198ba8551a4ba94b384b1845183814343b1a941b58054b8b4985398b3849384b1849184b0844381a841) = box12133_8_gram138_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0xb052b5a1b2a15081ba51a25151a45183b043403154b853985098ba85b3849384908443b1b5a14081ba41903180314031b198ba8551a4ba94b384b1845183814343b1a941b58054b8b4985398b3849384b1849184b0844381a841 box12133_8_gram138_run0_eq (box12133_8_gram138_run32_eq)

def box12133_8_gram138 : Tree 12 := .close 45 0xb052b5a1b2a15081ba51a25151a45183b043403154b853985098ba85b3849384908443b1b5a14081ba41903180314031b198ba8551a4ba94b384b1845183814343b1a941b58054b8b4985398b3849384b1849184b0844381a841
private theorem box12133_8_gram138_checked : box12133_8_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram136_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram138_run (by decide +kernel)

def box12133_8_gram136 : Tree 12 := .split 0 0x0 4 8 (47348500392591) box12133_8_gram137 box12133_8_gram138
private theorem box12133_8_gram136_checked : box12133_8_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram130_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram136_run box12133_8_gram136_left_eq box12133_8_gram136_right_eq box12133_8_gram137_checked box12133_8_gram138_checked

def box12133_8_gram130 : Tree 12 := .split 12 0xb580b03180314031b198814393814381b498918481434381 1 10 (45341255885944) box12133_8_gram131 box12133_8_gram136
private theorem box12133_8_gram130_checked : box12133_8_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram129_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram130_run box12133_8_gram130_left_eq box12133_8_gram130_right_eq box12133_8_gram131_checked box12133_8_gram136_checked

private def box12133_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram129_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_8_gram139_run0 : Option (Grid 12) := box12133_8_gram139_run0Rows.map Grid.ofRows
private theorem box12133_8_gram139_run0_eq : (box12133_8_gram129_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_8_gram139_run0 := by decide +kernel

private theorem box12133_8_gram139_run : box12133_8_gram129_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_8_gram139_run0 :=
  box12133_8_gram139_run0_eq

private def box12133_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram139_run0 0 0 1 10 (45341255885944) false).map Grid.toRows)
private def box12133_8_gram139_left : Option (Grid 12) := box12133_8_gram139_leftRows.map Grid.ofRows
private theorem box12133_8_gram139_left_eq : splitChild? row12133Orientation.signs box12133_8_gram139_run0 0 0 1 10 (45341255885944) false = box12133_8_gram139_left := by decide +kernel

private def box12133_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram139_run0 0 0 1 10 (45341255885944) true).map Grid.toRows)
private def box12133_8_gram139_right : Option (Grid 12) := box12133_8_gram139_rightRows.map Grid.ofRows
private theorem box12133_8_gram139_right_eq : splitChild? row12133Orientation.signs box12133_8_gram139_run0 0 0 1 10 (45341255885944) true = box12133_8_gram139_right := by decide +kernel

private def box12133_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram139_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_8_gram140_run0 : Option (Grid 12) := box12133_8_gram140_run0Rows.map Grid.ofRows
private theorem box12133_8_gram140_run0_eq : (box12133_8_gram139_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_8_gram140_run0 := by decide +kernel

private theorem box12133_8_gram140_run : box12133_8_gram139_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_8_gram140_run0 :=
  box12133_8_gram140_run0_eq

private def box12133_8_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram140_run0 0 0 1 8 (184542985463034) false).map Grid.toRows)
private def box12133_8_gram140_left : Option (Grid 12) := box12133_8_gram140_leftRows.map Grid.ofRows
private theorem box12133_8_gram140_left_eq : splitChild? row12133Orientation.signs box12133_8_gram140_run0 0 0 1 8 (184542985463034) false = box12133_8_gram140_left := by decide +kernel

private def box12133_8_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram140_run0 0 0 1 8 (184542985463034) true).map Grid.toRows)
private def box12133_8_gram140_right : Option (Grid 12) := box12133_8_gram140_rightRows.map Grid.ofRows
private theorem box12133_8_gram140_right_eq : splitChild? row12133Orientation.signs box12133_8_gram140_run0 0 0 1 8 (184542985463034) true = box12133_8_gram140_right := by decide +kernel

private def box12133_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram140_left.bind (run row12133Orientation.signs 5 0x51835398938443818031))).map Grid.toRows)
private def box12133_8_gram141_run0 : Option (Grid 12) := box12133_8_gram141_run0Rows.map Grid.ofRows
private theorem box12133_8_gram141_run0_eq : (box12133_8_gram140_left.bind (run row12133Orientation.signs 5 0x51835398938443818031)) = box12133_8_gram141_run0 := by decide +kernel

private theorem box12133_8_gram141_run : box12133_8_gram140_left.bind (run row12133Orientation.signs 5 0x51835398938443818031) = box12133_8_gram141_run0 :=
  box12133_8_gram141_run0_eq

private def box12133_8_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram141_run0 0 0 4 8 (81877649804815) false).map Grid.toRows)
private def box12133_8_gram141_left : Option (Grid 12) := box12133_8_gram141_leftRows.map Grid.ofRows
private theorem box12133_8_gram141_left_eq : splitChild? row12133Orientation.signs box12133_8_gram141_run0 0 0 4 8 (81877649804815) false = box12133_8_gram141_left := by decide +kernel

private def box12133_8_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram141_run0 0 0 4 8 (81877649804815) true).map Grid.toRows)
private def box12133_8_gram141_right : Option (Grid 12) := box12133_8_gram141_rightRows.map Grid.ofRows
private theorem box12133_8_gram141_right_eq : splitChild? row12133Orientation.signs box12133_8_gram141_run0 0 0 4 8 (81877649804815) true = box12133_8_gram141_right := by decide +kernel

private def box12133_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram141_left.bind (run row12133Orientation.signs 24 0x54b8b243b58042105183b04340315398b384938443b1b38443b1b38474b143b1b731ba84b384b184b498b19843814081))).map Grid.toRows)
private def box12133_8_gram142_run0 : Option (Grid 12) := box12133_8_gram142_run0Rows.map Grid.ofRows
private theorem box12133_8_gram142_run0_eq : (box12133_8_gram141_left.bind (run row12133Orientation.signs 24 0x54b8b243b58042105183b04340315398b384938443b1b38443b1b38474b143b1b731ba84b384b184b498b19843814081)) = box12133_8_gram142_run0 := by decide +kernel

private theorem box12133_8_gram142_run : box12133_8_gram141_left.bind (run row12133Orientation.signs 24 0x54b8b243b58042105183b04340315398b384938443b1b38443b1b38474b143b1b731ba84b384b184b498b19843814081) = box12133_8_gram142_run0 :=
  box12133_8_gram142_run0_eq

private def box12133_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram142_run0 0 0 1 10 (33786145142018) false).map Grid.toRows)
private def box12133_8_gram142_left : Option (Grid 12) := box12133_8_gram142_leftRows.map Grid.ofRows
private theorem box12133_8_gram142_left_eq : splitChild? row12133Orientation.signs box12133_8_gram142_run0 0 0 1 10 (33786145142018) false = box12133_8_gram142_left := by decide +kernel

private def box12133_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram142_run0 0 0 1 10 (33786145142018) true).map Grid.toRows)
private def box12133_8_gram142_right : Option (Grid 12) := box12133_8_gram142_rightRows.map Grid.ofRows
private theorem box12133_8_gram142_right_eq : splitChild? row12133Orientation.signs box12133_8_gram142_run0 0 0 1 10 (33786145142018) true = box12133_8_gram142_right := by decide +kernel

private def box12133_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram142_left.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b06243b1b271b731b13072b66072b062b7a170a1b27172b6ba85a0736072a3b1b7a1b5a170a1a871b27172b6ba8587b4a3b4a073a3b1b7a1b5a17481a871b27172b6ba8587b4a3b4b7a1b5a1b27172b6ba85a871b27172b687b470b3b7a1b5a174a1ba71ba51ba41a841a041))).map Grid.toRows)
private def box12133_8_gram143_run0 : Option (Grid 12) := box12133_8_gram143_run0Rows.map Grid.ofRows
private theorem box12133_8_gram143_run0_eq : (box12133_8_gram142_left.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b06243b1b271b731b13072b66072b062b7a170a1b27172b6ba85a0736072a3b1b7a1b5a170a1a871b27172b6ba8587b4a3b4a073a3b1b7a1b5a17481a871b27172b6ba8587b4a3b4b7a1b5a1b27172b6ba85a871b27172b687b470b3b7a1b5a174a1ba71ba51ba41a841a041)) = box12133_8_gram143_run0 := by decide +kernel

private def box12133_8_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram143_run0.bind (run row12133Orientation.signs 26 0x40b880b4b08440b3b06243b1b271b731b13072b66072b062b7a170a1b27172b6ba85a0736072a3b1b7a1b5a170a1a871b27172b6))).map Grid.toRows)
private def box12133_8_gram143_run32 : Option (Grid 12) := box12133_8_gram143_run32Rows.map Grid.ofRows
private theorem box12133_8_gram143_run32_eq : (box12133_8_gram143_run0.bind (run row12133Orientation.signs 26 0x40b880b4b08440b3b06243b1b271b731b13072b66072b062b7a170a1b27172b6ba85a0736072a3b1b7a1b5a170a1a871b27172b6)) = box12133_8_gram143_run32 := by decide +kernel

private theorem box12133_8_gram143_run : box12133_8_gram142_left.bind (run row12133Orientation.signs 58 0x40b880b4b08440b3b06243b1b271b731b13072b66072b062b7a170a1b27172b6ba85a0736072a3b1b7a1b5a170a1a871b27172b6ba8587b4a3b4a073a3b1b7a1b5a17481a871b27172b6ba8587b4a3b4b7a1b5a1b27172b6ba85a871b27172b687b470b3b7a1b5a174a1ba71ba51ba41a841a041) = box12133_8_gram143_run32 :=
  run_from_eq row12133Orientation.signs 32 26 0x40b880b4b08440b3b06243b1b271b731b13072b66072b062b7a170a1b27172b6ba85a0736072a3b1b7a1b5a170a1a871b27172b6ba8587b4a3b4a073a3b1b7a1b5a17481a871b27172b6ba8587b4a3b4b7a1b5a1b27172b6ba85a871b27172b687b470b3b7a1b5a174a1ba71ba51ba41a841a041 box12133_8_gram143_run0_eq (box12133_8_gram143_run32_eq)

def box12133_8_gram143 : Tree 12 := .close 58 0x40b880b4b08440b3b06243b1b271b731b13072b66072b062b7a170a1b27172b6ba85a0736072a3b1b7a1b5a170a1a871b27172b6ba8587b4a3b4a073a3b1b7a1b5a17481a871b27172b6ba8587b4a3b4b7a1b5a1b27172b6ba85a871b27172b687b470b3b7a1b5a174a1ba71ba51ba41a841a041
private theorem box12133_8_gram143_checked : box12133_8_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram142_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram143_run (by decide +kernel)

private def box12133_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram142_right.bind (run row12133Orientation.signs 21 0xb32121303210217551a4517254b872b6b7a1b5a175a1b2a1ba51a25151a454b8b5a1ba8551a4ba84a841))).map Grid.toRows)
private def box12133_8_gram144_run0 : Option (Grid 12) := box12133_8_gram144_run0Rows.map Grid.ofRows
private theorem box12133_8_gram144_run0_eq : (box12133_8_gram142_right.bind (run row12133Orientation.signs 21 0xb32121303210217551a4517254b872b6b7a1b5a175a1b2a1ba51a25151a454b8b5a1ba8551a4ba84a841)) = box12133_8_gram144_run0 := by decide +kernel

private theorem box12133_8_gram144_run : box12133_8_gram142_right.bind (run row12133Orientation.signs 21 0xb32121303210217551a4517254b872b6b7a1b5a175a1b2a1ba51a25151a454b8b5a1ba8551a4ba84a841) = box12133_8_gram144_run0 :=
  box12133_8_gram144_run0_eq

def box12133_8_gram144 : Tree 12 := .close 21 0xb32121303210217551a4517254b872b6b7a1b5a175a1b2a1ba51a25151a454b8b5a1ba8551a4ba84a841
private theorem box12133_8_gram144_checked : box12133_8_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram142_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram144_run (by decide +kernel)

def box12133_8_gram142 : Tree 12 := .split 24 0x54b8b243b58042105183b04340315398b384938443b1b38443b1b38474b143b1b731ba84b384b184b498b19843814081 1 10 (33786145142018) box12133_8_gram143 box12133_8_gram144
private theorem box12133_8_gram142_checked : box12133_8_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram141_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram142_run box12133_8_gram142_left_eq box12133_8_gram142_right_eq box12133_8_gram143_checked box12133_8_gram144_checked

private def box12133_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram141_right.bind (run row12133Orientation.signs 32 0xb062b2312130321021b7b7a6b3846072ba7172b6b7a6ba71b2712130321021b772b6b7a6b7a1b271ba51a6b772b670b35183b04343b1b7a1b2a1ba515398b3849384518343b1b5a1ba71ba41b731b4985398b198ba84b3849384918443814081))).map Grid.toRows)
private def box12133_8_gram145_run0 : Option (Grid 12) := box12133_8_gram145_run0Rows.map Grid.ofRows
private theorem box12133_8_gram145_run0_eq : (box12133_8_gram141_right.bind (run row12133Orientation.signs 32 0xb062b2312130321021b7b7a6b3846072ba7172b6b7a6ba71b2712130321021b772b6b7a6b7a1b271ba51a6b772b670b35183b04343b1b7a1b2a1ba515398b3849384518343b1b5a1ba71ba41b731b4985398b198ba84b3849384918443814081)) = box12133_8_gram145_run0 := by decide +kernel

private def box12133_8_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram145_run0.bind (run row12133Orientation.signs 16 0xb062b2312130321021b7b7a6b3846072ba7172b6b7a6ba71b2712130321021b7))).map Grid.toRows)
private def box12133_8_gram145_run32 : Option (Grid 12) := box12133_8_gram145_run32Rows.map Grid.ofRows
private theorem box12133_8_gram145_run32_eq : (box12133_8_gram145_run0.bind (run row12133Orientation.signs 16 0xb062b2312130321021b7b7a6b3846072ba7172b6b7a6ba71b2712130321021b7)) = box12133_8_gram145_run32 := by decide +kernel

private theorem box12133_8_gram145_run : box12133_8_gram141_right.bind (run row12133Orientation.signs 48 0xb062b2312130321021b7b7a6b3846072ba7172b6b7a6ba71b2712130321021b772b6b7a6b7a1b271ba51a6b772b670b35183b04343b1b7a1b2a1ba515398b3849384518343b1b5a1ba71ba41b731b4985398b198ba84b3849384918443814081) = box12133_8_gram145_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0xb062b2312130321021b7b7a6b3846072ba7172b6b7a6ba71b2712130321021b772b6b7a6b7a1b271ba51a6b772b670b35183b04343b1b7a1b2a1ba515398b3849384518343b1b5a1ba71ba41b731b4985398b198ba84b3849384918443814081 box12133_8_gram145_run0_eq (box12133_8_gram145_run32_eq)

def box12133_8_gram145 : Tree 12 := .close 48 0xb062b2312130321021b7b7a6b3846072ba7172b6b7a6ba71b2712130321021b772b6b7a6b7a1b271ba51a6b772b670b35183b04343b1b7a1b2a1ba515398b3849384518343b1b5a1ba71ba41b731b4985398b198ba84b3849384918443814081
private theorem box12133_8_gram145_checked : box12133_8_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram141_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram145_run (by decide +kernel)

def box12133_8_gram141 : Tree 12 := .split 5 0x51835398938443818031 4 8 (81877649804815) box12133_8_gram142 box12133_8_gram145
private theorem box12133_8_gram141_checked : box12133_8_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram140_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram141_run box12133_8_gram141_left_eq box12133_8_gram141_right_eq box12133_8_gram142_checked box12133_8_gram145_checked

private def box12133_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram140_right.bind (run row12133Orientation.signs 2 0x43818031))).map Grid.toRows)
private def box12133_8_gram146_run0 : Option (Grid 12) := box12133_8_gram146_run0Rows.map Grid.ofRows
private theorem box12133_8_gram146_run0_eq : (box12133_8_gram140_right.bind (run row12133Orientation.signs 2 0x43818031)) = box12133_8_gram146_run0 := by decide +kernel

private theorem box12133_8_gram146_run : box12133_8_gram140_right.bind (run row12133Orientation.signs 2 0x43818031) = box12133_8_gram146_run0 :=
  box12133_8_gram146_run0_eq

private def box12133_8_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram146_run0 0 0 4 8 (81877649804815) false).map Grid.toRows)
private def box12133_8_gram146_left : Option (Grid 12) := box12133_8_gram146_leftRows.map Grid.ofRows
private theorem box12133_8_gram146_left_eq : splitChild? row12133Orientation.signs box12133_8_gram146_run0 0 0 4 8 (81877649804815) false = box12133_8_gram146_left := by decide +kernel

private def box12133_8_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram146_run0 0 0 4 8 (81877649804815) true).map Grid.toRows)
private def box12133_8_gram146_right : Option (Grid 12) := box12133_8_gram146_rightRows.map Grid.ofRows
private theorem box12133_8_gram146_right_eq : splitChild? row12133Orientation.signs box12133_8_gram146_run0 0 0 4 8 (81877649804815) true = box12133_8_gram146_right := by decide +kernel

private def box12133_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram146_left.bind (run row12133Orientation.signs 24 0xb0626032b2312130321021b332402130b19842b38143b043324042104031b384408343b18031b498b198b38491848143))).map Grid.toRows)
private def box12133_8_gram147_run0 : Option (Grid 12) := box12133_8_gram147_run0Rows.map Grid.ofRows
private theorem box12133_8_gram147_run0_eq : (box12133_8_gram146_left.bind (run row12133Orientation.signs 24 0xb0626032b2312130321021b332402130b19842b38143b043324042104031b384408343b18031b498b198b38491848143)) = box12133_8_gram147_run0 := by decide +kernel

private theorem box12133_8_gram147_run : box12133_8_gram146_left.bind (run row12133Orientation.signs 24 0xb0626032b2312130321021b332402130b19842b38143b043324042104031b384408343b18031b498b198b38491848143) = box12133_8_gram147_run0 :=
  box12133_8_gram147_run0_eq

def box12133_8_gram147 : Tree 12 := .close 24 0xb0626032b2312130321021b332402130b19842b38143b043324042104031b384408343b18031b498b198b38491848143
private theorem box12133_8_gram147_checked : box12133_8_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram146_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram147_run (by decide +kernel)

private def box12133_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram146_right.bind (run row12133Orientation.signs 19 0x421054b84031b580b04343b140315398b384938443b1903164b9b498b1985198b38493849184))).map Grid.toRows)
private def box12133_8_gram148_run0 : Option (Grid 12) := box12133_8_gram148_run0Rows.map Grid.ofRows
private theorem box12133_8_gram148_run0_eq : (box12133_8_gram146_right.bind (run row12133Orientation.signs 19 0x421054b84031b580b04343b140315398b384938443b1903164b9b498b1985198b38493849184)) = box12133_8_gram148_run0 := by decide +kernel

private theorem box12133_8_gram148_run : box12133_8_gram146_right.bind (run row12133Orientation.signs 19 0x421054b84031b580b04343b140315398b384938443b1903164b9b498b1985198b38493849184) = box12133_8_gram148_run0 :=
  box12133_8_gram148_run0_eq

private def box12133_8_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram148_run0 0 0 1 10 (33786145142018) false).map Grid.toRows)
private def box12133_8_gram148_left : Option (Grid 12) := box12133_8_gram148_leftRows.map Grid.ofRows
private theorem box12133_8_gram148_left_eq : splitChild? row12133Orientation.signs box12133_8_gram148_run0 0 0 1 10 (33786145142018) false = box12133_8_gram148_left := by decide +kernel

private def box12133_8_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram148_run0 0 0 1 10 (33786145142018) true).map Grid.toRows)
private def box12133_8_gram148_right : Option (Grid 12) := box12133_8_gram148_rightRows.map Grid.ofRows
private theorem box12133_8_gram148_right_eq : splitChild? row12133Orientation.signs box12133_8_gram148_run0 0 0 1 10 (33786145142018) true = box12133_8_gram148_right := by decide +kernel

private def box12133_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram148_left.bind (run row12133Orientation.signs 2 0xba8442a1))).map Grid.toRows)
private def box12133_8_gram149_run0 : Option (Grid 12) := box12133_8_gram149_run0Rows.map Grid.ofRows
private theorem box12133_8_gram149_run0_eq : (box12133_8_gram148_left.bind (run row12133Orientation.signs 2 0xba8442a1)) = box12133_8_gram149_run0 := by decide +kernel

private theorem box12133_8_gram149_run : box12133_8_gram148_left.bind (run row12133Orientation.signs 2 0xba8442a1) = box12133_8_gram149_run0 :=
  box12133_8_gram149_run0_eq

private def box12133_8_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram149_run0 0 0 1 8 (195827895881971) false).map Grid.toRows)
private def box12133_8_gram149_left : Option (Grid 12) := box12133_8_gram149_leftRows.map Grid.ofRows
private theorem box12133_8_gram149_left_eq : splitChild? row12133Orientation.signs box12133_8_gram149_run0 0 0 1 8 (195827895881971) false = box12133_8_gram149_left := by decide +kernel

private def box12133_8_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram149_run0 0 0 1 8 (195827895881971) true).map Grid.toRows)
private def box12133_8_gram149_right : Option (Grid 12) := box12133_8_gram149_rightRows.map Grid.ofRows
private theorem box12133_8_gram149_right_eq : splitChild? row12133Orientation.signs box12133_8_gram149_run0 0 0 1 8 (195827895881971) true = box12133_8_gram149_right := by decide +kernel

private def box12133_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram149_left.bind (run row12133Orientation.signs 32 0x40b8b07670b3b0436072b7a1ba514031518772b6b7a6b7a187a175a1a871b271ba515198a6b772b670b3518387b143b1b7a1b2a1ba71ba51ba41b73195805380b198519850989184908451834083a8418031))).map Grid.toRows)
private def box12133_8_gram150_run0 : Option (Grid 12) := box12133_8_gram150_run0Rows.map Grid.ofRows
private theorem box12133_8_gram150_run0_eq : (box12133_8_gram149_left.bind (run row12133Orientation.signs 32 0x40b8b07670b3b0436072b7a1ba514031518772b6b7a6b7a187a175a1a871b271ba515198a6b772b670b3518387b143b1b7a1b2a1ba71ba51ba41b73195805380b198519850989184908451834083a8418031)) = box12133_8_gram150_run0 := by decide +kernel

private def box12133_8_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram150_run0.bind (run row12133Orientation.signs 9 0x40b8b07670b3b0436072b7a1ba5140315187))).map Grid.toRows)
private def box12133_8_gram150_run32 : Option (Grid 12) := box12133_8_gram150_run32Rows.map Grid.ofRows
private theorem box12133_8_gram150_run32_eq : (box12133_8_gram150_run0.bind (run row12133Orientation.signs 9 0x40b8b07670b3b0436072b7a1ba5140315187)) = box12133_8_gram150_run32 := by decide +kernel

private theorem box12133_8_gram150_run : box12133_8_gram149_left.bind (run row12133Orientation.signs 41 0x40b8b07670b3b0436072b7a1ba514031518772b6b7a6b7a187a175a1a871b271ba515198a6b772b670b3518387b143b1b7a1b2a1ba71ba51ba41b73195805380b198519850989184908451834083a8418031) = box12133_8_gram150_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x40b8b07670b3b0436072b7a1ba514031518772b6b7a6b7a187a175a1a871b271ba515198a6b772b670b3518387b143b1b7a1b2a1ba71ba51ba41b73195805380b198519850989184908451834083a8418031 box12133_8_gram150_run0_eq (box12133_8_gram150_run32_eq)

def box12133_8_gram150 : Tree 12 := .close 41 0x40b8b07670b3b0436072b7a1ba514031518772b6b7a6b7a187a175a1a871b271ba515198a6b772b670b3518387b143b1b7a1b2a1ba71ba51ba41b73195805380b198519850989184908451834083a8418031
private theorem box12133_8_gram150_checked : box12133_8_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram149_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram150_run (by decide +kernel)

private def box12133_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram149_right.bind (run row12133Orientation.signs 32 0x60b26072b062603270a1a041b23140312130321072b6b78421b3a073b04343b1b7a1ba51a341b23140313240214074302130b38442b370b35183a3b143b153803240b19851985098ba85918490844083b043a8418031))).map Grid.toRows)
private def box12133_8_gram151_run0 : Option (Grid 12) := box12133_8_gram151_run0Rows.map Grid.ofRows
private theorem box12133_8_gram151_run0_eq : (box12133_8_gram149_right.bind (run row12133Orientation.signs 32 0x60b26072b062603270a1a041b23140312130321072b6b78421b3a073b04343b1b7a1ba51a341b23140313240214074302130b38442b370b35183a3b143b153803240b19851985098ba85918490844083b043a8418031)) = box12133_8_gram151_run0 := by decide +kernel

private def box12133_8_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram151_run0.bind (run row12133Orientation.signs 11 0x60b26072b062603270a1a041b23140312130321072b6))).map Grid.toRows)
private def box12133_8_gram151_run32 : Option (Grid 12) := box12133_8_gram151_run32Rows.map Grid.ofRows
private theorem box12133_8_gram151_run32_eq : (box12133_8_gram151_run0.bind (run row12133Orientation.signs 11 0x60b26072b062603270a1a041b23140312130321072b6)) = box12133_8_gram151_run32 := by decide +kernel

private theorem box12133_8_gram151_run : box12133_8_gram149_right.bind (run row12133Orientation.signs 43 0x60b26072b062603270a1a041b23140312130321072b6b78421b3a073b04343b1b7a1ba51a341b23140313240214074302130b38442b370b35183a3b143b153803240b19851985098ba85918490844083b043a8418031) = box12133_8_gram151_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0x60b26072b062603270a1a041b23140312130321072b6b78421b3a073b04343b1b7a1ba51a341b23140313240214074302130b38442b370b35183a3b143b153803240b19851985098ba85918490844083b043a8418031 box12133_8_gram151_run0_eq (box12133_8_gram151_run32_eq)

def box12133_8_gram151 : Tree 12 := .close 43 0x60b26072b062603270a1a041b23140312130321072b6b78421b3a073b04343b1b7a1ba51a341b23140313240214074302130b38442b370b35183a3b143b153803240b19851985098ba85918490844083b043a8418031
private theorem box12133_8_gram151_checked : box12133_8_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram149_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram151_run (by decide +kernel)

def box12133_8_gram149 : Tree 12 := .split 2 0xba8442a1 1 8 (195827895881971) box12133_8_gram150 box12133_8_gram151
private theorem box12133_8_gram149_checked : box12133_8_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram148_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram149_run box12133_8_gram149_left_eq box12133_8_gram149_right_eq box12133_8_gram150_checked box12133_8_gram151_checked

private def box12133_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram148_right.bind (run row12133Orientation.signs 32 0x60b26072b062603272b1b2312130321021b772b6b7a663b4b1a4b04343b1b7a1b271ba4172b6b7a6ba85a8b4b1a4b38470b3b243b04343b1b7a164baa6b7ba85a8b4b1a4b7a1b5a1ba8551a4ba84a841))).map Grid.toRows)
private def box12133_8_gram152_run0 : Option (Grid 12) := box12133_8_gram152_run0Rows.map Grid.ofRows
private theorem box12133_8_gram152_run0_eq : (box12133_8_gram148_right.bind (run row12133Orientation.signs 32 0x60b26072b062603272b1b2312130321021b772b6b7a663b4b1a4b04343b1b7a1b271ba4172b6b7a6ba85a8b4b1a4b38470b3b243b04343b1b7a164baa6b7ba85a8b4b1a4b7a1b5a1ba8551a4ba84a841)) = box12133_8_gram152_run0 := by decide +kernel

private def box12133_8_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram152_run0.bind (run row12133Orientation.signs 8 0x60b26072b062603272b1b23121303210))).map Grid.toRows)
private def box12133_8_gram152_run32 : Option (Grid 12) := box12133_8_gram152_run32Rows.map Grid.ofRows
private theorem box12133_8_gram152_run32_eq : (box12133_8_gram152_run0.bind (run row12133Orientation.signs 8 0x60b26072b062603272b1b23121303210)) = box12133_8_gram152_run32 := by decide +kernel

private theorem box12133_8_gram152_run : box12133_8_gram148_right.bind (run row12133Orientation.signs 40 0x60b26072b062603272b1b2312130321021b772b6b7a663b4b1a4b04343b1b7a1b271ba4172b6b7a6ba85a8b4b1a4b38470b3b243b04343b1b7a164baa6b7ba85a8b4b1a4b7a1b5a1ba8551a4ba84a841) = box12133_8_gram152_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x60b26072b062603272b1b2312130321021b772b6b7a663b4b1a4b04343b1b7a1b271ba4172b6b7a6ba85a8b4b1a4b38470b3b243b04343b1b7a164baa6b7ba85a8b4b1a4b7a1b5a1ba8551a4ba84a841 box12133_8_gram152_run0_eq (box12133_8_gram152_run32_eq)

def box12133_8_gram152 : Tree 12 := .close 40 0x60b26072b062603272b1b2312130321021b772b6b7a663b4b1a4b04343b1b7a1b271ba4172b6b7a6ba85a8b4b1a4b38470b3b243b04343b1b7a164baa6b7ba85a8b4b1a4b7a1b5a1ba8551a4ba84a841
private theorem box12133_8_gram152_checked : box12133_8_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram148_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram152_run (by decide +kernel)

def box12133_8_gram148 : Tree 12 := .split 19 0x421054b84031b580b04343b140315398b384938443b1903164b9b498b1985198b38493849184 1 10 (33786145142018) box12133_8_gram149 box12133_8_gram152
private theorem box12133_8_gram148_checked : box12133_8_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram146_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram148_run box12133_8_gram148_left_eq box12133_8_gram148_right_eq box12133_8_gram149_checked box12133_8_gram152_checked

def box12133_8_gram146 : Tree 12 := .split 2 0x43818031 4 8 (81877649804815) box12133_8_gram147 box12133_8_gram148
private theorem box12133_8_gram146_checked : box12133_8_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram140_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram146_run box12133_8_gram146_left_eq box12133_8_gram146_right_eq box12133_8_gram147_checked box12133_8_gram148_checked

def box12133_8_gram140 : Tree 12 := .split 1 0x42a1 1 8 (184542985463034) box12133_8_gram141 box12133_8_gram146
private theorem box12133_8_gram140_checked : box12133_8_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram139_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram140_run box12133_8_gram140_left_eq box12133_8_gram140_right_eq box12133_8_gram141_checked box12133_8_gram146_checked

private theorem box12133_8_gram153_run : box12133_8_gram139_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram139_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram139_right

private def box12133_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram139_right 0 0 1 8 (184542985463034) false).map Grid.toRows)
private def box12133_8_gram153_left : Option (Grid 12) := box12133_8_gram153_leftRows.map Grid.ofRows
private theorem box12133_8_gram153_left_eq : splitChild? row12133Orientation.signs box12133_8_gram139_right 0 0 1 8 (184542985463034) false = box12133_8_gram153_left := by decide +kernel

private def box12133_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram139_right 0 0 1 8 (184542985463034) true).map Grid.toRows)
private def box12133_8_gram153_right : Option (Grid 12) := box12133_8_gram153_rightRows.map Grid.ofRows
private theorem box12133_8_gram153_right_eq : splitChild? row12133Orientation.signs box12133_8_gram139_right 0 0 1 8 (184542985463034) true = box12133_8_gram153_right := by decide +kernel

private def box12133_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram153_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031))).map Grid.toRows)
private def box12133_8_gram154_run0 : Option (Grid 12) := box12133_8_gram154_run0Rows.map Grid.ofRows
private theorem box12133_8_gram154_run0_eq : (box12133_8_gram153_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031)) = box12133_8_gram154_run0 := by decide +kernel

private theorem box12133_8_gram154_run : box12133_8_gram153_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031) = box12133_8_gram154_run0 :=
  box12133_8_gram154_run0_eq

private def box12133_8_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram154_run0 0 0 4 8 (81877649804815) false).map Grid.toRows)
private def box12133_8_gram154_left : Option (Grid 12) := box12133_8_gram154_leftRows.map Grid.ofRows
private theorem box12133_8_gram154_left_eq : splitChild? row12133Orientation.signs box12133_8_gram154_run0 0 0 4 8 (81877649804815) false = box12133_8_gram154_left := by decide +kernel

private def box12133_8_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram154_run0 0 0 4 8 (81877649804815) true).map Grid.toRows)
private def box12133_8_gram154_right : Option (Grid 12) := box12133_8_gram154_rightRows.map Grid.ofRows
private theorem box12133_8_gram154_right_eq : splitChild? row12133Orientation.signs box12133_8_gram154_run0 0 0 4 8 (81877649804815) true = box12133_8_gram154_right := by decide +kernel

private def box12133_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram154_left.bind (run row12133Orientation.signs 25 0x312021baba85a8b4b1a4b5a1b2a1ba51a25151a454b8b5a1ba4151a4b184518354b8b4985398b198ba85ba8493844381a841))).map Grid.toRows)
private def box12133_8_gram155_run0 : Option (Grid 12) := box12133_8_gram155_run0Rows.map Grid.ofRows
private theorem box12133_8_gram155_run0_eq : (box12133_8_gram154_left.bind (run row12133Orientation.signs 25 0x312021baba85a8b4b1a4b5a1b2a1ba51a25151a454b8b5a1ba4151a4b184518354b8b4985398b198ba85ba8493844381a841)) = box12133_8_gram155_run0 := by decide +kernel

private theorem box12133_8_gram155_run : box12133_8_gram154_left.bind (run row12133Orientation.signs 25 0x312021baba85a8b4b1a4b5a1b2a1ba51a25151a454b8b5a1ba4151a4b184518354b8b4985398b198ba85ba8493844381a841) = box12133_8_gram155_run0 :=
  box12133_8_gram155_run0_eq

def box12133_8_gram155 : Tree 12 := .close 25 0x312021baba85a8b4b1a4b5a1b2a1ba51a25151a454b8b5a1ba4151a4b184518354b8b4985398b198ba85ba8493844381a841
private theorem box12133_8_gram155_checked : box12133_8_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram154_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram155_run (by decide +kernel)

private def box12133_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram154_right.bind (run row12133Orientation.signs 32 0x312021a551a4a2b12130321054b821b772b6b1a4b7a1b5a1b27172b6b7a6ba85a8b451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b4985398b198ba85ba8493849184a841))).map Grid.toRows)
private def box12133_8_gram156_run0 : Option (Grid 12) := box12133_8_gram156_run0Rows.map Grid.ofRows
private theorem box12133_8_gram156_run0_eq : (box12133_8_gram154_right.bind (run row12133Orientation.signs 32 0x312021a551a4a2b12130321054b821b772b6b1a4b7a1b5a1b27172b6b7a6ba85a8b451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b4985398b198ba85ba8493849184a841)) = box12133_8_gram156_run0 := by decide +kernel

private def box12133_8_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram156_run0.bind (run row12133Orientation.signs 4 0x312021a551a4a2b1))).map Grid.toRows)
private def box12133_8_gram156_run32 : Option (Grid 12) := box12133_8_gram156_run32Rows.map Grid.ofRows
private theorem box12133_8_gram156_run32_eq : (box12133_8_gram156_run0.bind (run row12133Orientation.signs 4 0x312021a551a4a2b1)) = box12133_8_gram156_run32 := by decide +kernel

private theorem box12133_8_gram156_run : box12133_8_gram154_right.bind (run row12133Orientation.signs 36 0x312021a551a4a2b12130321054b821b772b6b1a4b7a1b5a1b27172b6b7a6ba85a8b451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b4985398b198ba85ba8493849184a841) = box12133_8_gram156_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x312021a551a4a2b12130321054b821b772b6b1a4b7a1b5a1b27172b6b7a6ba85a8b451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b4985398b198ba85ba8493849184a841 box12133_8_gram156_run0_eq (box12133_8_gram156_run32_eq)

def box12133_8_gram156 : Tree 12 := .close 36 0x312021a551a4a2b12130321054b821b772b6b1a4b7a1b5a1b27172b6b7a6ba85a8b451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b4985398b198ba85ba8493849184a841
private theorem box12133_8_gram156_checked : box12133_8_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram154_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram156_run (by decide +kernel)

def box12133_8_gram154 : Tree 12 := .split 8 0xb580b084518340315398938443818031 4 8 (81877649804815) box12133_8_gram155 box12133_8_gram156
private theorem box12133_8_gram154_checked : box12133_8_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram153_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram154_run box12133_8_gram154_left_eq box12133_8_gram154_right_eq box12133_8_gram155_checked box12133_8_gram156_checked

private def box12133_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram153_right.bind (run row12133Orientation.signs 12 0x51a454b8b580b04343b14031b38443b1b198918440818031))).map Grid.toRows)
private def box12133_8_gram157_run0 : Option (Grid 12) := box12133_8_gram157_run0Rows.map Grid.ofRows
private theorem box12133_8_gram157_run0_eq : (box12133_8_gram153_right.bind (run row12133Orientation.signs 12 0x51a454b8b580b04343b14031b38443b1b198918440818031)) = box12133_8_gram157_run0 := by decide +kernel

private theorem box12133_8_gram157_run : box12133_8_gram153_right.bind (run row12133Orientation.signs 12 0x51a454b8b580b04343b14031b38443b1b198918440818031) = box12133_8_gram157_run0 :=
  box12133_8_gram157_run0_eq

private def box12133_8_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram157_run0 0 0 4 8 (81877649804815) false).map Grid.toRows)
private def box12133_8_gram157_left : Option (Grid 12) := box12133_8_gram157_leftRows.map Grid.ofRows
private theorem box12133_8_gram157_left_eq : splitChild? row12133Orientation.signs box12133_8_gram157_run0 0 0 4 8 (81877649804815) false = box12133_8_gram157_left := by decide +kernel

private def box12133_8_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram157_run0 0 0 4 8 (81877649804815) true).map Grid.toRows)
private def box12133_8_gram157_right : Option (Grid 12) := box12133_8_gram157_rightRows.map Grid.ofRows
private theorem box12133_8_gram157_right_eq : splitChild? row12133Orientation.signs box12133_8_gram157_run0 0 0 4 8 (81877649804815) true = box12133_8_gram157_right := by decide +kernel

private def box12133_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram157_left.bind (run row12133Orientation.signs 24 0xb1a5ba85a8b4a1b4b1a451a4b5a1ba51ba4154b8b1985198ba8551a4ba84814343b1a841b58054b8b4989184b0844083))).map Grid.toRows)
private def box12133_8_gram158_run0 : Option (Grid 12) := box12133_8_gram158_run0Rows.map Grid.ofRows
private theorem box12133_8_gram158_run0_eq : (box12133_8_gram157_left.bind (run row12133Orientation.signs 24 0xb1a5ba85a8b4a1b4b1a451a4b5a1ba51ba4154b8b1985198ba8551a4ba84814343b1a841b58054b8b4989184b0844083)) = box12133_8_gram158_run0 := by decide +kernel

private theorem box12133_8_gram158_run : box12133_8_gram157_left.bind (run row12133Orientation.signs 24 0xb1a5ba85a8b4a1b4b1a451a4b5a1ba51ba4154b8b1985198ba8551a4ba84814343b1a841b58054b8b4989184b0844083) = box12133_8_gram158_run0 :=
  box12133_8_gram158_run0_eq

def box12133_8_gram158 : Tree 12 := .close 24 0xb1a5ba85a8b4a1b4b1a451a4b5a1ba51ba4154b8b1985198ba8551a4ba84814343b1a841b58054b8b4989184b0844083
private theorem box12133_8_gram158_checked : box12133_8_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram157_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram158_run (by decide +kernel)

private def box12133_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram157_right.bind (run row12133Orientation.signs 29 0xba51ba4151bab1a5ba85a8b4a1b4b5a4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba84b580b498b1985198ba859184b084a841))).map Grid.toRows)
private def box12133_8_gram159_run0 : Option (Grid 12) := box12133_8_gram159_run0Rows.map Grid.ofRows
private theorem box12133_8_gram159_run0_eq : (box12133_8_gram157_right.bind (run row12133Orientation.signs 29 0xba51ba4151bab1a5ba85a8b4a1b4b5a4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba84b580b498b1985198ba859184b084a841)) = box12133_8_gram159_run0 := by decide +kernel

private theorem box12133_8_gram159_run : box12133_8_gram157_right.bind (run row12133Orientation.signs 29 0xba51ba4151bab1a5ba85a8b4a1b4b5a4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba84b580b498b1985198ba859184b084a841) = box12133_8_gram159_run0 :=
  box12133_8_gram159_run0_eq

def box12133_8_gram159 : Tree 12 := .close 29 0xba51ba4151bab1a5ba85a8b4a1b4b5a4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba84b580b498b1985198ba859184b084a841
private theorem box12133_8_gram159_checked : box12133_8_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram157_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram159_run (by decide +kernel)

def box12133_8_gram157 : Tree 12 := .split 12 0x51a454b8b580b04343b14031b38443b1b198918440818031 4 8 (81877649804815) box12133_8_gram158 box12133_8_gram159
private theorem box12133_8_gram157_checked : box12133_8_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram153_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram157_run box12133_8_gram157_left_eq box12133_8_gram157_right_eq box12133_8_gram158_checked box12133_8_gram159_checked

def box12133_8_gram153 : Tree 12 := .split 0 0x0 1 8 (184542985463034) box12133_8_gram154 box12133_8_gram157
private theorem box12133_8_gram153_checked : box12133_8_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram139_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram153_run box12133_8_gram153_left_eq box12133_8_gram153_right_eq box12133_8_gram154_checked box12133_8_gram157_checked

def box12133_8_gram139 : Tree 12 := .split 1 0xb498 1 10 (45341255885944) box12133_8_gram140 box12133_8_gram153
private theorem box12133_8_gram139_checked : box12133_8_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram129_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram139_run box12133_8_gram139_left_eq box12133_8_gram139_right_eq box12133_8_gram140_checked box12133_8_gram153_checked

def box12133_8_gram129 : Tree 12 := .split 1 0x8431 4 8 (64613075098703) box12133_8_gram130 box12133_8_gram139
theorem box12133_8_gram129_checked : box12133_8_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram79_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram129_run box12133_8_gram129_left_eq box12133_8_gram129_right_eq box12133_8_gram130_checked box12133_8_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
