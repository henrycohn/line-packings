module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram135_left.bind (run row12133Orientation.signs 11 0x4031b580b031803181434381b498b198918481434381))).map Grid.toRows)
private def box12133_9_gram136_run0 : Option (Grid 12) := box12133_9_gram136_run0Rows.map Grid.ofRows
private theorem box12133_9_gram136_run0_eq : (box12133_9_gram135_left.bind (run row12133Orientation.signs 11 0x4031b580b031803181434381b498b198918481434381)) = box12133_9_gram136_run0 := by decide +kernel

private theorem box12133_9_gram136_run : box12133_9_gram135_left.bind (run row12133Orientation.signs 11 0x4031b580b031803181434381b498b198918481434381) = box12133_9_gram136_run0 :=
  box12133_9_gram136_run0_eq

private def box12133_9_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram136_run0 0 0 1 10 (46338011280154) false).map Grid.toRows)
private def box12133_9_gram136_left : Option (Grid 12) := box12133_9_gram136_leftRows.map Grid.ofRows
private theorem box12133_9_gram136_left_eq : splitChild? row12133Orientation.signs box12133_9_gram136_run0 0 0 1 10 (46338011280154) false = box12133_9_gram136_left := by decide +kernel

private def box12133_9_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram136_run0 0 0 1 10 (46338011280154) true).map Grid.toRows)
private def box12133_9_gram136_right : Option (Grid 12) := box12133_9_gram136_rightRows.map Grid.ofRows
private theorem box12133_9_gram136_right_eq : splitChild? row12133Orientation.signs box12133_9_gram136_run0 0 0 1 10 (46338011280154) true = box12133_9_gram136_right := by decide +kernel

private def box12133_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram136_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_9_gram137_run0 : Option (Grid 12) := box12133_9_gram137_run0Rows.map Grid.ofRows
private theorem box12133_9_gram137_run0_eq : (box12133_9_gram136_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_9_gram137_run0 := by decide +kernel

private theorem box12133_9_gram137_run : box12133_9_gram136_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_9_gram137_run0 :=
  box12133_9_gram137_run0_eq

private def box12133_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram137_run0 0 0 4 8 (48173580333486) false).map Grid.toRows)
private def box12133_9_gram137_left : Option (Grid 12) := box12133_9_gram137_leftRows.map Grid.ofRows
private theorem box12133_9_gram137_left_eq : splitChild? row12133Orientation.signs box12133_9_gram137_run0 0 0 4 8 (48173580333486) false = box12133_9_gram137_left := by decide +kernel

private def box12133_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram137_run0 0 0 4 8 (48173580333486) true).map Grid.toRows)
private def box12133_9_gram137_right : Option (Grid 12) := box12133_9_gram137_rightRows.map Grid.ofRows
private theorem box12133_9_gram137_right_eq : splitChild? row12133Orientation.signs box12133_9_gram137_run0 0 0 4 8 (48173580333486) true = box12133_9_gram137_right := by decide +kernel

private def box12133_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram137_left.bind (run row12133Orientation.signs 28 0xb062603232b12130321021b3324042b3b49343b1b231b03132404210b398b1989384b49393814081803140314381b3849384918481434381))).map Grid.toRows)
private def box12133_9_gram138_run0 : Option (Grid 12) := box12133_9_gram138_run0Rows.map Grid.ofRows
private theorem box12133_9_gram138_run0_eq : (box12133_9_gram137_left.bind (run row12133Orientation.signs 28 0xb062603232b12130321021b3324042b3b49343b1b231b03132404210b398b1989384b49393814081803140314381b3849384918481434381)) = box12133_9_gram138_run0 := by decide +kernel

private theorem box12133_9_gram138_run : box12133_9_gram137_left.bind (run row12133Orientation.signs 28 0xb062603232b12130321021b3324042b3b49343b1b231b03132404210b398b1989384b49393814081803140314381b3849384918481434381) = box12133_9_gram138_run0 :=
  box12133_9_gram138_run0_eq

def box12133_9_gram138 : Tree 12 := .close 28 0xb062603232b12130321021b3324042b3b49343b1b231b03132404210b398b1989384b49393814081803140314381b3849384918481434381
private theorem box12133_9_gram138_checked : box12133_9_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram137_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram138_run (by decide +kernel)

private def box12133_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram137_right.bind (run row12133Orientation.signs 11 0x814343b14031b38443b1b198b384b498b18481434381))).map Grid.toRows)
private def box12133_9_gram139_run0 : Option (Grid 12) := box12133_9_gram139_run0Rows.map Grid.ofRows
private theorem box12133_9_gram139_run0_eq : (box12133_9_gram137_right.bind (run row12133Orientation.signs 11 0x814343b14031b38443b1b198b384b498b18481434381)) = box12133_9_gram139_run0 := by decide +kernel

private theorem box12133_9_gram139_run : box12133_9_gram137_right.bind (run row12133Orientation.signs 11 0x814343b14031b38443b1b198b384b498b18481434381) = box12133_9_gram139_run0 :=
  box12133_9_gram139_run0_eq

private def box12133_9_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram139_run0 0 0 1 8 (174605344726133) false).map Grid.toRows)
private def box12133_9_gram139_left : Option (Grid 12) := box12133_9_gram139_leftRows.map Grid.ofRows
private theorem box12133_9_gram139_left_eq : splitChild? row12133Orientation.signs box12133_9_gram139_run0 0 0 1 8 (174605344726133) false = box12133_9_gram139_left := by decide +kernel

private def box12133_9_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram139_run0 0 0 1 8 (174605344726133) true).map Grid.toRows)
private def box12133_9_gram139_right : Option (Grid 12) := box12133_9_gram139_rightRows.map Grid.ofRows
private theorem box12133_9_gram139_right_eq : splitChild? row12133Orientation.signs box12133_9_gram139_run0 0 0 1 8 (174605344726133) true = box12133_9_gram139_right := by decide +kernel

private def box12133_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram139_left.bind (run row12133Orientation.signs 27 0xb0626032b2312130321021b3214042b3324042b3b23132404210213042a540313240421054b843b14031b580b198b084438140818031))).map Grid.toRows)
private def box12133_9_gram140_run0 : Option (Grid 12) := box12133_9_gram140_run0Rows.map Grid.ofRows
private theorem box12133_9_gram140_run0_eq : (box12133_9_gram139_left.bind (run row12133Orientation.signs 27 0xb0626032b2312130321021b3214042b3324042b3b23132404210213042a540313240421054b843b14031b580b198b084438140818031)) = box12133_9_gram140_run0 := by decide +kernel

private theorem box12133_9_gram140_run : box12133_9_gram139_left.bind (run row12133Orientation.signs 27 0xb0626032b2312130321021b3214042b3324042b3b23132404210213042a540313240421054b843b14031b580b198b084438140818031) = box12133_9_gram140_run0 :=
  box12133_9_gram140_run0_eq

def box12133_9_gram140 : Tree 12 := .close 27 0xb0626032b2312130321021b3214042b3324042b3b23132404210213042a540313240421054b843b14031b580b198b084438140818031
private theorem box12133_9_gram140_checked : box12133_9_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram139_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram140_run (by decide +kernel)

private def box12133_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram139_right.bind (run row12133Orientation.signs 23 0xb0626032b2312130321021b3b043403132402130b38442b343b1b23132404210b498b198b3849184408384318031))).map Grid.toRows)
private def box12133_9_gram141_run0 : Option (Grid 12) := box12133_9_gram141_run0Rows.map Grid.ofRows
private theorem box12133_9_gram141_run0_eq : (box12133_9_gram139_right.bind (run row12133Orientation.signs 23 0xb0626032b2312130321021b3b043403132402130b38442b343b1b23132404210b498b198b3849184408384318031)) = box12133_9_gram141_run0 := by decide +kernel

private theorem box12133_9_gram141_run : box12133_9_gram139_right.bind (run row12133Orientation.signs 23 0xb0626032b2312130321021b3b043403132402130b38442b343b1b23132404210b498b198b3849184408384318031) = box12133_9_gram141_run0 :=
  box12133_9_gram141_run0_eq

def box12133_9_gram141 : Tree 12 := .close 23 0xb0626032b2312130321021b3b043403132402130b38442b343b1b23132404210b498b198b3849184408384318031
private theorem box12133_9_gram141_checked : box12133_9_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram139_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram141_run (by decide +kernel)

def box12133_9_gram139 : Tree 12 := .split 11 0x814343b14031b38443b1b198b384b498b18481434381 1 8 (174605344726133) box12133_9_gram140 box12133_9_gram141
private theorem box12133_9_gram139_checked : box12133_9_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram137_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram139_run box12133_9_gram139_left_eq box12133_9_gram139_right_eq box12133_9_gram140_checked box12133_9_gram141_checked

def box12133_9_gram137 : Tree 12 := .split 1 0x42a1 4 8 (48173580333486) box12133_9_gram138 box12133_9_gram139
private theorem box12133_9_gram137_checked : box12133_9_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram136_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram137_run box12133_9_gram137_left_eq box12133_9_gram137_right_eq box12133_9_gram138_checked box12133_9_gram139_checked

private theorem box12133_9_gram142_run : box12133_9_gram136_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram136_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram136_right

private def box12133_9_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram136_right 0 0 4 8 (48173580333486) false).map Grid.toRows)
private def box12133_9_gram142_left : Option (Grid 12) := box12133_9_gram142_leftRows.map Grid.ofRows
private theorem box12133_9_gram142_left_eq : splitChild? row12133Orientation.signs box12133_9_gram136_right 0 0 4 8 (48173580333486) false = box12133_9_gram142_left := by decide +kernel

private def box12133_9_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram136_right 0 0 4 8 (48173580333486) true).map Grid.toRows)
private def box12133_9_gram142_right : Option (Grid 12) := box12133_9_gram142_rightRows.map Grid.ofRows
private theorem box12133_9_gram142_right_eq : splitChild? row12133Orientation.signs box12133_9_gram136_right 0 0 4 8 (48173580333486) true = box12133_9_gram142_right := by decide +kernel

private def box12133_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram142_left.bind (run row12133Orientation.signs 25 0xb05250a1b581a041b231b03151a951b8b398b198509851a4938481439381438190814081a9419031803154b8b49891848143))).map Grid.toRows)
private def box12133_9_gram143_run0 : Option (Grid 12) := box12133_9_gram143_run0Rows.map Grid.ofRows
private theorem box12133_9_gram143_run0_eq : (box12133_9_gram142_left.bind (run row12133Orientation.signs 25 0xb05250a1b581a041b231b03151a951b8b398b198509851a4938481439381438190814081a9419031803154b8b49891848143)) = box12133_9_gram143_run0 := by decide +kernel

private theorem box12133_9_gram143_run : box12133_9_gram142_left.bind (run row12133Orientation.signs 25 0xb05250a1b581a041b231b03151a951b8b398b198509851a4938481439381438190814081a9419031803154b8b49891848143) = box12133_9_gram143_run0 :=
  box12133_9_gram143_run0_eq

def box12133_9_gram143 : Tree 12 := .close 25 0xb05250a1b581a041b231b03151a951b8b398b198509851a4938481439381438190814081a9419031803154b8b49891848143
private theorem box12133_9_gram143_checked : box12133_9_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram142_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram143_run (by decide +kernel)

private def box12133_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram142_right.bind (run row12133Orientation.signs 26 0x108551a454b8b5a1ba41b198ba8551a45183814343b1b58054b85398ba94b3849384b184b08443b1a941a841b580b4989184b084))).map Grid.toRows)
private def box12133_9_gram144_run0 : Option (Grid 12) := box12133_9_gram144_run0Rows.map Grid.ofRows
private theorem box12133_9_gram144_run0_eq : (box12133_9_gram142_right.bind (run row12133Orientation.signs 26 0x108551a454b8b5a1ba41b198ba8551a45183814343b1b58054b85398ba94b3849384b184b08443b1a941a841b580b4989184b084)) = box12133_9_gram144_run0 := by decide +kernel

private theorem box12133_9_gram144_run : box12133_9_gram142_right.bind (run row12133Orientation.signs 26 0x108551a454b8b5a1ba41b198ba8551a45183814343b1b58054b85398ba94b3849384b184b08443b1a941a841b580b4989184b084) = box12133_9_gram144_run0 :=
  box12133_9_gram144_run0_eq

def box12133_9_gram144 : Tree 12 := .close 26 0x108551a454b8b5a1ba41b198ba8551a45183814343b1b58054b85398ba94b3849384b184b08443b1a941a841b580b4989184b084
private theorem box12133_9_gram144_checked : box12133_9_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram142_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram144_run (by decide +kernel)

def box12133_9_gram142 : Tree 12 := .split 0 0x0 4 8 (48173580333486) box12133_9_gram143 box12133_9_gram144
private theorem box12133_9_gram142_checked : box12133_9_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram136_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram142_run box12133_9_gram142_left_eq box12133_9_gram142_right_eq box12133_9_gram143_checked box12133_9_gram144_checked

def box12133_9_gram136 : Tree 12 := .split 11 0x4031b580b031803181434381b498b198918481434381 1 10 (46338011280154) box12133_9_gram137 box12133_9_gram142
theorem box12133_9_gram136_checked : box12133_9_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram135_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram136_run box12133_9_gram136_left_eq box12133_9_gram136_right_eq box12133_9_gram137_checked box12133_9_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
