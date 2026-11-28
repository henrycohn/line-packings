module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram145_left.bind (run row12133Orientation.signs 10 0xb580b0318031b198814393814381918481434381))).map Grid.toRows)
private def box12133_11_gram146_run0 : Option (Grid 12) := box12133_11_gram146_run0Rows.map Grid.ofRows
private theorem box12133_11_gram146_run0_eq : (box12133_11_gram145_left.bind (run row12133Orientation.signs 10 0xb580b0318031b198814393814381918481434381)) = box12133_11_gram146_run0 := by decide +kernel

private theorem box12133_11_gram146_run : box12133_11_gram145_left.bind (run row12133Orientation.signs 10 0xb580b0318031b198814393814381918481434381) = box12133_11_gram146_run0 :=
  box12133_11_gram146_run0_eq

private def box12133_11_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram146_run0 0 0 1 10 (48336613357174) false).map Grid.toRows)
private def box12133_11_gram146_left : Option (Grid 12) := box12133_11_gram146_leftRows.map Grid.ofRows
private theorem box12133_11_gram146_left_eq : splitChild? row12133Orientation.signs box12133_11_gram146_run0 0 0 1 10 (48336613357174) false = box12133_11_gram146_left := by decide +kernel

private def box12133_11_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram146_run0 0 0 1 10 (48336613357174) true).map Grid.toRows)
private def box12133_11_gram146_right : Option (Grid 12) := box12133_11_gram146_rightRows.map Grid.ofRows
private theorem box12133_11_gram146_right_eq : splitChild? row12133Orientation.signs box12133_11_gram146_run0 0 0 1 10 (48336613357174) true = box12133_11_gram146_right := by decide +kernel

private def box12133_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram146_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_11_gram147_run0 : Option (Grid 12) := box12133_11_gram147_run0Rows.map Grid.ofRows
private theorem box12133_11_gram147_run0_eq : (box12133_11_gram146_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_11_gram147_run0 := by decide +kernel

private theorem box12133_11_gram147_run : box12133_11_gram146_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_11_gram147_run0 :=
  box12133_11_gram147_run0_eq

private def box12133_11_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram147_run0 0 0 4 8 (49833067712111) false).map Grid.toRows)
private def box12133_11_gram147_left : Option (Grid 12) := box12133_11_gram147_leftRows.map Grid.ofRows
private theorem box12133_11_gram147_left_eq : splitChild? row12133Orientation.signs box12133_11_gram147_run0 0 0 4 8 (49833067712111) false = box12133_11_gram147_left := by decide +kernel

private def box12133_11_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram147_run0 0 0 4 8 (49833067712111) true).map Grid.toRows)
private def box12133_11_gram147_right : Option (Grid 12) := box12133_11_gram147_rightRows.map Grid.ofRows
private theorem box12133_11_gram147_right_eq : splitChild? row12133Orientation.signs box12133_11_gram147_run0 0 0 4 8 (49833067712111) true = box12133_11_gram147_right := by decide +kernel

private def box12133_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram147_left.bind (run row12133Orientation.signs 29 0xb062603232b1b2312130321021b33240213042b343b1b231b03132404210b3989381408180314031814343b1b498b398b1989384918481434381))).map Grid.toRows)
private def box12133_11_gram148_run0 : Option (Grid 12) := box12133_11_gram148_run0Rows.map Grid.ofRows
private theorem box12133_11_gram148_run0_eq : (box12133_11_gram147_left.bind (run row12133Orientation.signs 29 0xb062603232b1b2312130321021b33240213042b343b1b231b03132404210b3989381408180314031814343b1b498b398b1989384918481434381)) = box12133_11_gram148_run0 := by decide +kernel

private theorem box12133_11_gram148_run : box12133_11_gram147_left.bind (run row12133Orientation.signs 29 0xb062603232b1b2312130321021b33240213042b343b1b231b03132404210b3989381408180314031814343b1b498b398b1989384918481434381) = box12133_11_gram148_run0 :=
  box12133_11_gram148_run0_eq

def box12133_11_gram148 : Tree 12 := .close 29 0xb062603232b1b2312130321021b33240213042b343b1b231b03132404210b3989381408180314031814343b1b498b398b1989384918481434381
private theorem box12133_11_gram148_checked : box12133_11_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram147_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram148_run (by decide +kernel)

private def box12133_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram147_right.bind (run row12133Orientation.signs 10 0x4031814343b1b198b384814343b1b384b184b498))).map Grid.toRows)
private def box12133_11_gram149_run0 : Option (Grid 12) := box12133_11_gram149_run0Rows.map Grid.ofRows
private theorem box12133_11_gram149_run0_eq : (box12133_11_gram147_right.bind (run row12133Orientation.signs 10 0x4031814343b1b198b384814343b1b384b184b498)) = box12133_11_gram149_run0 := by decide +kernel

private theorem box12133_11_gram149_run : box12133_11_gram147_right.bind (run row12133Orientation.signs 10 0x4031814343b1b198b384814343b1b384b184b498) = box12133_11_gram149_run0 :=
  box12133_11_gram149_run0_eq

private def box12133_11_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram149_run0 0 0 1 8 (175661843845900) false).map Grid.toRows)
private def box12133_11_gram149_left : Option (Grid 12) := box12133_11_gram149_leftRows.map Grid.ofRows
private theorem box12133_11_gram149_left_eq : splitChild? row12133Orientation.signs box12133_11_gram149_run0 0 0 1 8 (175661843845900) false = box12133_11_gram149_left := by decide +kernel

private def box12133_11_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram149_run0 0 0 1 8 (175661843845900) true).map Grid.toRows)
private def box12133_11_gram149_right : Option (Grid 12) := box12133_11_gram149_rightRows.map Grid.ofRows
private theorem box12133_11_gram149_right_eq : splitChild? row12133Orientation.signs box12133_11_gram149_run0 0 0 1 8 (175661843845900) true = box12133_11_gram149_right := by decide +kernel

private def box12133_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram149_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b33240214042b3324042b3b2313240421042a5213054b8b58032404210b084213040313240421043b14031b198b384438140818031))).map Grid.toRows)
private def box12133_11_gram150_run0 : Option (Grid 12) := box12133_11_gram150_run0Rows.map Grid.ofRows
private theorem box12133_11_gram150_run0_eq : (box12133_11_gram149_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b33240214042b3324042b3b2313240421042a5213054b8b58032404210b084213040313240421043b14031b198b384438140818031)) = box12133_11_gram150_run0 := by decide +kernel

private theorem box12133_11_gram150_run : box12133_11_gram149_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b33240214042b3324042b3b2313240421042a5213054b8b58032404210b084213040313240421043b14031b198b384438140818031) = box12133_11_gram150_run0 :=
  box12133_11_gram150_run0_eq

def box12133_11_gram150 : Tree 12 := .close 32 0xb0626032b2312130321021b33240214042b3324042b3b2313240421042a5213054b8b58032404210b084213040313240421043b14031b198b384438140818031
private theorem box12133_11_gram150_checked : box12133_11_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram149_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram150_run (by decide +kernel)

private def box12133_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram149_right.bind (run row12133Orientation.signs 30 0x60b3b04363b260b2b0626032b231403121303210b19821b332402130b38442b38143b04343b1b23132404210b498b198b384b1844083438184318031))).map Grid.toRows)
private def box12133_11_gram151_run0 : Option (Grid 12) := box12133_11_gram151_run0Rows.map Grid.ofRows
private theorem box12133_11_gram151_run0_eq : (box12133_11_gram149_right.bind (run row12133Orientation.signs 30 0x60b3b04363b260b2b0626032b231403121303210b19821b332402130b38442b38143b04343b1b23132404210b498b198b384b1844083438184318031)) = box12133_11_gram151_run0 := by decide +kernel

private theorem box12133_11_gram151_run : box12133_11_gram149_right.bind (run row12133Orientation.signs 30 0x60b3b04363b260b2b0626032b231403121303210b19821b332402130b38442b38143b04343b1b23132404210b498b198b384b1844083438184318031) = box12133_11_gram151_run0 :=
  box12133_11_gram151_run0_eq

def box12133_11_gram151 : Tree 12 := .close 30 0x60b3b04363b260b2b0626032b231403121303210b19821b332402130b38442b38143b04343b1b23132404210b498b198b384b1844083438184318031
private theorem box12133_11_gram151_checked : box12133_11_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram149_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram151_run (by decide +kernel)

def box12133_11_gram149 : Tree 12 := .split 10 0x4031814343b1b198b384814343b1b384b184b498 1 8 (175661843845900) box12133_11_gram150 box12133_11_gram151
private theorem box12133_11_gram149_checked : box12133_11_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram147_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram149_run box12133_11_gram149_left_eq box12133_11_gram149_right_eq box12133_11_gram150_checked box12133_11_gram151_checked

def box12133_11_gram147 : Tree 12 := .split 1 0x42a1 4 8 (49833067712111) box12133_11_gram148 box12133_11_gram149
private theorem box12133_11_gram147_checked : box12133_11_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram146_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram147_run box12133_11_gram147_left_eq box12133_11_gram147_right_eq box12133_11_gram148_checked box12133_11_gram149_checked

private theorem box12133_11_gram152_run : box12133_11_gram146_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram146_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram146_right

private def box12133_11_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram146_right 0 0 4 8 (49833067712111) false).map Grid.toRows)
private def box12133_11_gram152_left : Option (Grid 12) := box12133_11_gram152_leftRows.map Grid.ofRows
private theorem box12133_11_gram152_left_eq : splitChild? row12133Orientation.signs box12133_11_gram146_right 0 0 4 8 (49833067712111) false = box12133_11_gram152_left := by decide +kernel

private def box12133_11_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram146_right 0 0 4 8 (49833067712111) true).map Grid.toRows)
private def box12133_11_gram152_right : Option (Grid 12) := box12133_11_gram152_rightRows.map Grid.ofRows
private theorem box12133_11_gram152_right_eq : splitChild? row12133Orientation.signs box12133_11_gram146_right 0 0 4 8 (49833067712111) true = box12133_11_gram152_right := by decide +kernel

private def box12133_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram152_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b0985098ba8551a4a08190814081ba71a941a841a041b73190318031403154b8b498b198938491848143ba814381a841))).map Grid.toRows)
private def box12133_11_gram153_run0 : Option (Grid 12) := box12133_11_gram153_run0Rows.map Grid.ofRows
private theorem box12133_11_gram153_run0_eq : (box12133_11_gram152_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b0985098ba8551a4a08190814081ba71a941a841a041b73190318031403154b8b498b198938491848143ba814381a841)) = box12133_11_gram153_run0 := by decide +kernel

private def box12133_11_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram153_run0.bind (run row12133Orientation.signs 3 0xb052b5a1b2a1))).map Grid.toRows)
private def box12133_11_gram153_run32 : Option (Grid 12) := box12133_11_gram153_run32Rows.map Grid.ofRows
private theorem box12133_11_gram153_run32_eq : (box12133_11_gram153_run0.bind (run row12133Orientation.signs 3 0xb052b5a1b2a1)) = box12133_11_gram153_run32 := by decide +kernel

private theorem box12133_11_gram153_run : box12133_11_gram152_left.bind (run row12133Orientation.signs 35 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b0985098ba8551a4a08190814081ba71a941a841a041b73190318031403154b8b498b198938491848143ba814381a841) = box12133_11_gram153_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b0985098ba8551a4a08190814081ba71a941a841a041b73190318031403154b8b498b198938491848143ba814381a841 box12133_11_gram153_run0_eq (box12133_11_gram153_run32_eq)

def box12133_11_gram153 : Tree 12 := .close 35 0xb052b5a1b2a150a1ba51ba41a041b58051a950a951b8b0985098ba8551a4a08190814081ba71a941a841a041b73190318031403154b8b498b198938491848143ba814381a841
private theorem box12133_11_gram153_checked : box12133_11_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram152_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram153_run (by decide +kernel)

private def box12133_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram152_right.bind (run row12133Orientation.signs 27 0x108551a454b8b581b19851a45183814354b85398b5809384b04343b180314031b198b384814343b1b384b1844381b498b19881434381))).map Grid.toRows)
private def box12133_11_gram154_run0 : Option (Grid 12) := box12133_11_gram154_run0Rows.map Grid.ofRows
private theorem box12133_11_gram154_run0_eq : (box12133_11_gram152_right.bind (run row12133Orientation.signs 27 0x108551a454b8b581b19851a45183814354b85398b5809384b04343b180314031b198b384814343b1b384b1844381b498b19881434381)) = box12133_11_gram154_run0 := by decide +kernel

private theorem box12133_11_gram154_run : box12133_11_gram152_right.bind (run row12133Orientation.signs 27 0x108551a454b8b581b19851a45183814354b85398b5809384b04343b180314031b198b384814343b1b384b1844381b498b19881434381) = box12133_11_gram154_run0 :=
  box12133_11_gram154_run0_eq

def box12133_11_gram154 : Tree 12 := .close 27 0x108551a454b8b581b19851a45183814354b85398b5809384b04343b180314031b198b384814343b1b384b1844381b498b19881434381
private theorem box12133_11_gram154_checked : box12133_11_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram152_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram154_run (by decide +kernel)

def box12133_11_gram152 : Tree 12 := .split 0 0x0 4 8 (49833067712111) box12133_11_gram153 box12133_11_gram154
private theorem box12133_11_gram152_checked : box12133_11_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram146_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram152_run box12133_11_gram152_left_eq box12133_11_gram152_right_eq box12133_11_gram153_checked box12133_11_gram154_checked

def box12133_11_gram146 : Tree 12 := .split 10 0xb580b0318031b198814393814381918481434381 1 10 (48336613357174) box12133_11_gram147 box12133_11_gram152
theorem box12133_11_gram146_checked : box12133_11_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram145_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram146_run box12133_11_gram146_left_eq box12133_11_gram146_right_eq box12133_11_gram147_checked box12133_11_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
