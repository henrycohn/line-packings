module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram889_left.bind (run row27686Orientation.signs 9 0x321021303210213032109174217332717531))).map Grid.toRows)
private def box27686_25_gram890_run0 : Option (Grid 12) := box27686_25_gram890_run0Rows.map Grid.ofRows
private theorem box27686_25_gram890_run0_eq : (box27686_25_gram889_left.bind (run row27686Orientation.signs 9 0x321021303210213032109174217332717531)) = box27686_25_gram890_run0 := by decide +kernel

private theorem box27686_25_gram890_run : box27686_25_gram889_left.bind (run row27686Orientation.signs 9 0x321021303210213032109174217332717531) = box27686_25_gram890_run0 :=
  box27686_25_gram890_run0_eq

private def box27686_25_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram890_run0 0 0 1 10 (117862767139859) false).map Grid.toRows)
private def box27686_25_gram890_left : Option (Grid 12) := box27686_25_gram890_leftRows.map Grid.ofRows
private theorem box27686_25_gram890_left_eq : splitChild? row27686Orientation.signs box27686_25_gram890_run0 0 0 1 10 (117862767139859) false = box27686_25_gram890_left := by decide +kernel

private def box27686_25_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram890_run0 0 0 1 10 (117862767139859) true).map Grid.toRows)
private def box27686_25_gram890_right : Option (Grid 12) := box27686_25_gram890_rightRows.map Grid.ofRows
private theorem box27686_25_gram890_right_eq : splitChild? row27686Orientation.signs box27686_25_gram890_run0 0 0 1 10 (117862767139859) true = box27686_25_gram890_right := by decide +kernel

private theorem box27686_25_gram891_run : box27686_25_gram890_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram890_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram890_left

private def box27686_25_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram890_left 0 0 3 7 (65214437108272) false).map Grid.toRows)
private def box27686_25_gram891_left : Option (Grid 12) := box27686_25_gram891_leftRows.map Grid.ofRows
private theorem box27686_25_gram891_left_eq : splitChild? row27686Orientation.signs box27686_25_gram890_left 0 0 3 7 (65214437108272) false = box27686_25_gram891_left := by decide +kernel

private def box27686_25_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram890_left 0 0 3 7 (65214437108272) true).map Grid.toRows)
private def box27686_25_gram891_right : Option (Grid 12) := box27686_25_gram891_rightRows.map Grid.ofRows
private theorem box27686_25_gram891_right_eq : splitChild? row27686Orientation.signs box27686_25_gram890_left 0 0 3 7 (65214437108272) true = box27686_25_gram891_right := by decide +kernel

private theorem box27686_25_gram892_run : box27686_25_gram891_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram891_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram891_left

private def box27686_25_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram891_left 0 0 1 10 (72498875745468) false).map Grid.toRows)
private def box27686_25_gram892_left : Option (Grid 12) := box27686_25_gram892_leftRows.map Grid.ofRows
private theorem box27686_25_gram892_left_eq : splitChild? row27686Orientation.signs box27686_25_gram891_left 0 0 1 10 (72498875745468) false = box27686_25_gram892_left := by decide +kernel

private def box27686_25_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram891_left 0 0 1 10 (72498875745468) true).map Grid.toRows)
private def box27686_25_gram892_right : Option (Grid 12) := box27686_25_gram892_rightRows.map Grid.ofRows
private theorem box27686_25_gram892_right_eq : splitChild? row27686Orientation.signs box27686_25_gram891_left 0 0 1 10 (72498875745468) true = box27686_25_gram892_right := by decide +kernel

private theorem box27686_25_gram893_run : box27686_25_gram892_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram892_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram892_left

private def box27686_25_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram892_left 0 0 1 7 (-149178309609010) false).map Grid.toRows)
private def box27686_25_gram893_left : Option (Grid 12) := box27686_25_gram893_leftRows.map Grid.ofRows
private theorem box27686_25_gram893_left_eq : splitChild? row27686Orientation.signs box27686_25_gram892_left 0 0 1 7 (-149178309609010) false = box27686_25_gram893_left := by decide +kernel

private def box27686_25_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram892_left 0 0 1 7 (-149178309609010) true).map Grid.toRows)
private def box27686_25_gram893_right : Option (Grid 12) := box27686_25_gram893_rightRows.map Grid.ofRows
private theorem box27686_25_gram893_right_eq : splitChild? row27686Orientation.signs box27686_25_gram892_left 0 0 1 7 (-149178309609010) true = box27686_25_gram893_right := by decide +kernel

private def box27686_25_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram893_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_25_gram894_run0 : Option (Grid 12) := box27686_25_gram894_run0Rows.map Grid.ofRows
private theorem box27686_25_gram894_run0_eq : (box27686_25_gram893_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_25_gram894_run0 := by decide +kernel

private theorem box27686_25_gram894_run : box27686_25_gram893_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_25_gram894_run0 :=
  box27686_25_gram894_run0_eq

def box27686_25_gram894 : Tree 12 := .close 1 0x3271
private theorem box27686_25_gram894_checked : box27686_25_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram893_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram894_run (by decide +kernel)

private def box27686_25_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram893_right.bind (run row27686Orientation.signs 2 0x75a19741))).map Grid.toRows)
private def box27686_25_gram895_run0 : Option (Grid 12) := box27686_25_gram895_run0Rows.map Grid.ofRows
private theorem box27686_25_gram895_run0_eq : (box27686_25_gram893_right.bind (run row27686Orientation.signs 2 0x75a19741)) = box27686_25_gram895_run0 := by decide +kernel

private theorem box27686_25_gram895_run : box27686_25_gram893_right.bind (run row27686Orientation.signs 2 0x75a19741) = box27686_25_gram895_run0 :=
  box27686_25_gram895_run0_eq

private def box27686_25_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram895_run0 0 0 3 7 (42449423401965) false).map Grid.toRows)
private def box27686_25_gram895_left : Option (Grid 12) := box27686_25_gram895_leftRows.map Grid.ofRows
private theorem box27686_25_gram895_left_eq : splitChild? row27686Orientation.signs box27686_25_gram895_run0 0 0 3 7 (42449423401965) false = box27686_25_gram895_left := by decide +kernel

private def box27686_25_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram895_run0 0 0 3 7 (42449423401965) true).map Grid.toRows)
private def box27686_25_gram895_right : Option (Grid 12) := box27686_25_gram895_rightRows.map Grid.ofRows
private theorem box27686_25_gram895_right_eq : splitChild? row27686Orientation.signs box27686_25_gram895_run0 0 0 3 7 (42449423401965) true = box27686_25_gram895_right := by decide +kernel

private def box27686_25_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram895_left.bind (run row27686Orientation.signs 4 0x6320607276537031))).map Grid.toRows)
private def box27686_25_gram896_run0 : Option (Grid 12) := box27686_25_gram896_run0Rows.map Grid.ofRows
private theorem box27686_25_gram896_run0_eq : (box27686_25_gram895_left.bind (run row27686Orientation.signs 4 0x6320607276537031)) = box27686_25_gram896_run0 := by decide +kernel

private theorem box27686_25_gram896_run : box27686_25_gram895_left.bind (run row27686Orientation.signs 4 0x6320607276537031) = box27686_25_gram896_run0 :=
  box27686_25_gram896_run0_eq

private def box27686_25_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram896_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram896_left : Option (Grid 12) := box27686_25_gram896_leftRows.map Grid.ofRows
private theorem box27686_25_gram896_left_eq : splitChild? row27686Orientation.signs box27686_25_gram896_run0 0 0 1 10 (49816930048273) false = box27686_25_gram896_left := by decide +kernel

private def box27686_25_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram896_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram896_right : Option (Grid 12) := box27686_25_gram896_rightRows.map Grid.ofRows
private theorem box27686_25_gram896_right_eq : splitChild? row27686Orientation.signs box27686_25_gram896_run0 0 0 1 10 (49816930048273) true = box27686_25_gram896_right := by decide +kernel

private def box27686_25_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram896_left.bind (run row27686Orientation.signs 12 0x437575635471637063757563765363706375765375a154a1))).map Grid.toRows)
private def box27686_25_gram897_run0 : Option (Grid 12) := box27686_25_gram897_run0Rows.map Grid.ofRows
private theorem box27686_25_gram897_run0_eq : (box27686_25_gram896_left.bind (run row27686Orientation.signs 12 0x437575635471637063757563765363706375765375a154a1)) = box27686_25_gram897_run0 := by decide +kernel

private theorem box27686_25_gram897_run : box27686_25_gram896_left.bind (run row27686Orientation.signs 12 0x437575635471637063757563765363706375765375a154a1) = box27686_25_gram897_run0 :=
  box27686_25_gram897_run0_eq

private def box27686_25_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram897_run0 0 0 1 7 (-133376555782325) false).map Grid.toRows)
private def box27686_25_gram897_left : Option (Grid 12) := box27686_25_gram897_leftRows.map Grid.ofRows
private theorem box27686_25_gram897_left_eq : splitChild? row27686Orientation.signs box27686_25_gram897_run0 0 0 1 7 (-133376555782325) false = box27686_25_gram897_left := by decide +kernel

private def box27686_25_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram897_run0 0 0 1 7 (-133376555782325) true).map Grid.toRows)
private def box27686_25_gram897_right : Option (Grid 12) := box27686_25_gram897_rightRows.map Grid.ofRows
private theorem box27686_25_gram897_right_eq : splitChild? row27686Orientation.signs box27686_25_gram897_run0 0 0 1 7 (-133376555782325) true = box27686_25_gram897_right := by decide +kernel

private def box27686_25_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram897_left.bind (run row27686Orientation.signs 20 0x987387a29852853282a152a1a271a251954192319740823021303210927691749573217332717031))).map Grid.toRows)
private def box27686_25_gram898_run0 : Option (Grid 12) := box27686_25_gram898_run0Rows.map Grid.ofRows
private theorem box27686_25_gram898_run0_eq : (box27686_25_gram897_left.bind (run row27686Orientation.signs 20 0x987387a29852853282a152a1a271a251954192319740823021303210927691749573217332717031)) = box27686_25_gram898_run0 := by decide +kernel

private theorem box27686_25_gram898_run : box27686_25_gram897_left.bind (run row27686Orientation.signs 20 0x987387a29852853282a152a1a271a251954192319740823021303210927691749573217332717031) = box27686_25_gram898_run0 :=
  box27686_25_gram898_run0_eq

def box27686_25_gram898 : Tree 12 := .close 20 0x987387a29852853282a152a1a271a251954192319740823021303210927691749573217332717031
private theorem box27686_25_gram898_checked : box27686_25_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram897_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram898_run (by decide +kernel)

private def box27686_25_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram897_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a083a3414031a4714371))).map Grid.toRows)
private def box27686_25_gram899_run0 : Option (Grid 12) := box27686_25_gram899_run0Rows.map Grid.ofRows
private theorem box27686_25_gram899_run0_eq : (box27686_25_gram897_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a083a3414031a4714371)) = box27686_25_gram899_run0 := by decide +kernel

private theorem box27686_25_gram899_run : box27686_25_gram897_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a083a3414031a4714371) = box27686_25_gram899_run0 :=
  box27686_25_gram899_run0_eq

def box27686_25_gram899 : Tree 12 := .close 11 0x987387a19870974087a380a3a083a3414031a4714371
private theorem box27686_25_gram899_checked : box27686_25_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram897_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram899_run (by decide +kernel)

def box27686_25_gram897 : Tree 12 := .split 12 0x437575635471637063757563765363706375765375a154a1 1 7 (-133376555782325) box27686_25_gram898 box27686_25_gram899
private theorem box27686_25_gram897_checked : box27686_25_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram896_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram897_run box27686_25_gram897_left_eq box27686_25_gram897_right_eq box27686_25_gram898_checked box27686_25_gram899_checked

private theorem box27686_25_gram900_run : box27686_25_gram896_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram896_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram896_right

private def box27686_25_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram896_right 0 0 1 7 (-133520538374435) false).map Grid.toRows)
private def box27686_25_gram900_left : Option (Grid 12) := box27686_25_gram900_leftRows.map Grid.ofRows
private theorem box27686_25_gram900_left_eq : splitChild? row27686Orientation.signs box27686_25_gram896_right 0 0 1 7 (-133520538374435) false = box27686_25_gram900_left := by decide +kernel

private def box27686_25_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram896_right 0 0 1 7 (-133520538374435) true).map Grid.toRows)
private def box27686_25_gram900_right : Option (Grid 12) := box27686_25_gram900_rightRows.map Grid.ofRows
private theorem box27686_25_gram900_right_eq : splitChild? row27686Orientation.signs box27686_25_gram896_right 0 0 1 7 (-133520538374435) true = box27686_25_gram900_right := by decide +kernel

private def box27686_25_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram900_left.bind (run row27686Orientation.signs 24 0x90a8a094a983a083a07390738073a3419870974087a380a3a07390734371a941a3414031437097409173a47143717031))).map Grid.toRows)
private def box27686_25_gram901_run0 : Option (Grid 12) := box27686_25_gram901_run0Rows.map Grid.ofRows
private theorem box27686_25_gram901_run0_eq : (box27686_25_gram900_left.bind (run row27686Orientation.signs 24 0x90a8a094a983a083a07390738073a3419870974087a380a3a07390734371a941a3414031437097409173a47143717031)) = box27686_25_gram901_run0 := by decide +kernel

private theorem box27686_25_gram901_run : box27686_25_gram900_left.bind (run row27686Orientation.signs 24 0x90a8a094a983a083a07390738073a3419870974087a380a3a07390734371a941a3414031437097409173a47143717031) = box27686_25_gram901_run0 :=
  box27686_25_gram901_run0_eq

def box27686_25_gram901 : Tree 12 := .close 24 0x90a8a094a983a083a07390738073a3419870974087a380a3a07390734371a941a3414031437097409173a47143717031
private theorem box27686_25_gram901_checked : box27686_25_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram900_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram901_run (by decide +kernel)

private def box27686_25_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram900_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a34140314371435154a1a471))).map Grid.toRows)
private def box27686_25_gram902_run0 : Option (Grid 12) := box27686_25_gram902_run0Rows.map Grid.ofRows
private theorem box27686_25_gram902_run0_eq : (box27686_25_gram900_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a34140314371435154a1a471)) = box27686_25_gram902_run0 := by decide +kernel

private theorem box27686_25_gram902_run : box27686_25_gram900_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a34140314371435154a1a471) = box27686_25_gram902_run0 :=
  box27686_25_gram902_run0_eq

def box27686_25_gram902 : Tree 12 := .close 11 0x987387a19870974087a3a34140314371435154a1a471
private theorem box27686_25_gram902_checked : box27686_25_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram900_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram902_run (by decide +kernel)

def box27686_25_gram900 : Tree 12 := .split 0 0x0 1 7 (-133520538374435) box27686_25_gram901 box27686_25_gram902
private theorem box27686_25_gram900_checked : box27686_25_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram896_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram900_run box27686_25_gram900_left_eq box27686_25_gram900_right_eq box27686_25_gram901_checked box27686_25_gram902_checked

def box27686_25_gram896 : Tree 12 := .split 4 0x6320607276537031 1 10 (49816930048273) box27686_25_gram897 box27686_25_gram900
private theorem box27686_25_gram896_checked : box27686_25_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram895_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram896_run box27686_25_gram896_left_eq box27686_25_gram896_right_eq box27686_25_gram897_checked box27686_25_gram900_checked

private def box27686_25_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram895_right.bind (run row27686Orientation.signs 10 0x9231213032108273923021303210917321733271))).map Grid.toRows)
private def box27686_25_gram903_run0 : Option (Grid 12) := box27686_25_gram903_run0Rows.map Grid.ofRows
private theorem box27686_25_gram903_run0_eq : (box27686_25_gram895_right.bind (run row27686Orientation.signs 10 0x9231213032108273923021303210917321733271)) = box27686_25_gram903_run0 := by decide +kernel

private theorem box27686_25_gram903_run : box27686_25_gram895_right.bind (run row27686Orientation.signs 10 0x9231213032108273923021303210917321733271) = box27686_25_gram903_run0 :=
  box27686_25_gram903_run0_eq

private def box27686_25_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram903_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram903_left : Option (Grid 12) := box27686_25_gram903_leftRows.map Grid.ofRows
private theorem box27686_25_gram903_left_eq : splitChild? row27686Orientation.signs box27686_25_gram903_run0 0 0 1 10 (49816930048273) false = box27686_25_gram903_left := by decide +kernel

private def box27686_25_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram903_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram903_right : Option (Grid 12) := box27686_25_gram903_rightRows.map Grid.ofRows
private theorem box27686_25_gram903_right_eq : splitChild? row27686Orientation.signs box27686_25_gram903_run0 0 0 1 10 (49816930048273) true = box27686_25_gram903_right := by decide +kernel

private def box27686_25_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram903_left.bind (run row27686Orientation.signs 7 0x9174978387a2983282a1a271a251))).map Grid.toRows)
private def box27686_25_gram904_run0 : Option (Grid 12) := box27686_25_gram904_run0Rows.map Grid.ofRows
private theorem box27686_25_gram904_run0_eq : (box27686_25_gram903_left.bind (run row27686Orientation.signs 7 0x9174978387a2983282a1a271a251)) = box27686_25_gram904_run0 := by decide +kernel

private theorem box27686_25_gram904_run : box27686_25_gram903_left.bind (run row27686Orientation.signs 7 0x9174978387a2983282a1a271a251) = box27686_25_gram904_run0 :=
  box27686_25_gram904_run0_eq

def box27686_25_gram904 : Tree 12 := .close 7 0x9174978387a2983282a1a271a251
private theorem box27686_25_gram904_checked : box27686_25_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram903_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram904_run (by decide +kernel)

private def box27686_25_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram903_right.bind (run row27686Orientation.signs 3 0x42a1a471a251))).map Grid.toRows)
private def box27686_25_gram905_run0 : Option (Grid 12) := box27686_25_gram905_run0Rows.map Grid.ofRows
private theorem box27686_25_gram905_run0_eq : (box27686_25_gram903_right.bind (run row27686Orientation.signs 3 0x42a1a471a251)) = box27686_25_gram905_run0 := by decide +kernel

private theorem box27686_25_gram905_run : box27686_25_gram903_right.bind (run row27686Orientation.signs 3 0x42a1a471a251) = box27686_25_gram905_run0 :=
  box27686_25_gram905_run0_eq

private def box27686_25_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram905_run0 0 0 1 7 (-132003088362738) false).map Grid.toRows)
private def box27686_25_gram905_left : Option (Grid 12) := box27686_25_gram905_leftRows.map Grid.ofRows
private theorem box27686_25_gram905_left_eq : splitChild? row27686Orientation.signs box27686_25_gram905_run0 0 0 1 7 (-132003088362738) false = box27686_25_gram905_left := by decide +kernel

private def box27686_25_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram905_run0 0 0 1 7 (-132003088362738) true).map Grid.toRows)
private def box27686_25_gram905_right : Option (Grid 12) := box27686_25_gram905_rightRows.map Grid.ofRows
private theorem box27686_25_gram905_right_eq : splitChild? row27686Orientation.signs box27686_25_gram905_run0 0 0 1 7 (-132003088362738) true = box27686_25_gram905_right := by decide +kernel

private def box27686_25_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram905_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_25_gram906_run0 : Option (Grid 12) := box27686_25_gram906_run0Rows.map Grid.ofRows
private theorem box27686_25_gram906_run0_eq : (box27686_25_gram905_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_25_gram906_run0 := by decide +kernel

private theorem box27686_25_gram906_run : box27686_25_gram905_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_25_gram906_run0 :=
  box27686_25_gram906_run0_eq

def box27686_25_gram906 : Tree 12 := .close 1 0x3271
private theorem box27686_25_gram906_checked : box27686_25_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram905_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram906_run (by decide +kernel)

private def box27686_25_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram905_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031))).map Grid.toRows)
private def box27686_25_gram907_run0 : Option (Grid 12) := box27686_25_gram907_run0Rows.map Grid.ofRows
private theorem box27686_25_gram907_run0_eq : (box27686_25_gram905_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031)) = box27686_25_gram907_run0 := by decide +kernel

private theorem box27686_25_gram907_run : box27686_25_gram905_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031) = box27686_25_gram907_run0 :=
  box27686_25_gram907_run0_eq

def box27686_25_gram907 : Tree 12 := .close 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031
private theorem box27686_25_gram907_checked : box27686_25_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram905_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram907_run (by decide +kernel)

def box27686_25_gram905 : Tree 12 := .split 3 0x42a1a471a251 1 7 (-132003088362738) box27686_25_gram906 box27686_25_gram907
private theorem box27686_25_gram905_checked : box27686_25_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram903_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram905_run box27686_25_gram905_left_eq box27686_25_gram905_right_eq box27686_25_gram906_checked box27686_25_gram907_checked

def box27686_25_gram903 : Tree 12 := .split 10 0x9231213032108273923021303210917321733271 1 10 (49816930048273) box27686_25_gram904 box27686_25_gram905
private theorem box27686_25_gram903_checked : box27686_25_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram895_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram903_run box27686_25_gram903_left_eq box27686_25_gram903_right_eq box27686_25_gram904_checked box27686_25_gram905_checked

def box27686_25_gram895 : Tree 12 := .split 2 0x75a19741 3 7 (42449423401965) box27686_25_gram896 box27686_25_gram903
private theorem box27686_25_gram895_checked : box27686_25_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram893_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram895_run box27686_25_gram895_left_eq box27686_25_gram895_right_eq box27686_25_gram896_checked box27686_25_gram903_checked

def box27686_25_gram893 : Tree 12 := .split 0 0x0 1 7 (-149178309609010) box27686_25_gram894 box27686_25_gram895
private theorem box27686_25_gram893_checked : box27686_25_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram892_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram893_run box27686_25_gram893_left_eq box27686_25_gram893_right_eq box27686_25_gram894_checked box27686_25_gram895_checked

private theorem box27686_25_gram908_run : box27686_25_gram892_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram892_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram892_right

private def box27686_25_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram892_right 0 0 1 7 (-149178309609010) false).map Grid.toRows)
private def box27686_25_gram908_left : Option (Grid 12) := box27686_25_gram908_leftRows.map Grid.ofRows
private theorem box27686_25_gram908_left_eq : splitChild? row27686Orientation.signs box27686_25_gram892_right 0 0 1 7 (-149178309609010) false = box27686_25_gram908_left := by decide +kernel

private def box27686_25_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram892_right 0 0 1 7 (-149178309609010) true).map Grid.toRows)
private def box27686_25_gram908_right : Option (Grid 12) := box27686_25_gram908_rightRows.map Grid.ofRows
private theorem box27686_25_gram908_right_eq : splitChild? row27686Orientation.signs box27686_25_gram892_right 0 0 1 7 (-149178309609010) true = box27686_25_gram908_right := by decide +kernel

private def box27686_25_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram908_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_25_gram909_run0 : Option (Grid 12) := box27686_25_gram909_run0Rows.map Grid.ofRows
private theorem box27686_25_gram909_run0_eq : (box27686_25_gram908_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_25_gram909_run0 := by decide +kernel

private theorem box27686_25_gram909_run : box27686_25_gram908_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_25_gram909_run0 :=
  box27686_25_gram909_run0_eq

def box27686_25_gram909 : Tree 12 := .close 1 0x3271
private theorem box27686_25_gram909_checked : box27686_25_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram908_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram909_run (by decide +kernel)

private def box27686_25_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram908_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_25_gram910_run0 : Option (Grid 12) := box27686_25_gram910_run0Rows.map Grid.ofRows
private theorem box27686_25_gram910_run0_eq : (box27686_25_gram908_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_25_gram910_run0 := by decide +kernel

private theorem box27686_25_gram910_run : box27686_25_gram908_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_25_gram910_run0 :=
  box27686_25_gram910_run0_eq

private def box27686_25_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram910_run0 0 0 3 7 (42449423401965) false).map Grid.toRows)
private def box27686_25_gram910_left : Option (Grid 12) := box27686_25_gram910_leftRows.map Grid.ofRows
private theorem box27686_25_gram910_left_eq : splitChild? row27686Orientation.signs box27686_25_gram910_run0 0 0 3 7 (42449423401965) false = box27686_25_gram910_left := by decide +kernel

private def box27686_25_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram910_run0 0 0 3 7 (42449423401965) true).map Grid.toRows)
private def box27686_25_gram910_right : Option (Grid 12) := box27686_25_gram910_rightRows.map Grid.ofRows
private theorem box27686_25_gram910_right_eq : splitChild? row27686Orientation.signs box27686_25_gram910_run0 0 0 3 7 (42449423401965) true = box27686_25_gram910_right := by decide +kernel

private def box27686_25_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram910_left.bind (run row27686Orientation.signs 2 0x91737031))).map Grid.toRows)
private def box27686_25_gram911_run0 : Option (Grid 12) := box27686_25_gram911_run0Rows.map Grid.ofRows
private theorem box27686_25_gram911_run0_eq : (box27686_25_gram910_left.bind (run row27686Orientation.signs 2 0x91737031)) = box27686_25_gram911_run0 := by decide +kernel

private theorem box27686_25_gram911_run : box27686_25_gram910_left.bind (run row27686Orientation.signs 2 0x91737031) = box27686_25_gram911_run0 :=
  box27686_25_gram911_run0_eq

private def box27686_25_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram911_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram911_left : Option (Grid 12) := box27686_25_gram911_leftRows.map Grid.ofRows
private theorem box27686_25_gram911_left_eq : splitChild? row27686Orientation.signs box27686_25_gram911_run0 0 0 1 10 (95180821442663) false = box27686_25_gram911_left := by decide +kernel

private def box27686_25_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram911_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram911_right : Option (Grid 12) := box27686_25_gram911_rightRows.map Grid.ofRows
private theorem box27686_25_gram911_right_eq : splitChild? row27686Orientation.signs box27686_25_gram911_run0 0 0 1 10 (95180821442663) true = box27686_25_gram911_right := by decide +kernel

private def box27686_25_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram911_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_25_gram912_run0 : Option (Grid 12) := box27686_25_gram912_run0Rows.map Grid.ofRows
private theorem box27686_25_gram912_run0_eq : (box27686_25_gram911_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_25_gram912_run0 := by decide +kernel

private theorem box27686_25_gram912_run : box27686_25_gram911_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_25_gram912_run0 :=
  box27686_25_gram912_run0_eq

private def box27686_25_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram912_run0 0 0 1 7 (-133520538374435) false).map Grid.toRows)
private def box27686_25_gram912_left : Option (Grid 12) := box27686_25_gram912_leftRows.map Grid.ofRows
private theorem box27686_25_gram912_left_eq : splitChild? row27686Orientation.signs box27686_25_gram912_run0 0 0 1 7 (-133520538374435) false = box27686_25_gram912_left := by decide +kernel

private def box27686_25_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram912_run0 0 0 1 7 (-133520538374435) true).map Grid.toRows)
private def box27686_25_gram912_right : Option (Grid 12) := box27686_25_gram912_rightRows.map Grid.ofRows
private theorem box27686_25_gram912_right_eq : splitChild? row27686Orientation.signs box27686_25_gram912_run0 0 0 1 7 (-133520538374435) true = box27686_25_gram912_right := by decide +kernel

private def box27686_25_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram912_left.bind (run row27686Orientation.signs 26 0xa9839873a3219870a94097402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031))).map Grid.toRows)
private def box27686_25_gram913_run0 : Option (Grid 12) := box27686_25_gram913_run0Rows.map Grid.ofRows
private theorem box27686_25_gram913_run0_eq : (box27686_25_gram912_left.bind (run row27686Orientation.signs 26 0xa9839873a3219870a94097402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031)) = box27686_25_gram913_run0 := by decide +kernel

private theorem box27686_25_gram913_run : box27686_25_gram912_left.bind (run row27686Orientation.signs 26 0xa9839873a3219870a94097402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031) = box27686_25_gram913_run0 :=
  box27686_25_gram913_run0_eq

def box27686_25_gram913 : Tree 12 := .close 26 0xa9839873a3219870a94097402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031
private theorem box27686_25_gram913_checked : box27686_25_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram912_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram913_run (by decide +kernel)

private def box27686_25_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram912_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_25_gram914_run0 : Option (Grid 12) := box27686_25_gram914_run0Rows.map Grid.ofRows
private theorem box27686_25_gram914_run0_eq : (box27686_25_gram912_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031)) = box27686_25_gram914_run0 := by decide +kernel

private theorem box27686_25_gram914_run : box27686_25_gram912_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031) = box27686_25_gram914_run0 :=
  box27686_25_gram914_run0_eq

def box27686_25_gram914 : Tree 12 := .close 11 0x987387a19870974087a380a3a073a341403143717031
private theorem box27686_25_gram914_checked : box27686_25_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram912_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram914_run (by decide +kernel)

def box27686_25_gram912 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133520538374435) box27686_25_gram913 box27686_25_gram914
private theorem box27686_25_gram912_checked : box27686_25_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram911_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram912_run box27686_25_gram912_left_eq box27686_25_gram912_right_eq box27686_25_gram913_checked box27686_25_gram914_checked

private def box27686_25_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram911_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_25_gram915_run0 : Option (Grid 12) := box27686_25_gram915_run0Rows.map Grid.ofRows
private theorem box27686_25_gram915_run0_eq : (box27686_25_gram911_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941)) = box27686_25_gram915_run0 := by decide +kernel

private theorem box27686_25_gram915_run : box27686_25_gram911_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941) = box27686_25_gram915_run0 :=
  box27686_25_gram915_run0_eq

private def box27686_25_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram915_run0 0 0 1 7 (-133520538374435) false).map Grid.toRows)
private def box27686_25_gram915_left : Option (Grid 12) := box27686_25_gram915_leftRows.map Grid.ofRows
private theorem box27686_25_gram915_left_eq : splitChild? row27686Orientation.signs box27686_25_gram915_run0 0 0 1 7 (-133520538374435) false = box27686_25_gram915_left := by decide +kernel

private def box27686_25_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram915_run0 0 0 1 7 (-133520538374435) true).map Grid.toRows)
private def box27686_25_gram915_right : Option (Grid 12) := box27686_25_gram915_rightRows.map Grid.ofRows
private theorem box27686_25_gram915_right_eq : splitChild? row27686Orientation.signs box27686_25_gram915_run0 0 0 1 7 (-133520538374435) true = box27686_25_gram915_right := by decide +kernel

private def box27686_25_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram915_left.bind (run row27686Orientation.signs 30 0xa983a3219870a94097402130321087a380a3a273a0739073a321974021303210a2739073a271a3414031a3709740213032102173a471437132717031))).map Grid.toRows)
private def box27686_25_gram916_run0 : Option (Grid 12) := box27686_25_gram916_run0Rows.map Grid.ofRows
private theorem box27686_25_gram916_run0_eq : (box27686_25_gram915_left.bind (run row27686Orientation.signs 30 0xa983a3219870a94097402130321087a380a3a273a0739073a321974021303210a2739073a271a3414031a3709740213032102173a471437132717031)) = box27686_25_gram916_run0 := by decide +kernel

private theorem box27686_25_gram916_run : box27686_25_gram915_left.bind (run row27686Orientation.signs 30 0xa983a3219870a94097402130321087a380a3a273a0739073a321974021303210a2739073a271a3414031a3709740213032102173a471437132717031) = box27686_25_gram916_run0 :=
  box27686_25_gram916_run0_eq

def box27686_25_gram916 : Tree 12 := .close 30 0xa983a3219870a94097402130321087a380a3a273a0739073a321974021303210a2739073a271a3414031a3709740213032102173a471437132717031
private theorem box27686_25_gram916_checked : box27686_25_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram915_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram916_run (by decide +kernel)

private def box27686_25_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram915_right.bind (run row27686Orientation.signs 12 0xa094a98398739870974087a380a3a073a3414031a4714371))).map Grid.toRows)
private def box27686_25_gram917_run0 : Option (Grid 12) := box27686_25_gram917_run0Rows.map Grid.ofRows
private theorem box27686_25_gram917_run0_eq : (box27686_25_gram915_right.bind (run row27686Orientation.signs 12 0xa094a98398739870974087a380a3a073a3414031a4714371)) = box27686_25_gram917_run0 := by decide +kernel

private theorem box27686_25_gram917_run : box27686_25_gram915_right.bind (run row27686Orientation.signs 12 0xa094a98398739870974087a380a3a073a3414031a4714371) = box27686_25_gram917_run0 :=
  box27686_25_gram917_run0_eq

def box27686_25_gram917 : Tree 12 := .close 12 0xa094a98398739870974087a380a3a073a3414031a4714371
private theorem box27686_25_gram917_checked : box27686_25_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram915_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram917_run (by decide +kernel)

def box27686_25_gram915 : Tree 12 := .split 7 0x4351a051507375a154a1a471a941 1 7 (-133520538374435) box27686_25_gram916 box27686_25_gram917
private theorem box27686_25_gram915_checked : box27686_25_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram911_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram915_run box27686_25_gram915_left_eq box27686_25_gram915_right_eq box27686_25_gram916_checked box27686_25_gram917_checked

def box27686_25_gram911 : Tree 12 := .split 2 0x91737031 1 10 (95180821442663) box27686_25_gram912 box27686_25_gram915
private theorem box27686_25_gram911_checked : box27686_25_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram910_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram911_run box27686_25_gram911_left_eq box27686_25_gram911_right_eq box27686_25_gram912_checked box27686_25_gram915_checked

private def box27686_25_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram910_right.bind (run row27686Orientation.signs 20 0x4371435171327032703121303210713254a1a4712130321021303210502121303210213091733271))).map Grid.toRows)
private def box27686_25_gram918_run0 : Option (Grid 12) := box27686_25_gram918_run0Rows.map Grid.ofRows
private theorem box27686_25_gram918_run0_eq : (box27686_25_gram910_right.bind (run row27686Orientation.signs 20 0x4371435171327032703121303210713254a1a4712130321021303210502121303210213091733271)) = box27686_25_gram918_run0 := by decide +kernel

private theorem box27686_25_gram918_run : box27686_25_gram910_right.bind (run row27686Orientation.signs 20 0x4371435171327032703121303210713254a1a4712130321021303210502121303210213091733271) = box27686_25_gram918_run0 :=
  box27686_25_gram918_run0_eq

private def box27686_25_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram918_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram918_left : Option (Grid 12) := box27686_25_gram918_leftRows.map Grid.ofRows
private theorem box27686_25_gram918_left_eq : splitChild? row27686Orientation.signs box27686_25_gram918_run0 0 0 1 10 (95180821442663) false = box27686_25_gram918_left := by decide +kernel

private def box27686_25_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram918_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram918_right : Option (Grid 12) := box27686_25_gram918_rightRows.map Grid.ofRows
private theorem box27686_25_gram918_right_eq : splitChild? row27686Orientation.signs box27686_25_gram918_run0 0 0 1 10 (95180821442663) true = box27686_25_gram918_right := by decide +kernel

private def box27686_25_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram918_left.bind (run row27686Orientation.signs 32 0x9074978387a198418741872184a0a490849084a78493a983a0738073873282a1987087a382738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a271a051a341))).map Grid.toRows)
private def box27686_25_gram919_run0 : Option (Grid 12) := box27686_25_gram919_run0Rows.map Grid.ofRows
private theorem box27686_25_gram919_run0_eq : (box27686_25_gram918_left.bind (run row27686Orientation.signs 32 0x9074978387a198418741872184a0a490849084a78493a983a0738073873282a1987087a382738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a271a051a341)) = box27686_25_gram919_run0 := by decide +kernel

private def box27686_25_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram919_run0.bind (run row27686Orientation.signs 6 0x9074978387a1984187418721))).map Grid.toRows)
private def box27686_25_gram919_run32 : Option (Grid 12) := box27686_25_gram919_run32Rows.map Grid.ofRows
private theorem box27686_25_gram919_run32_eq : (box27686_25_gram919_run0.bind (run row27686Orientation.signs 6 0x9074978387a1984187418721)) = box27686_25_gram919_run32 := by decide +kernel

private theorem box27686_25_gram919_run : box27686_25_gram918_left.bind (run row27686Orientation.signs 38 0x9074978387a198418741872184a0a490849084a78493a983a0738073873282a1987087a382738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a271a051a341) = box27686_25_gram919_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x9074978387a198418741872184a0a490849084a78493a983a0738073873282a1987087a382738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a271a051a341 box27686_25_gram919_run0_eq (box27686_25_gram919_run32_eq)

def box27686_25_gram919 : Tree 12 := .close 38 0x9074978387a198418741872184a0a490849084a78493a983a0738073873282a1987087a382738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a271a051a341
private theorem box27686_25_gram919_checked : box27686_25_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram918_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram919_run (by decide +kernel)

private def box27686_25_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram918_right.bind (run row27686Orientation.signs 32 0x71a871a48194a1749174978384a1a48187a0a4908490984080a9879384938193a98398738073435198a087a084a0a49084a7a983807354a187a08790a4909870a98380739870a94087a3a0738073a321974087a3a273a3414031a321a2734351a341a321a27354a1a471a271a051a941a341))).map Grid.toRows)
private def box27686_25_gram920_run0 : Option (Grid 12) := box27686_25_gram920_run0Rows.map Grid.ofRows
private theorem box27686_25_gram920_run0_eq : (box27686_25_gram918_right.bind (run row27686Orientation.signs 32 0x71a871a48194a1749174978384a1a48187a0a4908490984080a9879384938193a98398738073435198a087a084a0a49084a7a983807354a187a08790a4909870a98380739870a94087a3a0738073a321974087a3a273a3414031a321a2734351a341a321a27354a1a471a271a051a941a341)) = box27686_25_gram920_run0 := by decide +kernel

private def box27686_25_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram920_run0.bind (run row27686Orientation.signs 25 0x71a871a48194a1749174978384a1a48187a0a4908490984080a9879384938193a98398738073435198a087a084a0a49084a7))).map Grid.toRows)
private def box27686_25_gram920_run32 : Option (Grid 12) := box27686_25_gram920_run32Rows.map Grid.ofRows
private theorem box27686_25_gram920_run32_eq : (box27686_25_gram920_run0.bind (run row27686Orientation.signs 25 0x71a871a48194a1749174978384a1a48187a0a4908490984080a9879384938193a98398738073435198a087a084a0a49084a7)) = box27686_25_gram920_run32 := by decide +kernel

private theorem box27686_25_gram920_run : box27686_25_gram918_right.bind (run row27686Orientation.signs 57 0x71a871a48194a1749174978384a1a48187a0a4908490984080a9879384938193a98398738073435198a087a084a0a49084a7a983807354a187a08790a4909870a98380739870a94087a3a0738073a321974087a3a273a3414031a321a2734351a341a321a27354a1a471a271a051a941a341) = box27686_25_gram920_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x71a871a48194a1749174978384a1a48187a0a4908490984080a9879384938193a98398738073435198a087a084a0a49084a7a983807354a187a08790a4909870a98380739870a94087a3a0738073a321974087a3a273a3414031a321a2734351a341a321a27354a1a471a271a051a941a341 box27686_25_gram920_run0_eq (box27686_25_gram920_run32_eq)

def box27686_25_gram920 : Tree 12 := .close 57 0x71a871a48194a1749174978384a1a48187a0a4908490984080a9879384938193a98398738073435198a087a084a0a49084a7a983807354a187a08790a4909870a98380739870a94087a3a0738073a321974087a3a273a3414031a321a2734351a341a321a27354a1a471a271a051a941a341
private theorem box27686_25_gram920_checked : box27686_25_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram918_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram920_run (by decide +kernel)

def box27686_25_gram918 : Tree 12 := .split 20 0x4371435171327032703121303210713254a1a4712130321021303210502121303210213091733271 1 10 (95180821442663) box27686_25_gram919 box27686_25_gram920
private theorem box27686_25_gram918_checked : box27686_25_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram910_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram918_run box27686_25_gram918_left_eq box27686_25_gram918_right_eq box27686_25_gram919_checked box27686_25_gram920_checked

def box27686_25_gram910 : Tree 12 := .split 1 0x9741 3 7 (42449423401965) box27686_25_gram911 box27686_25_gram918
private theorem box27686_25_gram910_checked : box27686_25_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram908_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram910_run box27686_25_gram910_left_eq box27686_25_gram910_right_eq box27686_25_gram911_checked box27686_25_gram918_checked

def box27686_25_gram908 : Tree 12 := .split 0 0x0 1 7 (-149178309609010) box27686_25_gram909 box27686_25_gram910
private theorem box27686_25_gram908_checked : box27686_25_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram892_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram908_run box27686_25_gram908_left_eq box27686_25_gram908_right_eq box27686_25_gram909_checked box27686_25_gram910_checked

def box27686_25_gram892 : Tree 12 := .split 0 0x0 1 10 (72498875745468) box27686_25_gram893 box27686_25_gram908
private theorem box27686_25_gram892_checked : box27686_25_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram891_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram892_run box27686_25_gram892_left_eq box27686_25_gram892_right_eq box27686_25_gram893_checked box27686_25_gram908_checked

private def box27686_25_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram891_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_25_gram921_run0 : Option (Grid 12) := box27686_25_gram921_run0Rows.map Grid.ofRows
private theorem box27686_25_gram921_run0_eq : (box27686_25_gram891_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_25_gram921_run0 := by decide +kernel

private theorem box27686_25_gram921_run : box27686_25_gram891_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_25_gram921_run0 :=
  box27686_25_gram921_run0_eq

def box27686_25_gram921 : Tree 12 := .close 3 0x321021733271
private theorem box27686_25_gram921_checked : box27686_25_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram891_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram921_run (by decide +kernel)

def box27686_25_gram891 : Tree 12 := .split 0 0x0 3 7 (65214437108272) box27686_25_gram892 box27686_25_gram921
private theorem box27686_25_gram891_checked : box27686_25_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram890_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram891_run box27686_25_gram891_left_eq box27686_25_gram891_right_eq box27686_25_gram892_checked box27686_25_gram921_checked

private theorem box27686_25_gram922_run : box27686_25_gram890_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram890_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram890_right

private def box27686_25_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram890_right 0 0 3 7 (65214437108272) false).map Grid.toRows)
private def box27686_25_gram922_left : Option (Grid 12) := box27686_25_gram922_leftRows.map Grid.ofRows
private theorem box27686_25_gram922_left_eq : splitChild? row27686Orientation.signs box27686_25_gram890_right 0 0 3 7 (65214437108272) false = box27686_25_gram922_left := by decide +kernel

private def box27686_25_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram890_right 0 0 3 7 (65214437108272) true).map Grid.toRows)
private def box27686_25_gram922_right : Option (Grid 12) := box27686_25_gram922_rightRows.map Grid.ofRows
private theorem box27686_25_gram922_right_eq : splitChild? row27686Orientation.signs box27686_25_gram890_right 0 0 3 7 (65214437108272) true = box27686_25_gram922_right := by decide +kernel

private theorem box27686_25_gram923_run : box27686_25_gram922_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram922_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram922_left

private def box27686_25_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram922_left 0 0 1 10 (163226658534249) false).map Grid.toRows)
private def box27686_25_gram923_left : Option (Grid 12) := box27686_25_gram923_leftRows.map Grid.ofRows
private theorem box27686_25_gram923_left_eq : splitChild? row27686Orientation.signs box27686_25_gram922_left 0 0 1 10 (163226658534249) false = box27686_25_gram923_left := by decide +kernel

private def box27686_25_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram922_left 0 0 1 10 (163226658534249) true).map Grid.toRows)
private def box27686_25_gram923_right : Option (Grid 12) := box27686_25_gram923_rightRows.map Grid.ofRows
private theorem box27686_25_gram923_right_eq : splitChild? row27686Orientation.signs box27686_25_gram922_left 0 0 1 10 (163226658534249) true = box27686_25_gram923_right := by decide +kernel

private theorem box27686_25_gram924_run : box27686_25_gram923_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram923_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram923_left

private def box27686_25_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram923_left 0 0 1 7 (-149178309609010) false).map Grid.toRows)
private def box27686_25_gram924_left : Option (Grid 12) := box27686_25_gram924_leftRows.map Grid.ofRows
private theorem box27686_25_gram924_left_eq : splitChild? row27686Orientation.signs box27686_25_gram923_left 0 0 1 7 (-149178309609010) false = box27686_25_gram924_left := by decide +kernel

private def box27686_25_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram923_left 0 0 1 7 (-149178309609010) true).map Grid.toRows)
private def box27686_25_gram924_right : Option (Grid 12) := box27686_25_gram924_rightRows.map Grid.ofRows
private theorem box27686_25_gram924_right_eq : splitChild? row27686Orientation.signs box27686_25_gram923_left 0 0 1 7 (-149178309609010) true = box27686_25_gram924_right := by decide +kernel

private def box27686_25_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram924_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_25_gram925_run0 : Option (Grid 12) := box27686_25_gram925_run0Rows.map Grid.ofRows
private theorem box27686_25_gram925_run0_eq : (box27686_25_gram924_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_25_gram925_run0 := by decide +kernel

private theorem box27686_25_gram925_run : box27686_25_gram924_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_25_gram925_run0 :=
  box27686_25_gram925_run0_eq

def box27686_25_gram925 : Tree 12 := .close 1 0x3271
private theorem box27686_25_gram925_checked : box27686_25_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram924_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram925_run (by decide +kernel)

private def box27686_25_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram924_right.bind (run row27686Orientation.signs 7 0x4351a97475a154a1a47143719741))).map Grid.toRows)
private def box27686_25_gram926_run0 : Option (Grid 12) := box27686_25_gram926_run0Rows.map Grid.ofRows
private theorem box27686_25_gram926_run0_eq : (box27686_25_gram924_right.bind (run row27686Orientation.signs 7 0x4351a97475a154a1a47143719741)) = box27686_25_gram926_run0 := by decide +kernel

private theorem box27686_25_gram926_run : box27686_25_gram924_right.bind (run row27686Orientation.signs 7 0x4351a97475a154a1a47143719741) = box27686_25_gram926_run0 :=
  box27686_25_gram926_run0_eq

private def box27686_25_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram926_run0 0 0 3 7 (42449423401965) false).map Grid.toRows)
private def box27686_25_gram926_left : Option (Grid 12) := box27686_25_gram926_leftRows.map Grid.ofRows
private theorem box27686_25_gram926_left_eq : splitChild? row27686Orientation.signs box27686_25_gram926_run0 0 0 3 7 (42449423401965) false = box27686_25_gram926_left := by decide +kernel

private def box27686_25_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram926_run0 0 0 3 7 (42449423401965) true).map Grid.toRows)
private def box27686_25_gram926_right : Option (Grid 12) := box27686_25_gram926_rightRows.map Grid.ofRows
private theorem box27686_25_gram926_right_eq : splitChild? row27686Orientation.signs box27686_25_gram926_run0 0 0 3 7 (42449423401965) true = box27686_25_gram926_right := by decide +kernel

private def box27686_25_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram926_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_25_gram927_run0 : Option (Grid 12) := box27686_25_gram927_run0Rows.map Grid.ofRows
private theorem box27686_25_gram927_run0_eq : (box27686_25_gram926_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_25_gram927_run0 := by decide +kernel

private theorem box27686_25_gram927_run : box27686_25_gram926_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_25_gram927_run0 :=
  box27686_25_gram927_run0_eq

private def box27686_25_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram927_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
private def box27686_25_gram927_left : Option (Grid 12) := box27686_25_gram927_leftRows.map Grid.ofRows
private theorem box27686_25_gram927_left_eq : splitChild? row27686Orientation.signs box27686_25_gram927_run0 0 0 1 10 (140544712837054) false = box27686_25_gram927_left := by decide +kernel

private def box27686_25_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram927_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
private def box27686_25_gram927_right : Option (Grid 12) := box27686_25_gram927_rightRows.map Grid.ofRows
private theorem box27686_25_gram927_right_eq : splitChild? row27686Orientation.signs box27686_25_gram927_run0 0 0 1 10 (140544712837054) true = box27686_25_gram927_right := by decide +kernel

private def box27686_25_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram927_left.bind (run row27686Orientation.signs 8 0x403187a34351a34175a154a1a471a051))).map Grid.toRows)
private def box27686_25_gram928_run0 : Option (Grid 12) := box27686_25_gram928_run0Rows.map Grid.ofRows
private theorem box27686_25_gram928_run0_eq : (box27686_25_gram927_left.bind (run row27686Orientation.signs 8 0x403187a34351a34175a154a1a471a051)) = box27686_25_gram928_run0 := by decide +kernel

private theorem box27686_25_gram928_run : box27686_25_gram927_left.bind (run row27686Orientation.signs 8 0x403187a34351a34175a154a1a471a051) = box27686_25_gram928_run0 :=
  box27686_25_gram928_run0_eq

private def box27686_25_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram928_run0 0 0 1 7 (-133520538374435) false).map Grid.toRows)
private def box27686_25_gram928_left : Option (Grid 12) := box27686_25_gram928_leftRows.map Grid.ofRows
private theorem box27686_25_gram928_left_eq : splitChild? row27686Orientation.signs box27686_25_gram928_run0 0 0 1 7 (-133520538374435) false = box27686_25_gram928_left := by decide +kernel

private def box27686_25_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram928_run0 0 0 1 7 (-133520538374435) true).map Grid.toRows)
private def box27686_25_gram928_right : Option (Grid 12) := box27686_25_gram928_rightRows.map Grid.ofRows
private theorem box27686_25_gram928_right_eq : splitChild? row27686Orientation.signs box27686_25_gram928_run0 0 0 1 7 (-133520538374435) true = box27686_25_gram928_right := by decide +kernel

private def box27686_25_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram928_left.bind (run row27686Orientation.signs 32 0x754154314390431040a990a4a9839073a341a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a37580a3a07375a1a4715371437175317031))).map Grid.toRows)
private def box27686_25_gram929_run0 : Option (Grid 12) := box27686_25_gram929_run0Rows.map Grid.ofRows
private theorem box27686_25_gram929_run0_eq : (box27686_25_gram928_left.bind (run row27686Orientation.signs 32 0x754154314390431040a990a4a9839073a341a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a37580a3a07375a1a4715371437175317031)) = box27686_25_gram929_run0 := by decide +kernel

private def box27686_25_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram929_run0.bind (run row27686Orientation.signs 2 0x75415431))).map Grid.toRows)
private def box27686_25_gram929_run32 : Option (Grid 12) := box27686_25_gram929_run32Rows.map Grid.ofRows
private theorem box27686_25_gram929_run32_eq : (box27686_25_gram929_run0.bind (run row27686Orientation.signs 2 0x75415431)) = box27686_25_gram929_run32 := by decide +kernel

private theorem box27686_25_gram929_run : box27686_25_gram928_left.bind (run row27686Orientation.signs 34 0x754154314390431040a990a4a9839073a341a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a37580a3a07375a1a4715371437175317031) = box27686_25_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x754154314390431040a990a4a9839073a341a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a37580a3a07375a1a4715371437175317031 box27686_25_gram929_run0_eq (box27686_25_gram929_run32_eq)

def box27686_25_gram929 : Tree 12 := .close 34 0x754154314390431040a990a4a9839073a341a4909870a9409740a37587a375a380a3a983a07390735371a341403198709740a37580a3a07375a1a4715371437175317031
private theorem box27686_25_gram929_checked : box27686_25_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram928_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram929_run (by decide +kernel)

private def box27686_25_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram928_right.bind (run row27686Orientation.signs 16 0xa98398a3a9409073974087a3a0737051a3415041403175a154a1a47143717031))).map Grid.toRows)
private def box27686_25_gram930_run0 : Option (Grid 12) := box27686_25_gram930_run0Rows.map Grid.ofRows
private theorem box27686_25_gram930_run0_eq : (box27686_25_gram928_right.bind (run row27686Orientation.signs 16 0xa98398a3a9409073974087a3a0737051a3415041403175a154a1a47143717031)) = box27686_25_gram930_run0 := by decide +kernel

private theorem box27686_25_gram930_run : box27686_25_gram928_right.bind (run row27686Orientation.signs 16 0xa98398a3a9409073974087a3a0737051a3415041403175a154a1a47143717031) = box27686_25_gram930_run0 :=
  box27686_25_gram930_run0_eq

private def box27686_25_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram930_run0 0 0 3 7 (31066916548812) false).map Grid.toRows)
private def box27686_25_gram930_left : Option (Grid 12) := box27686_25_gram930_leftRows.map Grid.ofRows
private theorem box27686_25_gram930_left_eq : splitChild? row27686Orientation.signs box27686_25_gram930_run0 0 0 3 7 (31066916548812) false = box27686_25_gram930_left := by decide +kernel

private def box27686_25_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram930_run0 0 0 3 7 (31066916548812) true).map Grid.toRows)
private def box27686_25_gram930_right : Option (Grid 12) := box27686_25_gram930_rightRows.map Grid.ofRows
private theorem box27686_25_gram930_right_eq : splitChild? row27686Orientation.signs box27686_25_gram930_run0 0 0 3 7 (31066916548812) true = box27686_25_gram930_right := by decide +kernel

private def box27686_25_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram930_left.bind (run row27686Orientation.signs 20 0xa094a983a34198a0a490a983a07390738073a34140319840974084a787a387938493807343717031))).map Grid.toRows)
private def box27686_25_gram931_run0 : Option (Grid 12) := box27686_25_gram931_run0Rows.map Grid.ofRows
private theorem box27686_25_gram931_run0_eq : (box27686_25_gram930_left.bind (run row27686Orientation.signs 20 0xa094a983a34198a0a490a983a07390738073a34140319840974084a787a387938493807343717031)) = box27686_25_gram931_run0 := by decide +kernel

private theorem box27686_25_gram931_run : box27686_25_gram930_left.bind (run row27686Orientation.signs 20 0xa094a983a34198a0a490a983a07390738073a34140319840974084a787a387938493807343717031) = box27686_25_gram931_run0 :=
  box27686_25_gram931_run0_eq

def box27686_25_gram931 : Tree 12 := .close 20 0xa094a983a34198a0a490a983a07390738073a34140319840974084a787a387938493807343717031
private theorem box27686_25_gram931_checked : box27686_25_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram930_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram931_run (by decide +kernel)

private def box27686_25_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram930_right.bind (run row27686Orientation.signs 19 0xa094a983a341a490a983a341a490a983a0739073a341403198a0987097409073807343717031))).map Grid.toRows)
private def box27686_25_gram932_run0 : Option (Grid 12) := box27686_25_gram932_run0Rows.map Grid.ofRows
private theorem box27686_25_gram932_run0_eq : (box27686_25_gram930_right.bind (run row27686Orientation.signs 19 0xa094a983a341a490a983a341a490a983a0739073a341403198a0987097409073807343717031)) = box27686_25_gram932_run0 := by decide +kernel

private theorem box27686_25_gram932_run : box27686_25_gram930_right.bind (run row27686Orientation.signs 19 0xa094a983a341a490a983a341a490a983a0739073a341403198a0987097409073807343717031) = box27686_25_gram932_run0 :=
  box27686_25_gram932_run0_eq

def box27686_25_gram932 : Tree 12 := .close 19 0xa094a983a341a490a983a341a490a983a0739073a341403198a0987097409073807343717031
private theorem box27686_25_gram932_checked : box27686_25_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram930_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram932_run (by decide +kernel)

def box27686_25_gram930 : Tree 12 := .split 16 0xa98398a3a9409073974087a3a0737051a3415041403175a154a1a47143717031 3 7 (31066916548812) box27686_25_gram931 box27686_25_gram932
private theorem box27686_25_gram930_checked : box27686_25_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram928_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram930_run box27686_25_gram930_left_eq box27686_25_gram930_right_eq box27686_25_gram931_checked box27686_25_gram932_checked

def box27686_25_gram928 : Tree 12 := .split 8 0x403187a34351a34175a154a1a471a051 1 7 (-133520538374435) box27686_25_gram929 box27686_25_gram930
private theorem box27686_25_gram928_checked : box27686_25_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram927_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram928_run box27686_25_gram928_left_eq box27686_25_gram928_right_eq box27686_25_gram929_checked box27686_25_gram930_checked

private theorem box27686_25_gram933_run : box27686_25_gram927_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram927_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram927_right

private def box27686_25_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram927_right 0 0 1 7 (-133520538374435) false).map Grid.toRows)
private def box27686_25_gram933_left : Option (Grid 12) := box27686_25_gram933_leftRows.map Grid.ofRows
private theorem box27686_25_gram933_left_eq : splitChild? row27686Orientation.signs box27686_25_gram927_right 0 0 1 7 (-133520538374435) false = box27686_25_gram933_left := by decide +kernel

private def box27686_25_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram927_right 0 0 1 7 (-133520538374435) true).map Grid.toRows)
private def box27686_25_gram933_right : Option (Grid 12) := box27686_25_gram933_rightRows.map Grid.ofRows
private theorem box27686_25_gram933_right_eq : splitChild? row27686Orientation.signs box27686_25_gram927_right 0 0 1 7 (-133520538374435) true = box27686_25_gram933_right := by decide +kernel

private def box27686_25_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram933_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_25_gram934_run0 : Option (Grid 12) := box27686_25_gram934_run0Rows.map Grid.ofRows
private theorem box27686_25_gram934_run0_eq : (box27686_25_gram933_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_25_gram934_run0 := by decide +kernel

private theorem box27686_25_gram934_run : box27686_25_gram933_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_25_gram934_run0 :=
  box27686_25_gram934_run0_eq

def box27686_25_gram934 : Tree 12 := .close 2 0x71a57531
private theorem box27686_25_gram934_checked : box27686_25_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram933_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram934_run (by decide +kernel)

private def box27686_25_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram933_right.bind (run row27686Orientation.signs 32 0x87939840974084a7879384934031984084a78793849343514031974098a390735471435170515031a940974087a375a380a3a073547153717051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_25_gram935_run0 : Option (Grid 12) := box27686_25_gram935_run0Rows.map Grid.ofRows
private theorem box27686_25_gram935_run0_eq : (box27686_25_gram933_right.bind (run row27686Orientation.signs 32 0x87939840974084a7879384934031984084a78793849343514031974098a390735471435170515031a940974087a375a380a3a073547153717051a3414031507375a1a47143717031)) = box27686_25_gram935_run0 := by decide +kernel

private def box27686_25_gram935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram935_run0.bind (run row27686Orientation.signs 4 0x87939840974084a7))).map Grid.toRows)
private def box27686_25_gram935_run32 : Option (Grid 12) := box27686_25_gram935_run32Rows.map Grid.ofRows
private theorem box27686_25_gram935_run32_eq : (box27686_25_gram935_run0.bind (run row27686Orientation.signs 4 0x87939840974084a7)) = box27686_25_gram935_run32 := by decide +kernel

private theorem box27686_25_gram935_run : box27686_25_gram933_right.bind (run row27686Orientation.signs 36 0x87939840974084a7879384934031984084a78793849343514031974098a390735471435170515031a940974087a375a380a3a073547153717051a3414031507375a1a47143717031) = box27686_25_gram935_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x87939840974084a7879384934031984084a78793849343514031974098a390735471435170515031a940974087a375a380a3a073547153717051a3414031507375a1a47143717031 box27686_25_gram935_run0_eq (box27686_25_gram935_run32_eq)

private def box27686_25_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram935_run32 0 0 3 7 (31066916548812) false).map Grid.toRows)
private def box27686_25_gram935_left : Option (Grid 12) := box27686_25_gram935_leftRows.map Grid.ofRows
private theorem box27686_25_gram935_left_eq : splitChild? row27686Orientation.signs box27686_25_gram935_run32 0 0 3 7 (31066916548812) false = box27686_25_gram935_left := by decide +kernel

private def box27686_25_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram935_run32 0 0 3 7 (31066916548812) true).map Grid.toRows)
private def box27686_25_gram935_right : Option (Grid 12) := box27686_25_gram935_rightRows.map Grid.ofRows
private theorem box27686_25_gram935_right_eq : splitChild? row27686Orientation.signs box27686_25_gram935_run32 0 0 3 7 (31066916548812) true = box27686_25_gram935_right := by decide +kernel

private def box27686_25_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram935_left.bind (run row27686Orientation.signs 8 0x9873917390734031974087a343717031))).map Grid.toRows)
private def box27686_25_gram936_run0 : Option (Grid 12) := box27686_25_gram936_run0Rows.map Grid.ofRows
private theorem box27686_25_gram936_run0_eq : (box27686_25_gram935_left.bind (run row27686Orientation.signs 8 0x9873917390734031974087a343717031)) = box27686_25_gram936_run0 := by decide +kernel

private theorem box27686_25_gram936_run : box27686_25_gram935_left.bind (run row27686Orientation.signs 8 0x9873917390734031974087a343717031) = box27686_25_gram936_run0 :=
  box27686_25_gram936_run0_eq

private def box27686_25_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram936_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram936_left : Option (Grid 12) := box27686_25_gram936_leftRows.map Grid.ofRows
private theorem box27686_25_gram936_left_eq : splitChild? row27686Orientation.signs box27686_25_gram936_run0 0 0 1 10 (151885685685651) false = box27686_25_gram936_left := by decide +kernel

private def box27686_25_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram936_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram936_right : Option (Grid 12) := box27686_25_gram936_rightRows.map Grid.ofRows
private theorem box27686_25_gram936_right_eq : splitChild? row27686Orientation.signs box27686_25_gram936_run0 0 0 1 10 (151885685685651) true = box27686_25_gram936_right := by decide +kernel

private def box27686_25_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram936_left.bind (run row27686Orientation.signs 18 0xa09490a3a983a341a490a940a983a073a341a490a983a341a490a983a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram937_run0 : Option (Grid 12) := box27686_25_gram937_run0Rows.map Grid.ofRows
private theorem box27686_25_gram937_run0_eq : (box27686_25_gram936_left.bind (run row27686Orientation.signs 18 0xa09490a3a983a341a490a940a983a073a341a490a983a341a490a983a073a471a051a341)) = box27686_25_gram937_run0 := by decide +kernel

private theorem box27686_25_gram937_run : box27686_25_gram936_left.bind (run row27686Orientation.signs 18 0xa09490a3a983a341a490a940a983a073a341a490a983a341a490a983a073a471a051a341) = box27686_25_gram937_run0 :=
  box27686_25_gram937_run0_eq

def box27686_25_gram937 : Tree 12 := .close 18 0xa09490a3a983a341a490a940a983a073a341a490a983a341a490a983a073a471a051a341
private theorem box27686_25_gram937_checked : box27686_25_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram936_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram937_run (by decide +kernel)

private def box27686_25_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram936_right.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5a675b26587938193ba739873b573a273527321739073a65363525371403132a097406320b7a8b398437575a38793ba83b7839873a2735273907354715371605154315031403132a09740b398437587a375a370a387939873a273a073907354715371a341403132a0974061a5437587a375a370a3a273a07354a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram938_run0 : Option (Grid 12) := box27686_25_gram938_run0Rows.map Grid.ofRows
private theorem box27686_25_gram938_run0_eq : (box27686_25_gram936_right.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5a675b26587938193ba739873b573a273527321739073a65363525371403132a097406320b7a8b398437575a38793ba83b7839873a2735273907354715371605154315031403132a09740b398437587a375a370a387939873a273a073907354715371a341403132a0974061a5437587a375a370a3a273a07354a1a471a051a341)) = box27686_25_gram938_run0 := by decide +kernel

private def box27686_25_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram938_run0.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5a675b26587938193ba739873b573a273527321739073a65363525371403132a097406320b7a8b398437575a38793ba83b7839873a27352739073547153716051))).map Grid.toRows)
private def box27686_25_gram938_run32 : Option (Grid 12) := box27686_25_gram938_run32Rows.map Grid.ofRows
private theorem box27686_25_gram938_run32_eq : (box27686_25_gram938_run0.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5a675b26587938193ba739873b573a273527321739073a65363525371403132a097406320b7a8b398437575a38793ba83b7839873a27352739073547153716051)) = box27686_25_gram938_run32 := by decide +kernel

private def box27686_25_gram938_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram938_run32.bind (run row27686Orientation.signs 28 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5))).map Grid.toRows)
private def box27686_25_gram938_run64 : Option (Grid 12) := box27686_25_gram938_run64Rows.map Grid.ofRows
private theorem box27686_25_gram938_run64_eq : (box27686_25_gram938_run32.bind (run row27686Orientation.signs 28 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5)) = box27686_25_gram938_run64 := by decide +kernel

private theorem box27686_25_gram938_run : box27686_25_gram936_right.bind (run row27686Orientation.signs 92 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5a675b26587938193ba739873b573a273527321739073a65363525371403132a097406320b7a8b398437575a38793ba83b7839873a2735273907354715371605154315031403132a09740b398437587a375a370a387939873a273a073907354715371a341403132a0974061a5437587a375a370a3a273a07354a1a471a051a341) = box27686_25_gram938_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5a675b26587938193ba739873b573a273527321739073a65363525371403132a097406320b7a8b398437575a38793ba83b7839873a2735273907354715371605154315031403132a09740b398437587a375a370a387939873a273a073907354715371a341403132a0974061a5437587a375a370a3a273a07354a1a471a051a341 box27686_25_gram938_run0_eq (run_from_eq row27686Orientation.signs 32 28 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5a675b26587938193ba739873b573a273527321739073a65363525371403132a097406320b7a8b398437575a38793ba83b7839873a27352739073547153716051 box27686_25_gram938_run32_eq (box27686_25_gram938_run64_eq))

def box27686_25_gram938 : Tree 12 := .close 92 0xb753b732b26132a0b3a9a9b8b7a8b19861a5b175b7a375a39873b573a2732173b732ba81b781a62132a0a9409740b7a8b398b198b1a561a5a675b26587938193ba739873b573a273527321739073a65363525371403132a097406320b7a8b398437575a38793ba83b7839873a2735273907354715371605154315031403132a09740b398437587a375a370a387939873a273a073907354715371a341403132a0974061a5437587a375a370a3a273a07354a1a471a051a341
private theorem box27686_25_gram938_checked : box27686_25_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram936_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram938_run (by decide +kernel)

def box27686_25_gram936 : Tree 12 := .split 8 0x9873917390734031974087a343717031 1 10 (151885685685651) box27686_25_gram937 box27686_25_gram938
private theorem box27686_25_gram936_checked : box27686_25_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram935_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram936_run box27686_25_gram936_left_eq box27686_25_gram936_right_eq box27686_25_gram937_checked box27686_25_gram938_checked

private def box27686_25_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram935_right.bind (run row27686Orientation.signs 9 0x753173a871a5a37575a38793987353717531))).map Grid.toRows)
private def box27686_25_gram939_run0 : Option (Grid 12) := box27686_25_gram939_run0Rows.map Grid.ofRows
private theorem box27686_25_gram939_run0_eq : (box27686_25_gram935_right.bind (run row27686Orientation.signs 9 0x753173a871a5a37575a38793987353717531)) = box27686_25_gram939_run0 := by decide +kernel

private theorem box27686_25_gram939_run : box27686_25_gram935_right.bind (run row27686Orientation.signs 9 0x753173a871a5a37575a38793987353717531) = box27686_25_gram939_run0 :=
  box27686_25_gram939_run0_eq

def box27686_25_gram939 : Tree 12 := .close 9 0x753173a871a5a37575a38793987353717531
private theorem box27686_25_gram939_checked : box27686_25_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram935_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram939_run (by decide +kernel)

def box27686_25_gram935 : Tree 12 := .split 36 0x87939840974084a7879384934031984084a78793849343514031974098a390735471435170515031a940974087a375a380a3a073547153717051a3414031507375a1a47143717031 3 7 (31066916548812) box27686_25_gram936 box27686_25_gram939
private theorem box27686_25_gram935_checked : box27686_25_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram933_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram935_run box27686_25_gram935_left_eq box27686_25_gram935_right_eq box27686_25_gram936_checked box27686_25_gram939_checked

def box27686_25_gram933 : Tree 12 := .split 0 0x0 1 7 (-133520538374435) box27686_25_gram934 box27686_25_gram935
private theorem box27686_25_gram933_checked : box27686_25_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram927_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram933_run box27686_25_gram933_left_eq box27686_25_gram933_right_eq box27686_25_gram934_checked box27686_25_gram935_checked

def box27686_25_gram927 : Tree 12 := .split 2 0x50737031 1 10 (140544712837054) box27686_25_gram928 box27686_25_gram933
private theorem box27686_25_gram927_checked : box27686_25_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram926_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram927_run box27686_25_gram927_left_eq box27686_25_gram927_right_eq box27686_25_gram928_checked box27686_25_gram933_checked

private def box27686_25_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram926_right.bind (run row27686Orientation.signs 15 0xa751753171a5713232717531321071a57531213071a5753171a532717531))).map Grid.toRows)
private def box27686_25_gram940_run0 : Option (Grid 12) := box27686_25_gram940_run0Rows.map Grid.ofRows
private theorem box27686_25_gram940_run0_eq : (box27686_25_gram926_right.bind (run row27686Orientation.signs 15 0xa751753171a5713232717531321071a57531213071a5753171a532717531)) = box27686_25_gram940_run0 := by decide +kernel

private theorem box27686_25_gram940_run : box27686_25_gram926_right.bind (run row27686Orientation.signs 15 0xa751753171a5713232717531321071a57531213071a5753171a532717531) = box27686_25_gram940_run0 :=
  box27686_25_gram940_run0_eq

def box27686_25_gram940 : Tree 12 := .close 15 0xa751753171a5713232717531321071a57531213071a5753171a532717531
private theorem box27686_25_gram940_checked : box27686_25_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram926_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram940_run (by decide +kernel)

def box27686_25_gram926 : Tree 12 := .split 7 0x4351a97475a154a1a47143719741 3 7 (42449423401965) box27686_25_gram927 box27686_25_gram940
private theorem box27686_25_gram926_checked : box27686_25_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram924_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram926_run box27686_25_gram926_left_eq box27686_25_gram926_right_eq box27686_25_gram927_checked box27686_25_gram940_checked

def box27686_25_gram924 : Tree 12 := .split 0 0x0 1 7 (-149178309609010) box27686_25_gram925 box27686_25_gram926
private theorem box27686_25_gram924_checked : box27686_25_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram923_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram924_run box27686_25_gram924_left_eq box27686_25_gram924_right_eq box27686_25_gram925_checked box27686_25_gram926_checked

private def box27686_25_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram923_right.bind (run row27686Orientation.signs 32 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a35171535371735175a37153735175a3a351))).map Grid.toRows)
private def box27686_25_gram941_run0 : Option (Grid 12) := box27686_25_gram941_run0Rows.map Grid.ofRows
private theorem box27686_25_gram941_run0_eq : (box27686_25_gram923_right.bind (run row27686Orientation.signs 32 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a35171535371735175a37153735175a3a351)) = box27686_25_gram941_run0 := by decide +kernel

private def box27686_25_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram941_run0.bind (run row27686Orientation.signs 5 0xa5735371a35173517531))).map Grid.toRows)
private def box27686_25_gram941_run32 : Option (Grid 12) := box27686_25_gram941_run32Rows.map Grid.ofRows
private theorem box27686_25_gram941_run32_eq : (box27686_25_gram941_run0.bind (run row27686Orientation.signs 5 0xa5735371a35173517531)) = box27686_25_gram941_run32 := by decide +kernel

private theorem box27686_25_gram941_run : box27686_25_gram923_right.bind (run row27686Orientation.signs 37 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a35171535371735175a37153735175a3a351) = box27686_25_gram941_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a35171535371735175a37153735175a3a351 box27686_25_gram941_run0_eq (box27686_25_gram941_run32_eq)

def box27686_25_gram941 : Tree 12 := .close 37 0xa5735371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a35171535371735175a37153735175a3a351
private theorem box27686_25_gram941_checked : box27686_25_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram923_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram941_run (by decide +kernel)

def box27686_25_gram923 : Tree 12 := .split 0 0x0 1 10 (163226658534249) box27686_25_gram924 box27686_25_gram941
private theorem box27686_25_gram923_checked : box27686_25_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram922_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram923_run box27686_25_gram923_left_eq box27686_25_gram923_right_eq box27686_25_gram924_checked box27686_25_gram941_checked

private def box27686_25_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram922_right.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_25_gram942_run0 : Option (Grid 12) := box27686_25_gram942_run0Rows.map Grid.ofRows
private theorem box27686_25_gram942_run0_eq : (box27686_25_gram922_right.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_25_gram942_run0 := by decide +kernel

private theorem box27686_25_gram942_run : box27686_25_gram922_right.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_25_gram942_run0 :=
  box27686_25_gram942_run0_eq

def box27686_25_gram942 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_25_gram942_checked : box27686_25_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram922_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram942_run (by decide +kernel)

def box27686_25_gram922 : Tree 12 := .split 0 0x0 3 7 (65214437108272) box27686_25_gram923 box27686_25_gram942
private theorem box27686_25_gram922_checked : box27686_25_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram890_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram922_run box27686_25_gram922_left_eq box27686_25_gram922_right_eq box27686_25_gram923_checked box27686_25_gram942_checked

def box27686_25_gram890 : Tree 12 := .split 9 0x321021303210213032109174217332717531 1 10 (117862767139859) box27686_25_gram891 box27686_25_gram922
theorem box27686_25_gram890_checked : box27686_25_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram889_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram890_run box27686_25_gram890_left_eq box27686_25_gram890_right_eq box27686_25_gram891_checked box27686_25_gram922_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
