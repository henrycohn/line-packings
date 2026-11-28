module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_7_gram156_run : box12133_7_gram76_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram76_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram76_right

private def box12133_7_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram76_right 0 0 1 8 (161441581636485) false).map Grid.toRows)
private def box12133_7_gram156_left : Option (Grid 12) := box12133_7_gram156_leftRows.map Grid.ofRows
private theorem box12133_7_gram156_left_eq : splitChild? row12133Orientation.signs box12133_7_gram76_right 0 0 1 8 (161441581636485) false = box12133_7_gram156_left := by decide +kernel

private def box12133_7_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram76_right 0 0 1 8 (161441581636485) true).map Grid.toRows)
private def box12133_7_gram156_right : Option (Grid 12) := box12133_7_gram156_rightRows.map Grid.ofRows
private theorem box12133_7_gram156_right_eq : splitChild? row12133Orientation.signs box12133_7_gram76_right 0 0 1 8 (161441581636485) true = box12133_7_gram156_right := by decide +kernel

private theorem box12133_7_gram157_run : box12133_7_gram156_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram156_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram156_left

private def box12133_7_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram156_left 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram157_left : Option (Grid 12) := box12133_7_gram157_leftRows.map Grid.ofRows
private theorem box12133_7_gram157_left_eq : splitChild? row12133Orientation.signs box12133_7_gram156_left 0 0 4 8 (59749611115153) false = box12133_7_gram157_left := by decide +kernel

private def box12133_7_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram156_left 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram157_right : Option (Grid 12) := box12133_7_gram157_rightRows.map Grid.ofRows
private theorem box12133_7_gram157_right_eq : splitChild? row12133Orientation.signs box12133_7_gram156_left 0 0 4 8 (59749611115153) true = box12133_7_gram157_right := by decide +kernel

private def box12133_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram157_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_7_gram158_run0 : Option (Grid 12) := box12133_7_gram158_run0Rows.map Grid.ofRows
private theorem box12133_7_gram158_run0_eq : (box12133_7_gram157_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_7_gram158_run0 := by decide +kernel

private theorem box12133_7_gram158_run : box12133_7_gram157_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_7_gram158_run0 :=
  box12133_7_gram158_run0_eq

private def box12133_7_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram158_run0 0 0 1 10 (90745389818228) false).map Grid.toRows)
private def box12133_7_gram158_left : Option (Grid 12) := box12133_7_gram158_leftRows.map Grid.ofRows
private theorem box12133_7_gram158_left_eq : splitChild? row12133Orientation.signs box12133_7_gram158_run0 0 0 1 10 (90745389818228) false = box12133_7_gram158_left := by decide +kernel

private def box12133_7_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram158_run0 0 0 1 10 (90745389818228) true).map Grid.toRows)
private def box12133_7_gram158_right : Option (Grid 12) := box12133_7_gram158_rightRows.map Grid.ofRows
private theorem box12133_7_gram158_right_eq : splitChild? row12133Orientation.signs box12133_7_gram158_run0 0 0 1 10 (90745389818228) true = box12133_7_gram158_right := by decide +kernel

private theorem box12133_7_gram159_run : box12133_7_gram158_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram158_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram158_left

private def box12133_7_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram158_left 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram159_left : Option (Grid 12) := box12133_7_gram159_leftRows.map Grid.ofRows
private theorem box12133_7_gram159_left_eq : splitChild? row12133Orientation.signs box12133_7_gram158_left 0 0 1 8 (138790687257739) false = box12133_7_gram159_left := by decide +kernel

private def box12133_7_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram158_left 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram159_right : Option (Grid 12) := box12133_7_gram159_rightRows.map Grid.ofRows
private theorem box12133_7_gram159_right_eq : splitChild? row12133Orientation.signs box12133_7_gram158_left 0 0 1 8 (138790687257739) true = box12133_7_gram159_right := by decide +kernel

private def box12133_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram159_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_7_gram160_run0 : Option (Grid 12) := box12133_7_gram160_run0Rows.map Grid.ofRows
private theorem box12133_7_gram160_run0_eq : (box12133_7_gram159_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031)) = box12133_7_gram160_run0 := by decide +kernel

private theorem box12133_7_gram160_run : box12133_7_gram159_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031) = box12133_7_gram160_run0 :=
  box12133_7_gram160_run0_eq

private def box12133_7_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram160_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram160_left : Option (Grid 12) := box12133_7_gram160_leftRows.map Grid.ofRows
private theorem box12133_7_gram160_left_eq : splitChild? row12133Orientation.signs box12133_7_gram160_run0 0 0 4 8 (40448106293966) false = box12133_7_gram160_left := by decide +kernel

private def box12133_7_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram160_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram160_right : Option (Grid 12) := box12133_7_gram160_rightRows.map Grid.ofRows
private theorem box12133_7_gram160_right_eq : splitChild? row12133Orientation.signs box12133_7_gram160_run0 0 0 4 8 (40448106293966) true = box12133_7_gram160_right := by decide +kernel

private def box12133_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram160_left.bind (run row12133Orientation.signs 17 0x51a951a454b8b398ba85a941b58051b8b498b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_7_gram161_run0 : Option (Grid 12) := box12133_7_gram161_run0Rows.map Grid.ofRows
private theorem box12133_7_gram161_run0_eq : (box12133_7_gram160_left.bind (run row12133Orientation.signs 17 0x51a951a454b8b398ba85a941b58051b8b498b198b09893849184908443814081a841)) = box12133_7_gram161_run0 := by decide +kernel

private theorem box12133_7_gram161_run : box12133_7_gram160_left.bind (run row12133Orientation.signs 17 0x51a951a454b8b398ba85a941b58051b8b498b198b09893849184908443814081a841) = box12133_7_gram161_run0 :=
  box12133_7_gram161_run0_eq

private def box12133_7_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram161_run0 0 0 1 10 (79145591760653) false).map Grid.toRows)
private def box12133_7_gram161_left : Option (Grid 12) := box12133_7_gram161_leftRows.map Grid.ofRows
private theorem box12133_7_gram161_left_eq : splitChild? row12133Orientation.signs box12133_7_gram161_run0 0 0 1 10 (79145591760653) false = box12133_7_gram161_left := by decide +kernel

private def box12133_7_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram161_run0 0 0 1 10 (79145591760653) true).map Grid.toRows)
private def box12133_7_gram161_right : Option (Grid 12) := box12133_7_gram161_rightRows.map Grid.ofRows
private theorem box12133_7_gram161_right_eq : splitChild? row12133Orientation.signs box12133_7_gram161_run0 0 0 1 10 (79145591760653) true = box12133_7_gram161_right := by decide +kernel

private def box12133_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram161_left.bind (run row12133Orientation.signs 14 0x3240421042a554b8b5a1ba85b5a1ba85b5a151a9ba81a941a841a041))).map Grid.toRows)
private def box12133_7_gram162_run0 : Option (Grid 12) := box12133_7_gram162_run0Rows.map Grid.ofRows
private theorem box12133_7_gram162_run0_eq : (box12133_7_gram161_left.bind (run row12133Orientation.signs 14 0x3240421042a554b8b5a1ba85b5a1ba85b5a151a9ba81a941a841a041)) = box12133_7_gram162_run0 := by decide +kernel

private theorem box12133_7_gram162_run : box12133_7_gram161_left.bind (run row12133Orientation.signs 14 0x3240421042a554b8b5a1ba85b5a1ba85b5a151a9ba81a941a841a041) = box12133_7_gram162_run0 :=
  box12133_7_gram162_run0_eq

private def box12133_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram162_run0 0 0 1 8 (127465240068366) false).map Grid.toRows)
private def box12133_7_gram162_left : Option (Grid 12) := box12133_7_gram162_leftRows.map Grid.ofRows
private theorem box12133_7_gram162_left_eq : splitChild? row12133Orientation.signs box12133_7_gram162_run0 0 0 1 8 (127465240068366) false = box12133_7_gram162_left := by decide +kernel

private def box12133_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram162_run0 0 0 1 8 (127465240068366) true).map Grid.toRows)
private def box12133_7_gram162_right : Option (Grid 12) := box12133_7_gram162_rightRows.map Grid.ofRows
private theorem box12133_7_gram162_right_eq : splitChild? row12133Orientation.signs box12133_7_gram162_run0 0 0 1 8 (127465240068366) true = box12133_7_gram162_right := by decide +kernel

private def box12133_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram162_left.bind (run row12133Orientation.signs 23 0xb052b5a1b2a1ba81a2512130321021ba50a951b8b198b098ba859084b5a1ba81a08190814081a251a84180312130))).map Grid.toRows)
private def box12133_7_gram163_run0 : Option (Grid 12) := box12133_7_gram163_run0Rows.map Grid.ofRows
private theorem box12133_7_gram163_run0_eq : (box12133_7_gram162_left.bind (run row12133Orientation.signs 23 0xb052b5a1b2a1ba81a2512130321021ba50a951b8b198b098ba859084b5a1ba81a08190814081a251a84180312130)) = box12133_7_gram163_run0 := by decide +kernel

private theorem box12133_7_gram163_run : box12133_7_gram162_left.bind (run row12133Orientation.signs 23 0xb052b5a1b2a1ba81a2512130321021ba50a951b8b198b098ba859084b5a1ba81a08190814081a251a84180312130) = box12133_7_gram163_run0 :=
  box12133_7_gram163_run0_eq

def box12133_7_gram163 : Tree 12 := .close 23 0xb052b5a1b2a1ba81a2512130321021ba50a951b8b198b098ba859084b5a1ba81a08190814081a251a84180312130
private theorem box12133_7_gram163_checked : box12133_7_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram162_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram163_run (by decide +kernel)

private def box12133_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram162_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a25151b8b198b0985098ba85a0819081a84180312130))).map Grid.toRows)
private def box12133_7_gram164_run0 : Option (Grid 12) := box12133_7_gram164_run0Rows.map Grid.ofRows
private theorem box12133_7_gram164_run0_eq : (box12133_7_gram162_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a25151b8b198b0985098ba85a0819081a84180312130)) = box12133_7_gram164_run0 := by decide +kernel

private theorem box12133_7_gram164_run : box12133_7_gram162_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a25151b8b198b0985098ba85a0819081a84180312130) = box12133_7_gram164_run0 :=
  box12133_7_gram164_run0_eq

def box12133_7_gram164 : Tree 12 := .close 16 0xb052b5a1b2a150a1ba81a25151b8b198b0985098ba85a0819081a84180312130
private theorem box12133_7_gram164_checked : box12133_7_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram162_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram164_run (by decide +kernel)

def box12133_7_gram162 : Tree 12 := .split 14 0x3240421042a554b8b5a1ba85b5a1ba85b5a151a9ba81a941a841a041 1 8 (127465240068366) box12133_7_gram163 box12133_7_gram164
private theorem box12133_7_gram162_checked : box12133_7_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram161_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram162_run box12133_7_gram162_left_eq box12133_7_gram162_right_eq box12133_7_gram163_checked box12133_7_gram164_checked

private def box12133_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram161_right.bind (run row12133Orientation.signs 32 0x32b1b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142512130321021ba50a990b8ba85a28551a48243b052b5a154a1b2a1a25142513240213054b842a5ba8551a4b5a154a1324054b842a5ba8551a4b5a1425150a954b8a095ba85b5a154a151a950a9ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_7_gram165_run0 : Option (Grid 12) := box12133_7_gram165_run0Rows.map Grid.ofRows
private theorem box12133_7_gram165_run0_eq : (box12133_7_gram161_right.bind (run row12133Orientation.signs 32 0x32b1b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142512130321021ba50a990b8ba85a28551a48243b052b5a154a1b2a1a25142513240213054b842a5ba8551a4b5a154a1324054b842a5ba8551a4b5a1425150a954b8a095ba85b5a154a151a950a9ba85b5a1ba81a941a841a041)) = box12133_7_gram165_run0 := by decide +kernel

private def box12133_7_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram165_run0.bind (run row12133Orientation.signs 27 0x32b1b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142512130321021ba50a990b8ba85a28551a48243b052b5a154a1))).map Grid.toRows)
private def box12133_7_gram165_run32 : Option (Grid 12) := box12133_7_gram165_run32Rows.map Grid.ofRows
private theorem box12133_7_gram165_run32_eq : (box12133_7_gram165_run0.bind (run row12133Orientation.signs 27 0x32b1b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142512130321021ba50a990b8ba85a28551a48243b052b5a154a1)) = box12133_7_gram165_run32 := by decide +kernel

private theorem box12133_7_gram165_run : box12133_7_gram161_right.bind (run row12133Orientation.signs 59 0x32b1b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142512130321021ba50a990b8ba85a28551a48243b052b5a154a1b2a1a25142513240213054b842a5ba8551a4b5a154a1324054b842a5ba8551a4b5a1425150a954b8a095ba85b5a154a151a950a9ba85b5a1ba81a941a841a041) = box12133_7_gram165_run32 :=
  run_from_eq row12133Orientation.signs 32 27 0x32b1b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142512130321021ba50a990b8ba85a28551a48243b052b5a154a1b2a1a25142513240213054b842a5ba8551a4b5a154a1324054b842a5ba8551a4b5a1425150a954b8a095ba85b5a154a151a950a9ba85b5a1ba81a941a841a041 box12133_7_gram165_run0_eq (box12133_7_gram165_run32_eq)

def box12133_7_gram165 : Tree 12 := .close 59 0x32b1b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142512130321021ba50a990b8ba85a28551a48243b052b5a154a1b2a1a25142513240213054b842a5ba8551a4b5a154a1324054b842a5ba8551a4b5a1425150a954b8a095ba85b5a154a151a950a9ba85b5a1ba81a941a841a041
private theorem box12133_7_gram165_checked : box12133_7_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram161_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram165_run (by decide +kernel)

def box12133_7_gram161 : Tree 12 := .split 17 0x51a951a454b8b398ba85a941b58051b8b498b198b09893849184908443814081a841 1 10 (79145591760653) box12133_7_gram162 box12133_7_gram165
private theorem box12133_7_gram161_checked : box12133_7_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram160_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram161_run box12133_7_gram161_left_eq box12133_7_gram161_right_eq box12133_7_gram162_checked box12133_7_gram165_checked

private def box12133_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram160_right.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4b184518354b8b49853989384ba81a841))).map Grid.toRows)
private def box12133_7_gram166_run0 : Option (Grid 12) := box12133_7_gram166_run0Rows.map Grid.ofRows
private theorem box12133_7_gram166_run0_eq : (box12133_7_gram160_right.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4b184518354b8b49853989384ba81a841)) = box12133_7_gram166_run0 := by decide +kernel

private theorem box12133_7_gram166_run : box12133_7_gram160_right.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4b184518354b8b49853989384ba81a841) = box12133_7_gram166_run0 :=
  box12133_7_gram166_run0_eq

def box12133_7_gram166 : Tree 12 := .close 15 0x108551a454b8b5a1ba41ba8551a4b184518354b8b49853989384ba81a841
private theorem box12133_7_gram166_checked : box12133_7_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram160_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram166_run (by decide +kernel)

def box12133_7_gram160 : Tree 12 := .split 10 0xb580b098509890819031b1989384938143818031 4 8 (40448106293966) box12133_7_gram161 box12133_7_gram166
private theorem box12133_7_gram160_checked : box12133_7_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram159_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram160_run box12133_7_gram160_left_eq box12133_7_gram160_right_eq box12133_7_gram161_checked box12133_7_gram166_checked

private def box12133_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram159_right.bind (run row12133Orientation.signs 8 0xb580b0319031b1989384938143818031))).map Grid.toRows)
private def box12133_7_gram167_run0 : Option (Grid 12) := box12133_7_gram167_run0Rows.map Grid.ofRows
private theorem box12133_7_gram167_run0_eq : (box12133_7_gram159_right.bind (run row12133Orientation.signs 8 0xb580b0319031b1989384938143818031)) = box12133_7_gram167_run0 := by decide +kernel

private theorem box12133_7_gram167_run : box12133_7_gram159_right.bind (run row12133Orientation.signs 8 0xb580b0319031b1989384938143818031) = box12133_7_gram167_run0 :=
  box12133_7_gram167_run0_eq

private def box12133_7_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram167_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram167_left : Option (Grid 12) := box12133_7_gram167_leftRows.map Grid.ofRows
private theorem box12133_7_gram167_left_eq : splitChild? row12133Orientation.signs box12133_7_gram167_run0 0 0 4 8 (40448106293966) false = box12133_7_gram167_left := by decide +kernel

private def box12133_7_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram167_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram167_right : Option (Grid 12) := box12133_7_gram167_rightRows.map Grid.ofRows
private theorem box12133_7_gram167_right_eq : splitChild? row12133Orientation.signs box12133_7_gram167_run0 0 0 4 8 (40448106293966) true = box12133_7_gram167_right := by decide +kernel

private def box12133_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram167_left.bind (run row12133Orientation.signs 32 0xb052b2a1a251b0312130321021ba50a990b8a095ba85b584b05254a1b2a1b581a251a05151a950a95098ba8551a45183ba4154b8b3985398b4819381a941a04190314031b580b198b098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_7_gram168_run0 : Option (Grid 12) := box12133_7_gram168_run0Rows.map Grid.ofRows
private theorem box12133_7_gram168_run0_eq : (box12133_7_gram167_left.bind (run row12133Orientation.signs 32 0xb052b2a1a251b0312130321021ba50a990b8a095ba85b584b05254a1b2a1b581a251a05151a950a95098ba8551a45183ba4154b8b3985398b4819381a941a04190314031b580b198b098938491849084ba8143814081a841)) = box12133_7_gram168_run0 := by decide +kernel

private def box12133_7_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram168_run0.bind (run row12133Orientation.signs 12 0xb052b2a1a251b0312130321021ba50a990b8a095ba85b584))).map Grid.toRows)
private def box12133_7_gram168_run32 : Option (Grid 12) := box12133_7_gram168_run32Rows.map Grid.ofRows
private theorem box12133_7_gram168_run32_eq : (box12133_7_gram168_run0.bind (run row12133Orientation.signs 12 0xb052b2a1a251b0312130321021ba50a990b8a095ba85b584)) = box12133_7_gram168_run32 := by decide +kernel

private theorem box12133_7_gram168_run : box12133_7_gram167_left.bind (run row12133Orientation.signs 44 0xb052b2a1a251b0312130321021ba50a990b8a095ba85b584b05254a1b2a1b581a251a05151a950a95098ba8551a45183ba4154b8b3985398b4819381a941a04190314031b580b198b098938491849084ba8143814081a841) = box12133_7_gram168_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xb052b2a1a251b0312130321021ba50a990b8a095ba85b584b05254a1b2a1b581a251a05151a950a95098ba8551a45183ba4154b8b3985398b4819381a941a04190314031b580b198b098938491849084ba8143814081a841 box12133_7_gram168_run0_eq (box12133_7_gram168_run32_eq)

def box12133_7_gram168 : Tree 12 := .close 44 0xb052b2a1a251b0312130321021ba50a990b8a095ba85b584b05254a1b2a1b581a251a05151a950a95098ba8551a45183ba4154b8b3985398b4819381a941a04190314031b580b198b098938491849084ba8143814081a841
private theorem box12133_7_gram168_checked : box12133_7_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram167_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram168_run (by decide +kernel)

private def box12133_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram167_right.bind (run row12133Orientation.signs 17 0x108551a454b8b5a1ba41b580ba8551a4b184b084518354b8b4985398ba814081a841))).map Grid.toRows)
private def box12133_7_gram169_run0 : Option (Grid 12) := box12133_7_gram169_run0Rows.map Grid.ofRows
private theorem box12133_7_gram169_run0_eq : (box12133_7_gram167_right.bind (run row12133Orientation.signs 17 0x108551a454b8b5a1ba41b580ba8551a4b184b084518354b8b4985398ba814081a841)) = box12133_7_gram169_run0 := by decide +kernel

private theorem box12133_7_gram169_run : box12133_7_gram167_right.bind (run row12133Orientation.signs 17 0x108551a454b8b5a1ba41b580ba8551a4b184b084518354b8b4985398ba814081a841) = box12133_7_gram169_run0 :=
  box12133_7_gram169_run0_eq

def box12133_7_gram169 : Tree 12 := .close 17 0x108551a454b8b5a1ba41b580ba8551a4b184b084518354b8b4985398ba814081a841
private theorem box12133_7_gram169_checked : box12133_7_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram167_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram169_run (by decide +kernel)

def box12133_7_gram167 : Tree 12 := .split 8 0xb580b0319031b1989384938143818031 4 8 (40448106293966) box12133_7_gram168 box12133_7_gram169
private theorem box12133_7_gram167_checked : box12133_7_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram159_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram167_run box12133_7_gram167_left_eq box12133_7_gram167_right_eq box12133_7_gram168_checked box12133_7_gram169_checked

def box12133_7_gram159 : Tree 12 := .split 0 0x0 1 8 (138790687257739) box12133_7_gram160 box12133_7_gram167
private theorem box12133_7_gram159_checked : box12133_7_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram158_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram159_run box12133_7_gram159_left_eq box12133_7_gram159_right_eq box12133_7_gram160_checked box12133_7_gram167_checked

private theorem box12133_7_gram170_run : box12133_7_gram158_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram158_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram158_right

private def box12133_7_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram158_right 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram170_left : Option (Grid 12) := box12133_7_gram170_leftRows.map Grid.ofRows
private theorem box12133_7_gram170_left_eq : splitChild? row12133Orientation.signs box12133_7_gram158_right 0 0 1 8 (138790687257739) false = box12133_7_gram170_left := by decide +kernel

private def box12133_7_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram158_right 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram170_right : Option (Grid 12) := box12133_7_gram170_rightRows.map Grid.ofRows
private theorem box12133_7_gram170_right_eq : splitChild? row12133Orientation.signs box12133_7_gram158_right 0 0 1 8 (138790687257739) true = box12133_7_gram170_right := by decide +kernel

private def box12133_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram170_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_7_gram171_run0 : Option (Grid 12) := box12133_7_gram171_run0Rows.map Grid.ofRows
private theorem box12133_7_gram171_run0_eq : (box12133_7_gram170_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031)) = box12133_7_gram171_run0 := by decide +kernel

private theorem box12133_7_gram171_run : box12133_7_gram170_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031) = box12133_7_gram171_run0 :=
  box12133_7_gram171_run0_eq

private def box12133_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram171_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram171_left : Option (Grid 12) := box12133_7_gram171_leftRows.map Grid.ofRows
private theorem box12133_7_gram171_left_eq : splitChild? row12133Orientation.signs box12133_7_gram171_run0 0 0 4 8 (40448106293966) false = box12133_7_gram171_left := by decide +kernel

private def box12133_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram171_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram171_right : Option (Grid 12) := box12133_7_gram171_rightRows.map Grid.ofRows
private theorem box12133_7_gram171_right_eq : splitChild? row12133Orientation.signs box12133_7_gram171_run0 0 0 4 8 (40448106293966) true = box12133_7_gram171_right := by decide +kernel

private def box12133_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram171_left.bind (run row12133Orientation.signs 32 0x31b0b130b052b2a15081a2512130ba8551a4b58454a1b581324054b842a551a4b58154b851a4b581425154b851a4b58050a954b8508454a1b58151a9b39851a4ba819381a941a04154b851b8b498b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_7_gram172_run0 : Option (Grid 12) := box12133_7_gram172_run0Rows.map Grid.ofRows
private theorem box12133_7_gram172_run0_eq : (box12133_7_gram171_left.bind (run row12133Orientation.signs 32 0x31b0b130b052b2a15081a2512130ba8551a4b58454a1b581324054b842a551a4b58154b851a4b581425154b851a4b58050a954b8508454a1b58151a9b39851a4ba819381a941a04154b851b8b498b198b09893849184908443814081a841)) = box12133_7_gram172_run0 := by decide +kernel

private def box12133_7_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram172_run0.bind (run row12133Orientation.signs 15 0x31b0b130b052b2a15081a2512130ba8551a4b58454a1b581324054b842a5))).map Grid.toRows)
private def box12133_7_gram172_run32 : Option (Grid 12) := box12133_7_gram172_run32Rows.map Grid.ofRows
private theorem box12133_7_gram172_run32_eq : (box12133_7_gram172_run0.bind (run row12133Orientation.signs 15 0x31b0b130b052b2a15081a2512130ba8551a4b58454a1b581324054b842a5)) = box12133_7_gram172_run32 := by decide +kernel

private theorem box12133_7_gram172_run : box12133_7_gram171_left.bind (run row12133Orientation.signs 47 0x31b0b130b052b2a15081a2512130ba8551a4b58454a1b581324054b842a551a4b58154b851a4b581425154b851a4b58050a954b8508454a1b58151a9b39851a4ba819381a941a04154b851b8b498b198b09893849184908443814081a841) = box12133_7_gram172_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0x31b0b130b052b2a15081a2512130ba8551a4b58454a1b581324054b842a551a4b58154b851a4b581425154b851a4b58050a954b8508454a1b58151a9b39851a4ba819381a941a04154b851b8b498b198b09893849184908443814081a841 box12133_7_gram172_run0_eq (box12133_7_gram172_run32_eq)

def box12133_7_gram172 : Tree 12 := .close 47 0x31b0b130b052b2a15081a2512130ba8551a4b58454a1b581324054b842a551a4b58154b851a4b581425154b851a4b58050a954b8508454a1b58151a9b39851a4ba819381a941a04154b851b8b498b198b09893849184908443814081a841
private theorem box12133_7_gram172_checked : box12133_7_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram171_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram172_run (by decide +kernel)

private def box12133_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram171_right.bind (run row12133Orientation.signs 24 0xa2b1a2512130321021baba85b5a1b2a1a251ba4151a9ba8551a4b1845183a94154b8b498539893849184ba814381a841))).map Grid.toRows)
private def box12133_7_gram173_run0 : Option (Grid 12) := box12133_7_gram173_run0Rows.map Grid.ofRows
private theorem box12133_7_gram173_run0_eq : (box12133_7_gram171_right.bind (run row12133Orientation.signs 24 0xa2b1a2512130321021baba85b5a1b2a1a251ba4151a9ba8551a4b1845183a94154b8b498539893849184ba814381a841)) = box12133_7_gram173_run0 := by decide +kernel

private theorem box12133_7_gram173_run : box12133_7_gram171_right.bind (run row12133Orientation.signs 24 0xa2b1a2512130321021baba85b5a1b2a1a251ba4151a9ba8551a4b1845183a94154b8b498539893849184ba814381a841) = box12133_7_gram173_run0 :=
  box12133_7_gram173_run0_eq

def box12133_7_gram173 : Tree 12 := .close 24 0xa2b1a2512130321021baba85b5a1b2a1a251ba4151a9ba8551a4b1845183a94154b8b498539893849184ba814381a841
private theorem box12133_7_gram173_checked : box12133_7_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram171_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram173_run (by decide +kernel)

def box12133_7_gram171 : Tree 12 := .split 12 0xb580b098509890819031b198938490849381438140818031 4 8 (40448106293966) box12133_7_gram172 box12133_7_gram173
private theorem box12133_7_gram171_checked : box12133_7_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram170_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram171_run box12133_7_gram171_left_eq box12133_7_gram171_right_eq box12133_7_gram172_checked box12133_7_gram173_checked

private def box12133_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram170_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031))).map Grid.toRows)
private def box12133_7_gram174_run0 : Option (Grid 12) := box12133_7_gram174_run0Rows.map Grid.ofRows
private theorem box12133_7_gram174_run0_eq : (box12133_7_gram170_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031)) = box12133_7_gram174_run0 := by decide +kernel

private theorem box12133_7_gram174_run : box12133_7_gram170_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031) = box12133_7_gram174_run0 :=
  box12133_7_gram174_run0_eq

private def box12133_7_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram174_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram174_left : Option (Grid 12) := box12133_7_gram174_leftRows.map Grid.ofRows
private theorem box12133_7_gram174_left_eq : splitChild? row12133Orientation.signs box12133_7_gram174_run0 0 0 4 8 (40448106293966) false = box12133_7_gram174_left := by decide +kernel

private def box12133_7_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram174_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram174_right : Option (Grid 12) := box12133_7_gram174_rightRows.map Grid.ofRows
private theorem box12133_7_gram174_right_eq : splitChild? row12133Orientation.signs box12133_7_gram174_run0 0 0 4 8 (40448106293966) true = box12133_7_gram174_right := by decide +kernel

private def box12133_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram174_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184))).map Grid.toRows)
private def box12133_7_gram175_run0 : Option (Grid 12) := box12133_7_gram175_run0Rows.map Grid.ofRows
private theorem box12133_7_gram175_run0_eq : (box12133_7_gram174_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184)) = box12133_7_gram175_run0 := by decide +kernel

private theorem box12133_7_gram175_run : box12133_7_gram174_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184) = box12133_7_gram175_run0 :=
  box12133_7_gram175_run0_eq

def box12133_7_gram175 : Tree 12 := .close 7 0x805151a951a4a94154b8b4989184
private theorem box12133_7_gram175_checked : box12133_7_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram174_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram175_run (by decide +kernel)

private def box12133_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram174_right.bind (run row12133Orientation.signs 23 0x43b8b3a5a3855394b5845384a3b1b5a154a15381ba41ba8551a4b384b184518354b8b49853989384ba814381a841))).map Grid.toRows)
private def box12133_7_gram176_run0 : Option (Grid 12) := box12133_7_gram176_run0Rows.map Grid.ofRows
private theorem box12133_7_gram176_run0_eq : (box12133_7_gram174_right.bind (run row12133Orientation.signs 23 0x43b8b3a5a3855394b5845384a3b1b5a154a15381ba41ba8551a4b384b184518354b8b49853989384ba814381a841)) = box12133_7_gram176_run0 := by decide +kernel

private theorem box12133_7_gram176_run : box12133_7_gram174_right.bind (run row12133Orientation.signs 23 0x43b8b3a5a3855394b5845384a3b1b5a154a15381ba41ba8551a4b384b184518354b8b49853989384ba814381a841) = box12133_7_gram176_run0 :=
  box12133_7_gram176_run0_eq

def box12133_7_gram176 : Tree 12 := .close 23 0x43b8b3a5a3855394b5845384a3b1b5a154a15381ba41ba8551a4b384b184518354b8b49853989384ba814381a841
private theorem box12133_7_gram176_checked : box12133_7_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram174_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram176_run (by decide +kernel)

def box12133_7_gram174 : Tree 12 := .split 9 0xb580b09890819031b1989384918443818031 4 8 (40448106293966) box12133_7_gram175 box12133_7_gram176
private theorem box12133_7_gram174_checked : box12133_7_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram170_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram174_run box12133_7_gram174_left_eq box12133_7_gram174_right_eq box12133_7_gram175_checked box12133_7_gram176_checked

def box12133_7_gram170 : Tree 12 := .split 0 0x0 1 8 (138790687257739) box12133_7_gram171 box12133_7_gram174
private theorem box12133_7_gram170_checked : box12133_7_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram158_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram170_run box12133_7_gram170_left_eq box12133_7_gram170_right_eq box12133_7_gram171_checked box12133_7_gram174_checked

def box12133_7_gram158 : Tree 12 := .split 1 0x9184 1 10 (90745389818228) box12133_7_gram159 box12133_7_gram170
private theorem box12133_7_gram158_checked : box12133_7_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram157_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram158_run box12133_7_gram158_left_eq box12133_7_gram158_right_eq box12133_7_gram159_checked box12133_7_gram170_checked

private def box12133_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram157_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_7_gram177_run0 : Option (Grid 12) := box12133_7_gram177_run0Rows.map Grid.ofRows
private theorem box12133_7_gram177_run0_eq : (box12133_7_gram157_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_7_gram177_run0 := by decide +kernel

private theorem box12133_7_gram177_run : box12133_7_gram157_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_7_gram177_run0 :=
  box12133_7_gram177_run0_eq

private def box12133_7_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram177_run0 0 0 1 10 (90745389818228) false).map Grid.toRows)
private def box12133_7_gram177_left : Option (Grid 12) := box12133_7_gram177_leftRows.map Grid.ofRows
private theorem box12133_7_gram177_left_eq : splitChild? row12133Orientation.signs box12133_7_gram177_run0 0 0 1 10 (90745389818228) false = box12133_7_gram177_left := by decide +kernel

private def box12133_7_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram177_run0 0 0 1 10 (90745389818228) true).map Grid.toRows)
private def box12133_7_gram177_right : Option (Grid 12) := box12133_7_gram177_rightRows.map Grid.ofRows
private theorem box12133_7_gram177_right_eq : splitChild? row12133Orientation.signs box12133_7_gram177_run0 0 0 1 10 (90745389818228) true = box12133_7_gram177_right := by decide +kernel

private theorem box12133_7_gram178_run : box12133_7_gram177_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram177_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram177_left

private def box12133_7_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram177_left 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram178_left : Option (Grid 12) := box12133_7_gram178_leftRows.map Grid.ofRows
private theorem box12133_7_gram178_left_eq : splitChild? row12133Orientation.signs box12133_7_gram177_left 0 0 1 8 (138790687257739) false = box12133_7_gram178_left := by decide +kernel

private def box12133_7_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram177_left 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram178_right : Option (Grid 12) := box12133_7_gram178_rightRows.map Grid.ofRows
private theorem box12133_7_gram178_right_eq : splitChild? row12133Orientation.signs box12133_7_gram177_left 0 0 1 8 (138790687257739) true = box12133_7_gram178_right := by decide +kernel

private def box12133_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram178_left.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_7_gram179_run0 : Option (Grid 12) := box12133_7_gram179_run0Rows.map Grid.ofRows
private theorem box12133_7_gram179_run0_eq : (box12133_7_gram178_left.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031)) = box12133_7_gram179_run0 := by decide +kernel

private theorem box12133_7_gram179_run : box12133_7_gram178_left.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031) = box12133_7_gram179_run0 :=
  box12133_7_gram179_run0_eq

private def box12133_7_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram179_run0 0 0 4 8 (79051115936339) false).map Grid.toRows)
private def box12133_7_gram179_left : Option (Grid 12) := box12133_7_gram179_leftRows.map Grid.ofRows
private theorem box12133_7_gram179_left_eq : splitChild? row12133Orientation.signs box12133_7_gram179_run0 0 0 4 8 (79051115936339) false = box12133_7_gram179_left := by decide +kernel

private def box12133_7_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram179_run0 0 0 4 8 (79051115936339) true).map Grid.toRows)
private def box12133_7_gram179_right : Option (Grid 12) := box12133_7_gram179_rightRows.map Grid.ofRows
private theorem box12133_7_gram179_right_eq : splitChild? row12133Orientation.signs box12133_7_gram179_run0 0 0 4 8 (79051115936339) true = box12133_7_gram179_right := by decide +kernel

private def box12133_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram179_left.bind (run row12133Orientation.signs 16 0xb062b2a1a251ba41ba8551a4b184b08460b3518354b8b4985398b1989384b084))).map Grid.toRows)
private def box12133_7_gram180_run0 : Option (Grid 12) := box12133_7_gram180_run0Rows.map Grid.ofRows
private theorem box12133_7_gram180_run0_eq : (box12133_7_gram179_left.bind (run row12133Orientation.signs 16 0xb062b2a1a251ba41ba8551a4b184b08460b3518354b8b4985398b1989384b084)) = box12133_7_gram180_run0 := by decide +kernel

private theorem box12133_7_gram180_run : box12133_7_gram179_left.bind (run row12133Orientation.signs 16 0xb062b2a1a251ba41ba8551a4b184b08460b3518354b8b4985398b1989384b084) = box12133_7_gram180_run0 :=
  box12133_7_gram180_run0_eq

def box12133_7_gram180 : Tree 12 := .close 16 0xb062b2a1a251ba41ba8551a4b184b08460b3518354b8b4985398b1989384b084
private theorem box12133_7_gram180_checked : box12133_7_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram179_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram180_run (by decide +kernel)

private def box12133_7_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram179_right.bind (run row12133Orientation.signs 18 0x312021b772b6b7a1b2a1ba71a251ba41b7315180b19851985098ba85918490844081a841))).map Grid.toRows)
private def box12133_7_gram181_run0 : Option (Grid 12) := box12133_7_gram181_run0Rows.map Grid.ofRows
private theorem box12133_7_gram181_run0_eq : (box12133_7_gram179_right.bind (run row12133Orientation.signs 18 0x312021b772b6b7a1b2a1ba71a251ba41b7315180b19851985098ba85918490844081a841)) = box12133_7_gram181_run0 := by decide +kernel

private theorem box12133_7_gram181_run : box12133_7_gram179_right.bind (run row12133Orientation.signs 18 0x312021b772b6b7a1b2a1ba71a251ba41b7315180b19851985098ba85918490844081a841) = box12133_7_gram181_run0 :=
  box12133_7_gram181_run0_eq

def box12133_7_gram181 : Tree 12 := .close 18 0x312021b772b6b7a1b2a1ba71a251ba41b7315180b19851985098ba85918490844081a841
private theorem box12133_7_gram181_checked : box12133_7_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram179_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram181_run (by decide +kernel)

def box12133_7_gram179 : Tree 12 := .split 12 0x51839031b5805398ba8493849184b08443814081a8418031 4 8 (79051115936339) box12133_7_gram180 box12133_7_gram181
private theorem box12133_7_gram179_checked : box12133_7_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram178_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram179_run box12133_7_gram179_left_eq box12133_7_gram179_right_eq box12133_7_gram180_checked box12133_7_gram181_checked

private def box12133_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram178_right.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_7_gram182_run0 : Option (Grid 12) := box12133_7_gram182_run0Rows.map Grid.ofRows
private theorem box12133_7_gram182_run0_eq : (box12133_7_gram178_right.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031)) = box12133_7_gram182_run0 := by decide +kernel

private theorem box12133_7_gram182_run : box12133_7_gram178_right.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031) = box12133_7_gram182_run0 :=
  box12133_7_gram182_run0_eq

private def box12133_7_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram182_run0 0 0 4 8 (79051115936339) false).map Grid.toRows)
private def box12133_7_gram182_left : Option (Grid 12) := box12133_7_gram182_leftRows.map Grid.ofRows
private theorem box12133_7_gram182_left_eq : splitChild? row12133Orientation.signs box12133_7_gram182_run0 0 0 4 8 (79051115936339) false = box12133_7_gram182_left := by decide +kernel

private def box12133_7_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram182_run0 0 0 4 8 (79051115936339) true).map Grid.toRows)
private def box12133_7_gram182_right : Option (Grid 12) := box12133_7_gram182_rightRows.map Grid.ofRows
private theorem box12133_7_gram182_right_eq : splitChild? row12133Orientation.signs box12133_7_gram182_run0 0 0 4 8 (79051115936339) true = box12133_7_gram182_right := by decide +kernel

private def box12133_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram182_left.bind (run row12133Orientation.signs 19 0x312021bab1a4b2a1ba51a25151a951a45183b5a1ba41a94154b8b4985398b198ba8593849184))).map Grid.toRows)
private def box12133_7_gram183_run0 : Option (Grid 12) := box12133_7_gram183_run0Rows.map Grid.ofRows
private theorem box12133_7_gram183_run0_eq : (box12133_7_gram182_left.bind (run row12133Orientation.signs 19 0x312021bab1a4b2a1ba51a25151a951a45183b5a1ba41a94154b8b4985398b198ba8593849184)) = box12133_7_gram183_run0 := by decide +kernel

private theorem box12133_7_gram183_run : box12133_7_gram182_left.bind (run row12133Orientation.signs 19 0x312021bab1a4b2a1ba51a25151a951a45183b5a1ba41a94154b8b4985398b198ba8593849184) = box12133_7_gram183_run0 :=
  box12133_7_gram183_run0_eq

def box12133_7_gram183 : Tree 12 := .close 19 0x312021bab1a4b2a1ba51a25151a951a45183b5a1ba41a94154b8b4985398b198ba8593849184
private theorem box12133_7_gram183_checked : box12133_7_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram182_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram183_run (by decide +kernel)

private def box12133_7_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram182_right.bind (run row12133Orientation.signs 19 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b5a1b2a1ba419580b498b198ba8591849084a841))).map Grid.toRows)
private def box12133_7_gram184_run0 : Option (Grid 12) := box12133_7_gram184_run0Rows.map Grid.ofRows
private theorem box12133_7_gram184_run0_eq : (box12133_7_gram182_right.bind (run row12133Orientation.signs 19 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b5a1b2a1ba419580b498b198ba8591849084a841)) = box12133_7_gram184_run0 := by decide +kernel

private theorem box12133_7_gram184_run : box12133_7_gram182_right.bind (run row12133Orientation.signs 19 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b5a1b2a1ba419580b498b198ba8591849084a841) = box12133_7_gram184_run0 :=
  box12133_7_gram184_run0_eq

def box12133_7_gram184 : Tree 12 := .close 19 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b5a1b2a1ba419580b498b198ba8591849084a841
private theorem box12133_7_gram184_checked : box12133_7_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram182_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram184_run (by decide +kernel)

def box12133_7_gram182 : Tree 12 := .split 12 0x51839031b5805398ba8493849184b08443814081a8418031 4 8 (79051115936339) box12133_7_gram183 box12133_7_gram184
private theorem box12133_7_gram182_checked : box12133_7_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram178_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram182_run box12133_7_gram182_left_eq box12133_7_gram182_right_eq box12133_7_gram183_checked box12133_7_gram184_checked

def box12133_7_gram178 : Tree 12 := .split 0 0x0 1 8 (138790687257739) box12133_7_gram179 box12133_7_gram182
private theorem box12133_7_gram178_checked : box12133_7_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram177_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram178_run box12133_7_gram178_left_eq box12133_7_gram178_right_eq box12133_7_gram179_checked box12133_7_gram182_checked

private theorem box12133_7_gram185_run : box12133_7_gram177_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram177_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram177_right

private def box12133_7_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram177_right 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram185_left : Option (Grid 12) := box12133_7_gram185_leftRows.map Grid.ofRows
private theorem box12133_7_gram185_left_eq : splitChild? row12133Orientation.signs box12133_7_gram177_right 0 0 1 8 (138790687257739) false = box12133_7_gram185_left := by decide +kernel

private def box12133_7_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram177_right 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram185_right : Option (Grid 12) := box12133_7_gram185_rightRows.map Grid.ofRows
private theorem box12133_7_gram185_right_eq : splitChild? row12133Orientation.signs box12133_7_gram177_right 0 0 1 8 (138790687257739) true = box12133_7_gram185_right := by decide +kernel

private def box12133_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram185_left.bind (run row12133Orientation.signs 28 0xb052b2a1b5815081a251b1a451a454b8b598ba85b5a151a4958054b85098ba859084ba41b580b198519890b4ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_7_gram186_run0 : Option (Grid 12) := box12133_7_gram186_run0Rows.map Grid.ofRows
private theorem box12133_7_gram186_run0_eq : (box12133_7_gram185_left.bind (run row12133Orientation.signs 28 0xb052b2a1b5815081a251b1a451a454b8b598ba85b5a151a4958054b85098ba859084ba41b580b198519890b4ba849184b0844081a8418031)) = box12133_7_gram186_run0 := by decide +kernel

private theorem box12133_7_gram186_run : box12133_7_gram185_left.bind (run row12133Orientation.signs 28 0xb052b2a1b5815081a251b1a451a454b8b598ba85b5a151a4958054b85098ba859084ba41b580b198519890b4ba849184b0844081a8418031) = box12133_7_gram186_run0 :=
  box12133_7_gram186_run0_eq

def box12133_7_gram186 : Tree 12 := .close 28 0xb052b2a1b5815081a251b1a451a454b8b598ba85b5a151a4958054b85098ba859084ba41b580b198519890b4ba849184b0844081a8418031
private theorem box12133_7_gram186_checked : box12133_7_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram185_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram186_run (by decide +kernel)

private def box12133_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram185_right.bind (run row12133Orientation.signs 30 0xb1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_7_gram187_run0 : Option (Grid 12) := box12133_7_gram187_run0Rows.map Grid.ofRows
private theorem box12133_7_gram187_run0_eq : (box12133_7_gram185_right.bind (run row12133Orientation.signs 30 0xb1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031)) = box12133_7_gram187_run0 := by decide +kernel

private theorem box12133_7_gram187_run : box12133_7_gram185_right.bind (run row12133Orientation.signs 30 0xb1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031) = box12133_7_gram187_run0 :=
  box12133_7_gram187_run0_eq

def box12133_7_gram187 : Tree 12 := .close 30 0xb1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031
private theorem box12133_7_gram187_checked : box12133_7_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram185_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram187_run (by decide +kernel)

def box12133_7_gram185 : Tree 12 := .split 0 0x0 1 8 (138790687257739) box12133_7_gram186 box12133_7_gram187
private theorem box12133_7_gram185_checked : box12133_7_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram177_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram185_run box12133_7_gram185_left_eq box12133_7_gram185_right_eq box12133_7_gram186_checked box12133_7_gram187_checked

def box12133_7_gram177 : Tree 12 := .split 1 0xb498 1 10 (90745389818228) box12133_7_gram178 box12133_7_gram185
private theorem box12133_7_gram177_checked : box12133_7_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram157_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram177_run box12133_7_gram177_left_eq box12133_7_gram177_right_eq box12133_7_gram178_checked box12133_7_gram185_checked

def box12133_7_gram157 : Tree 12 := .split 0 0x0 4 8 (59749611115153) box12133_7_gram158 box12133_7_gram177
private theorem box12133_7_gram157_checked : box12133_7_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram156_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram157_run box12133_7_gram157_left_eq box12133_7_gram157_right_eq box12133_7_gram158_checked box12133_7_gram177_checked

private def box12133_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram156_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_7_gram188_run0 : Option (Grid 12) := box12133_7_gram188_run0Rows.map Grid.ofRows
private theorem box12133_7_gram188_run0_eq : (box12133_7_gram156_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_7_gram188_run0 := by decide +kernel

private theorem box12133_7_gram188_run : box12133_7_gram156_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_7_gram188_run0 :=
  box12133_7_gram188_run0_eq

private def box12133_7_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram188_run0 0 0 4 8 (63801890960899) false).map Grid.toRows)
private def box12133_7_gram188_left : Option (Grid 12) := box12133_7_gram188_leftRows.map Grid.ofRows
private theorem box12133_7_gram188_left_eq : splitChild? row12133Orientation.signs box12133_7_gram188_run0 0 0 4 8 (63801890960899) false = box12133_7_gram188_left := by decide +kernel

private def box12133_7_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram188_run0 0 0 4 8 (63801890960899) true).map Grid.toRows)
private def box12133_7_gram188_right : Option (Grid 12) := box12133_7_gram188_rightRows.map Grid.ofRows
private theorem box12133_7_gram188_right_eq : splitChild? row12133Orientation.signs box12133_7_gram188_run0 0 0 4 8 (63801890960899) true = box12133_7_gram188_right := by decide +kernel

private def box12133_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram188_left.bind (run row12133Orientation.signs 17 0x51a454b8b5805183b0318031b198b38481439381438181434381b498918481434381))).map Grid.toRows)
private def box12133_7_gram189_run0 : Option (Grid 12) := box12133_7_gram189_run0Rows.map Grid.ofRows
private theorem box12133_7_gram189_run0_eq : (box12133_7_gram188_left.bind (run row12133Orientation.signs 17 0x51a454b8b5805183b0318031b198b38481439381438181434381b498918481434381)) = box12133_7_gram189_run0 := by decide +kernel

private theorem box12133_7_gram189_run : box12133_7_gram188_left.bind (run row12133Orientation.signs 17 0x51a454b8b5805183b0318031b198b38481439381438181434381b498918481434381) = box12133_7_gram189_run0 :=
  box12133_7_gram189_run0_eq

private def box12133_7_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram189_run0 0 0 1 10 (90745389818228) false).map Grid.toRows)
private def box12133_7_gram189_left : Option (Grid 12) := box12133_7_gram189_leftRows.map Grid.ofRows
private theorem box12133_7_gram189_left_eq : splitChild? row12133Orientation.signs box12133_7_gram189_run0 0 0 1 10 (90745389818228) false = box12133_7_gram189_left := by decide +kernel

private def box12133_7_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram189_run0 0 0 1 10 (90745389818228) true).map Grid.toRows)
private def box12133_7_gram189_right : Option (Grid 12) := box12133_7_gram189_rightRows.map Grid.ofRows
private theorem box12133_7_gram189_right_eq : splitChild? row12133Orientation.signs box12133_7_gram189_run0 0 0 1 10 (90745389818228) true = box12133_7_gram189_right := by decide +kernel

private theorem box12133_7_gram190_run : box12133_7_gram189_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram189_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram189_left

private def box12133_7_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram189_left 0 0 4 8 (46526526062585) false).map Grid.toRows)
private def box12133_7_gram190_left : Option (Grid 12) := box12133_7_gram190_leftRows.map Grid.ofRows
private theorem box12133_7_gram190_left_eq : splitChild? row12133Orientation.signs box12133_7_gram189_left 0 0 4 8 (46526526062585) false = box12133_7_gram190_left := by decide +kernel

private def box12133_7_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram189_left 0 0 4 8 (46526526062585) true).map Grid.toRows)
private def box12133_7_gram190_right : Option (Grid 12) := box12133_7_gram190_rightRows.map Grid.ofRows
private theorem box12133_7_gram190_right_eq : splitChild? row12133Orientation.signs box12133_7_gram189_left 0 0 4 8 (46526526062585) true = box12133_7_gram190_right := by decide +kernel

private def box12133_7_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram190_left.bind (run row12133Orientation.signs 31 0x51a951b8b198b1a591a5a195ba8551a4b584b493814343b1b5a195a154a19381ba41a941a84154b851b8b498b398b198ba85938491848143ba814381a841))).map Grid.toRows)
private def box12133_7_gram191_run0 : Option (Grid 12) := box12133_7_gram191_run0Rows.map Grid.ofRows
private theorem box12133_7_gram191_run0_eq : (box12133_7_gram190_left.bind (run row12133Orientation.signs 31 0x51a951b8b198b1a591a5a195ba8551a4b584b493814343b1b5a195a154a19381ba41a941a84154b851b8b498b398b198ba85938491848143ba814381a841)) = box12133_7_gram191_run0 := by decide +kernel

private theorem box12133_7_gram191_run : box12133_7_gram190_left.bind (run row12133Orientation.signs 31 0x51a951b8b198b1a591a5a195ba8551a4b584b493814343b1b5a195a154a19381ba41a941a84154b851b8b498b398b198ba85938491848143ba814381a841) = box12133_7_gram191_run0 :=
  box12133_7_gram191_run0_eq

def box12133_7_gram191 : Tree 12 := .close 31 0x51a951b8b198b1a591a5a195ba8551a4b584b493814343b1b5a195a154a19381ba41a941a84154b851b8b498b398b198ba85938491848143ba814381a841
private theorem box12133_7_gram191_checked : box12133_7_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram190_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram191_run (by decide +kernel)

private def box12133_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram190_right.bind (run row12133Orientation.signs 32 0x40b3b05243b1b5a1b2a15081ba51a251ba418031403151a9b1985098ba8551a4b384b18490845183814343b1b5a14081ba41a9419031403154b8b4985398ba85b3849384b1849184ba814381a841))).map Grid.toRows)
private def box12133_7_gram192_run0 : Option (Grid 12) := box12133_7_gram192_run0Rows.map Grid.ofRows
private theorem box12133_7_gram192_run0_eq : (box12133_7_gram190_right.bind (run row12133Orientation.signs 32 0x40b3b05243b1b5a1b2a15081ba51a251ba418031403151a9b1985098ba8551a4b384b18490845183814343b1b5a14081ba41a9419031403154b8b4985398ba85b3849384b1849184ba814381a841)) = box12133_7_gram192_run0 := by decide +kernel

private def box12133_7_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram192_run0.bind (run row12133Orientation.signs 7 0x40b3b05243b1b5a1b2a15081ba51))).map Grid.toRows)
private def box12133_7_gram192_run32 : Option (Grid 12) := box12133_7_gram192_run32Rows.map Grid.ofRows
private theorem box12133_7_gram192_run32_eq : (box12133_7_gram192_run0.bind (run row12133Orientation.signs 7 0x40b3b05243b1b5a1b2a15081ba51)) = box12133_7_gram192_run32 := by decide +kernel

private theorem box12133_7_gram192_run : box12133_7_gram190_right.bind (run row12133Orientation.signs 39 0x40b3b05243b1b5a1b2a15081ba51a251ba418031403151a9b1985098ba8551a4b384b18490845183814343b1b5a14081ba41a9419031403154b8b4985398ba85b3849384b1849184ba814381a841) = box12133_7_gram192_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0x40b3b05243b1b5a1b2a15081ba51a251ba418031403151a9b1985098ba8551a4b384b18490845183814343b1b5a14081ba41a9419031403154b8b4985398ba85b3849384b1849184ba814381a841 box12133_7_gram192_run0_eq (box12133_7_gram192_run32_eq)

def box12133_7_gram192 : Tree 12 := .close 39 0x40b3b05243b1b5a1b2a15081ba51a251ba418031403151a9b1985098ba8551a4b384b18490845183814343b1b5a14081ba41a9419031403154b8b4985398ba85b3849384b1849184ba814381a841
private theorem box12133_7_gram192_checked : box12133_7_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram192_run (by decide +kernel)

def box12133_7_gram190 : Tree 12 := .split 0 0x0 4 8 (46526526062585) box12133_7_gram191 box12133_7_gram192
private theorem box12133_7_gram190_checked : box12133_7_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram189_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram190_run box12133_7_gram190_left_eq box12133_7_gram190_right_eq box12133_7_gram191_checked box12133_7_gram192_checked

private def box12133_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram189_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941))).map Grid.toRows)
private def box12133_7_gram193_run0 : Option (Grid 12) := box12133_7_gram193_run0Rows.map Grid.ofRows
private theorem box12133_7_gram193_run0_eq : (box12133_7_gram189_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941)) = box12133_7_gram193_run0 := by decide +kernel

private theorem box12133_7_gram193_run : box12133_7_gram189_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941) = box12133_7_gram193_run0 :=
  box12133_7_gram193_run0_eq

def box12133_7_gram193 : Tree 12 := .close 4 0x805151a951a4a941
private theorem box12133_7_gram193_checked : box12133_7_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram189_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram193_run (by decide +kernel)

def box12133_7_gram189 : Tree 12 := .split 17 0x51a454b8b5805183b0318031b198b38481439381438181434381b498918481434381 1 10 (90745389818228) box12133_7_gram190 box12133_7_gram193
private theorem box12133_7_gram189_checked : box12133_7_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram188_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram189_run box12133_7_gram189_left_eq box12133_7_gram189_right_eq box12133_7_gram190_checked box12133_7_gram193_checked

private def box12133_7_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram188_right.bind (run row12133Orientation.signs 4 0xba844031b4984381))).map Grid.toRows)
private def box12133_7_gram194_run0 : Option (Grid 12) := box12133_7_gram194_run0Rows.map Grid.ofRows
private theorem box12133_7_gram194_run0_eq : (box12133_7_gram188_right.bind (run row12133Orientation.signs 4 0xba844031b4984381)) = box12133_7_gram194_run0 := by decide +kernel

private theorem box12133_7_gram194_run : box12133_7_gram188_right.bind (run row12133Orientation.signs 4 0xba844031b4984381) = box12133_7_gram194_run0 :=
  box12133_7_gram194_run0_eq

private def box12133_7_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram194_run0 0 0 1 10 (90745389818228) false).map Grid.toRows)
private def box12133_7_gram194_left : Option (Grid 12) := box12133_7_gram194_leftRows.map Grid.ofRows
private theorem box12133_7_gram194_left_eq : splitChild? row12133Orientation.signs box12133_7_gram194_run0 0 0 1 10 (90745389818228) false = box12133_7_gram194_left := by decide +kernel

private def box12133_7_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram194_run0 0 0 1 10 (90745389818228) true).map Grid.toRows)
private def box12133_7_gram194_right : Option (Grid 12) := box12133_7_gram194_rightRows.map Grid.ofRows
private theorem box12133_7_gram194_right_eq : splitChild? row12133Orientation.signs box12133_7_gram194_run0 0 0 1 10 (90745389818228) true = box12133_7_gram194_right := by decide +kernel

private theorem box12133_7_gram195_run : box12133_7_gram194_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram194_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram194_left

private def box12133_7_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram194_left 0 0 1 8 (184092476015230) false).map Grid.toRows)
private def box12133_7_gram195_left : Option (Grid 12) := box12133_7_gram195_leftRows.map Grid.ofRows
private theorem box12133_7_gram195_left_eq : splitChild? row12133Orientation.signs box12133_7_gram194_left 0 0 1 8 (184092476015230) false = box12133_7_gram195_left := by decide +kernel

private def box12133_7_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram194_left 0 0 1 8 (184092476015230) true).map Grid.toRows)
private def box12133_7_gram195_right : Option (Grid 12) := box12133_7_gram195_rightRows.map Grid.ofRows
private theorem box12133_7_gram195_right_eq : splitChild? row12133Orientation.signs box12133_7_gram194_left 0 0 1 8 (184092476015230) true = box12133_7_gram195_right := by decide +kernel

private def box12133_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram195_left.bind (run row12133Orientation.signs 10 0xb580b084518340315398ba8493844381a8418031))).map Grid.toRows)
private def box12133_7_gram196_run0 : Option (Grid 12) := box12133_7_gram196_run0Rows.map Grid.ofRows
private theorem box12133_7_gram196_run0_eq : (box12133_7_gram195_left.bind (run row12133Orientation.signs 10 0xb580b084518340315398ba8493844381a8418031)) = box12133_7_gram196_run0 := by decide +kernel

private theorem box12133_7_gram196_run : box12133_7_gram195_left.bind (run row12133Orientation.signs 10 0xb580b084518340315398ba8493844381a8418031) = box12133_7_gram196_run0 :=
  box12133_7_gram196_run0_eq

private def box12133_7_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram196_run0 0 0 4 8 (81077255859212) false).map Grid.toRows)
private def box12133_7_gram196_left : Option (Grid 12) := box12133_7_gram196_leftRows.map Grid.ofRows
private theorem box12133_7_gram196_left_eq : splitChild? row12133Orientation.signs box12133_7_gram196_run0 0 0 4 8 (81077255859212) false = box12133_7_gram196_left := by decide +kernel

private def box12133_7_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram196_run0 0 0 4 8 (81077255859212) true).map Grid.toRows)
private def box12133_7_gram196_right : Option (Grid 12) := box12133_7_gram196_rightRows.map Grid.ofRows
private theorem box12133_7_gram196_right_eq : splitChild? row12133Orientation.signs box12133_7_gram196_run0 0 0 4 8 (81077255859212) true = box12133_7_gram196_right := by decide +kernel

private def box12133_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram196_left.bind (run row12133Orientation.signs 16 0x918551a4518354b85398b5a4938443b1ba4154b8b498b198ba85b3849184a841))).map Grid.toRows)
private def box12133_7_gram197_run0 : Option (Grid 12) := box12133_7_gram197_run0Rows.map Grid.ofRows
private theorem box12133_7_gram197_run0_eq : (box12133_7_gram196_left.bind (run row12133Orientation.signs 16 0x918551a4518354b85398b5a4938443b1ba4154b8b498b198ba85b3849184a841)) = box12133_7_gram197_run0 := by decide +kernel

private theorem box12133_7_gram197_run : box12133_7_gram196_left.bind (run row12133Orientation.signs 16 0x918551a4518354b85398b5a4938443b1ba4154b8b498b198ba85b3849184a841) = box12133_7_gram197_run0 :=
  box12133_7_gram197_run0_eq

def box12133_7_gram197 : Tree 12 := .close 16 0x918551a4518354b85398b5a4938443b1ba4154b8b498b198ba85b3849184a841
private theorem box12133_7_gram197_checked : box12133_7_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram196_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram197_run (by decide +kernel)

private def box12133_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram196_right.bind (run row12133Orientation.signs 10 0xb1a4ba85a8b4b5a1ba41b498b198ba859184a841))).map Grid.toRows)
private def box12133_7_gram198_run0 : Option (Grid 12) := box12133_7_gram198_run0Rows.map Grid.ofRows
private theorem box12133_7_gram198_run0_eq : (box12133_7_gram196_right.bind (run row12133Orientation.signs 10 0xb1a4ba85a8b4b5a1ba41b498b198ba859184a841)) = box12133_7_gram198_run0 := by decide +kernel

private theorem box12133_7_gram198_run : box12133_7_gram196_right.bind (run row12133Orientation.signs 10 0xb1a4ba85a8b4b5a1ba41b498b198ba859184a841) = box12133_7_gram198_run0 :=
  box12133_7_gram198_run0_eq

def box12133_7_gram198 : Tree 12 := .close 10 0xb1a4ba85a8b4b5a1ba41b498b198ba859184a841
private theorem box12133_7_gram198_checked : box12133_7_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram196_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram198_run (by decide +kernel)

def box12133_7_gram196 : Tree 12 := .split 10 0xb580b084518340315398ba8493844381a8418031 4 8 (81077255859212) box12133_7_gram197 box12133_7_gram198
private theorem box12133_7_gram196_checked : box12133_7_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram195_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram196_run box12133_7_gram196_left_eq box12133_7_gram196_right_eq box12133_7_gram197_checked box12133_7_gram198_checked

private def box12133_7_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram195_right.bind (run row12133Orientation.signs 21 0x108551a454b8b5a151a454b8ba85ba41b580ba94b04343b1a9414031b1985198b38491844381a8418031))).map Grid.toRows)
private def box12133_7_gram199_run0 : Option (Grid 12) := box12133_7_gram199_run0Rows.map Grid.ofRows
private theorem box12133_7_gram199_run0_eq : (box12133_7_gram195_right.bind (run row12133Orientation.signs 21 0x108551a454b8b5a151a454b8ba85ba41b580ba94b04343b1a9414031b1985198b38491844381a8418031)) = box12133_7_gram199_run0 := by decide +kernel

private theorem box12133_7_gram199_run : box12133_7_gram195_right.bind (run row12133Orientation.signs 21 0x108551a454b8b5a151a454b8ba85ba41b580ba94b04343b1a9414031b1985198b38491844381a8418031) = box12133_7_gram199_run0 :=
  box12133_7_gram199_run0_eq

def box12133_7_gram199 : Tree 12 := .close 21 0x108551a454b8b5a151a454b8ba85ba41b580ba94b04343b1a9414031b1985198b38491844381a8418031
private theorem box12133_7_gram199_checked : box12133_7_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram195_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram199_run (by decide +kernel)

def box12133_7_gram195 : Tree 12 := .split 0 0x0 1 8 (184092476015230) box12133_7_gram196 box12133_7_gram199
private theorem box12133_7_gram195_checked : box12133_7_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram194_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram195_run box12133_7_gram195_left_eq box12133_7_gram195_right_eq box12133_7_gram196_checked box12133_7_gram199_checked

private def box12133_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram194_right.bind (run row12133Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12133_7_gram200_run0 : Option (Grid 12) := box12133_7_gram200_run0Rows.map Grid.ofRows
private theorem box12133_7_gram200_run0_eq : (box12133_7_gram194_right.bind (run row12133Orientation.signs 1 0x51a4)) = box12133_7_gram200_run0 := by decide +kernel

private theorem box12133_7_gram200_run : box12133_7_gram194_right.bind (run row12133Orientation.signs 1 0x51a4) = box12133_7_gram200_run0 :=
  box12133_7_gram200_run0_eq

private def box12133_7_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram200_run0 0 0 1 8 (184092476015230) false).map Grid.toRows)
private def box12133_7_gram200_left : Option (Grid 12) := box12133_7_gram200_leftRows.map Grid.ofRows
private theorem box12133_7_gram200_left_eq : splitChild? row12133Orientation.signs box12133_7_gram200_run0 0 0 1 8 (184092476015230) false = box12133_7_gram200_left := by decide +kernel

private def box12133_7_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram200_run0 0 0 1 8 (184092476015230) true).map Grid.toRows)
private def box12133_7_gram200_right : Option (Grid 12) := box12133_7_gram200_rightRows.map Grid.ofRows
private theorem box12133_7_gram200_right_eq : splitChild? row12133Orientation.signs box12133_7_gram200_run0 0 0 1 8 (184092476015230) true = box12133_7_gram200_right := by decide +kernel

private def box12133_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram200_left.bind (run row12133Orientation.signs 23 0xb1a5b1a451a454b8ba85b5a1b580ba41b031b1a4ba85b580b084518340315398b198b384938491844381a8418031))).map Grid.toRows)
private def box12133_7_gram201_run0 : Option (Grid 12) := box12133_7_gram201_run0Rows.map Grid.ofRows
private theorem box12133_7_gram201_run0_eq : (box12133_7_gram200_left.bind (run row12133Orientation.signs 23 0xb1a5b1a451a454b8ba85b5a1b580ba41b031b1a4ba85b580b084518340315398b198b384938491844381a8418031)) = box12133_7_gram201_run0 := by decide +kernel

private theorem box12133_7_gram201_run : box12133_7_gram200_left.bind (run row12133Orientation.signs 23 0xb1a5b1a451a454b8ba85b5a1b580ba41b031b1a4ba85b580b084518340315398b198b384938491844381a8418031) = box12133_7_gram201_run0 :=
  box12133_7_gram201_run0_eq

def box12133_7_gram201 : Tree 12 := .close 23 0xb1a5b1a451a454b8ba85b5a1b580ba41b031b1a4ba85b580b084518340315398b198b384938491844381a8418031
private theorem box12133_7_gram201_checked : box12133_7_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram200_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram201_run (by decide +kernel)

private def box12133_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram200_right.bind (run row12133Orientation.signs 25 0xba41b1a5ba8551a4b5a1ba4154b8b1a451a4b58054b8ba85b04343b14031b580b1985198b3849184b08440834381a8418031))).map Grid.toRows)
private def box12133_7_gram202_run0 : Option (Grid 12) := box12133_7_gram202_run0Rows.map Grid.ofRows
private theorem box12133_7_gram202_run0_eq : (box12133_7_gram200_right.bind (run row12133Orientation.signs 25 0xba41b1a5ba8551a4b5a1ba4154b8b1a451a4b58054b8ba85b04343b14031b580b1985198b3849184b08440834381a8418031)) = box12133_7_gram202_run0 := by decide +kernel

private theorem box12133_7_gram202_run : box12133_7_gram200_right.bind (run row12133Orientation.signs 25 0xba41b1a5ba8551a4b5a1ba4154b8b1a451a4b58054b8ba85b04343b14031b580b1985198b3849184b08440834381a8418031) = box12133_7_gram202_run0 :=
  box12133_7_gram202_run0_eq

def box12133_7_gram202 : Tree 12 := .close 25 0xba41b1a5ba8551a4b5a1ba4154b8b1a451a4b58054b8ba85b04343b14031b580b1985198b3849184b08440834381a8418031
private theorem box12133_7_gram202_checked : box12133_7_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram200_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram202_run (by decide +kernel)

def box12133_7_gram200 : Tree 12 := .split 1 0x51a4 1 8 (184092476015230) box12133_7_gram201 box12133_7_gram202
private theorem box12133_7_gram200_checked : box12133_7_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram194_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram200_run box12133_7_gram200_left_eq box12133_7_gram200_right_eq box12133_7_gram201_checked box12133_7_gram202_checked

def box12133_7_gram194 : Tree 12 := .split 4 0xba844031b4984381 1 10 (90745389818228) box12133_7_gram195 box12133_7_gram200
private theorem box12133_7_gram194_checked : box12133_7_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram188_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram194_run box12133_7_gram194_left_eq box12133_7_gram194_right_eq box12133_7_gram195_checked box12133_7_gram200_checked

def box12133_7_gram188 : Tree 12 := .split 1 0x8431 4 8 (63801890960899) box12133_7_gram189 box12133_7_gram194
private theorem box12133_7_gram188_checked : box12133_7_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram156_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram188_run box12133_7_gram188_left_eq box12133_7_gram188_right_eq box12133_7_gram189_checked box12133_7_gram194_checked

def box12133_7_gram156 : Tree 12 := .split 0 0x0 1 8 (161441581636485) box12133_7_gram157 box12133_7_gram188
theorem box12133_7_gram156_checked : box12133_7_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram76_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram156_run box12133_7_gram156_left_eq box12133_7_gram156_right_eq box12133_7_gram157_checked box12133_7_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
