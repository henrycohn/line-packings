module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_15_gram219_run : box12133_15_gram218_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram218_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram218_left

private def box12133_15_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram218_left 0 0 4 8 (67289080423830) false).map Grid.toRows)
private def box12133_15_gram219_left : Option (Grid 12) := box12133_15_gram219_leftRows.map Grid.ofRows
private theorem box12133_15_gram219_left_eq : splitChild? row12133Orientation.signs box12133_15_gram218_left 0 0 4 8 (67289080423830) false = box12133_15_gram219_left := by decide +kernel

private def box12133_15_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram218_left 0 0 4 8 (67289080423830) true).map Grid.toRows)
private def box12133_15_gram219_right : Option (Grid 12) := box12133_15_gram219_rightRows.map Grid.ofRows
private theorem box12133_15_gram219_right_eq : splitChild? row12133Orientation.signs box12133_15_gram218_left 0 0 4 8 (67289080423830) true = box12133_15_gram219_right := by decide +kernel

private def box12133_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram219_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_15_gram220_run0 : Option (Grid 12) := box12133_15_gram220_run0Rows.map Grid.ofRows
private theorem box12133_15_gram220_run0_eq : (box12133_15_gram219_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_15_gram220_run0 := by decide +kernel

private theorem box12133_15_gram220_run : box12133_15_gram219_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_15_gram220_run0 :=
  box12133_15_gram220_run0_eq

private def box12133_15_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram220_run0 0 0 1 10 (97309804089540) false).map Grid.toRows)
private def box12133_15_gram220_left : Option (Grid 12) := box12133_15_gram220_leftRows.map Grid.ofRows
private theorem box12133_15_gram220_left_eq : splitChild? row12133Orientation.signs box12133_15_gram220_run0 0 0 1 10 (97309804089540) false = box12133_15_gram220_left := by decide +kernel

private def box12133_15_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram220_run0 0 0 1 10 (97309804089540) true).map Grid.toRows)
private def box12133_15_gram220_right : Option (Grid 12) := box12133_15_gram220_rightRows.map Grid.ofRows
private theorem box12133_15_gram220_right_eq : splitChild? row12133Orientation.signs box12133_15_gram220_run0 0 0 1 10 (97309804089540) true = box12133_15_gram220_right := by decide +kernel

private theorem box12133_15_gram221_run : box12133_15_gram220_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram220_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram220_left

private def box12133_15_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram220_left 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram221_left : Option (Grid 12) := box12133_15_gram221_leftRows.map Grid.ofRows
private theorem box12133_15_gram221_left_eq : splitChild? row12133Orientation.signs box12133_15_gram220_left 0 0 1 8 (143719492372233) false = box12133_15_gram221_left := by decide +kernel

private def box12133_15_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram220_left 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram221_right : Option (Grid 12) := box12133_15_gram221_rightRows.map Grid.ofRows
private theorem box12133_15_gram221_right_eq : splitChild? row12133Orientation.signs box12133_15_gram220_left 0 0 1 8 (143719492372233) true = box12133_15_gram221_right := by decide +kernel

private def box12133_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram221_left.bind (run row12133Orientation.signs 11 0xb580b09890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_15_gram222_run0 : Option (Grid 12) := box12133_15_gram222_run0Rows.map Grid.ofRows
private theorem box12133_15_gram222_run0_eq : (box12133_15_gram221_left.bind (run row12133Orientation.signs 11 0xb580b09890819031b198938490849381438140818031)) = box12133_15_gram222_run0 := by decide +kernel

private theorem box12133_15_gram222_run : box12133_15_gram221_left.bind (run row12133Orientation.signs 11 0xb580b09890819031b198938490849381438140818031) = box12133_15_gram222_run0 :=
  box12133_15_gram222_run0_eq

private def box12133_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram222_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram222_left : Option (Grid 12) := box12133_15_gram222_leftRows.map Grid.ofRows
private theorem box12133_15_gram222_left_eq : splitChild? row12133Orientation.signs box12133_15_gram222_run0 0 0 4 8 (48582726188716) false = box12133_15_gram222_left := by decide +kernel

private def box12133_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram222_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram222_right : Option (Grid 12) := box12133_15_gram222_rightRows.map Grid.ofRows
private theorem box12133_15_gram222_right_eq : splitChild? row12133Orientation.signs box12133_15_gram222_run0 0 0 4 8 (48582726188716) true = box12133_15_gram222_right := by decide +kernel

private def box12133_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram222_left.bind (run row12133Orientation.signs 9 0x51a454b8b58051b8b498b198b09891849084))).map Grid.toRows)
private def box12133_15_gram223_run0 : Option (Grid 12) := box12133_15_gram223_run0Rows.map Grid.ofRows
private theorem box12133_15_gram223_run0_eq : (box12133_15_gram222_left.bind (run row12133Orientation.signs 9 0x51a454b8b58051b8b498b198b09891849084)) = box12133_15_gram223_run0 := by decide +kernel

private theorem box12133_15_gram223_run : box12133_15_gram222_left.bind (run row12133Orientation.signs 9 0x51a454b8b58051b8b498b198b09891849084) = box12133_15_gram223_run0 :=
  box12133_15_gram223_run0_eq

private def box12133_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram223_run0 0 0 1 10 (86070898733550) false).map Grid.toRows)
private def box12133_15_gram223_left : Option (Grid 12) := box12133_15_gram223_leftRows.map Grid.ofRows
private theorem box12133_15_gram223_left_eq : splitChild? row12133Orientation.signs box12133_15_gram223_run0 0 0 1 10 (86070898733550) false = box12133_15_gram223_left := by decide +kernel

private def box12133_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram223_run0 0 0 1 10 (86070898733550) true).map Grid.toRows)
private def box12133_15_gram223_right : Option (Grid 12) := box12133_15_gram223_rightRows.map Grid.ofRows
private theorem box12133_15_gram223_right_eq : splitChild? row12133Orientation.signs box12133_15_gram223_run0 0 0 1 10 (86070898733550) true = box12133_15_gram223_right := by decide +kernel

private def box12133_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram223_left.bind (run row12133Orientation.signs 3 0x51a942a1a941))).map Grid.toRows)
private def box12133_15_gram224_run0 : Option (Grid 12) := box12133_15_gram224_run0Rows.map Grid.ofRows
private theorem box12133_15_gram224_run0_eq : (box12133_15_gram223_left.bind (run row12133Orientation.signs 3 0x51a942a1a941)) = box12133_15_gram224_run0 := by decide +kernel

private theorem box12133_15_gram224_run : box12133_15_gram223_left.bind (run row12133Orientation.signs 3 0x51a942a1a941) = box12133_15_gram224_run0 :=
  box12133_15_gram224_run0_eq

private def box12133_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram224_run0 0 0 1 8 (132722931492699) false).map Grid.toRows)
private def box12133_15_gram224_left : Option (Grid 12) := box12133_15_gram224_leftRows.map Grid.ofRows
private theorem box12133_15_gram224_left_eq : splitChild? row12133Orientation.signs box12133_15_gram224_run0 0 0 1 8 (132722931492699) false = box12133_15_gram224_left := by decide +kernel

private def box12133_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram224_run0 0 0 1 8 (132722931492699) true).map Grid.toRows)
private def box12133_15_gram224_right : Option (Grid 12) := box12133_15_gram224_rightRows.map Grid.ofRows
private theorem box12133_15_gram224_right_eq : splitChild? row12133Orientation.signs box12133_15_gram224_run0 0 0 1 8 (132722931492699) true = box12133_15_gram224_right := by decide +kernel

private def box12133_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram224_left.bind (run row12133Orientation.signs 21 0x3240421042a12130324042a12130ba85a041b5803240421051b8b198b0989381438190814081a8418031))).map Grid.toRows)
private def box12133_15_gram225_run0 : Option (Grid 12) := box12133_15_gram225_run0Rows.map Grid.ofRows
private theorem box12133_15_gram225_run0_eq : (box12133_15_gram224_left.bind (run row12133Orientation.signs 21 0x3240421042a12130324042a12130ba85a041b5803240421051b8b198b0989381438190814081a8418031)) = box12133_15_gram225_run0 := by decide +kernel

private theorem box12133_15_gram225_run : box12133_15_gram224_left.bind (run row12133Orientation.signs 21 0x3240421042a12130324042a12130ba85a041b5803240421051b8b198b0989381438190814081a8418031) = box12133_15_gram225_run0 :=
  box12133_15_gram225_run0_eq

private def box12133_15_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram225_run0 0 0 4 8 (39229549071159) false).map Grid.toRows)
private def box12133_15_gram225_left : Option (Grid 12) := box12133_15_gram225_leftRows.map Grid.ofRows
private theorem box12133_15_gram225_left_eq : splitChild? row12133Orientation.signs box12133_15_gram225_run0 0 0 4 8 (39229549071159) false = box12133_15_gram225_left := by decide +kernel

private def box12133_15_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram225_run0 0 0 4 8 (39229549071159) true).map Grid.toRows)
private def box12133_15_gram225_right : Option (Grid 12) := box12133_15_gram225_rightRows.map Grid.ofRows
private theorem box12133_15_gram225_right_eq : splitChild? row12133Orientation.signs box12133_15_gram225_run0 0 0 4 8 (39229549071159) true = box12133_15_gram225_right := by decide +kernel

private def box12133_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram225_left.bind (run row12133Orientation.signs 15 0xb3212130321021bab398b198ba85a285938491848243b5a1ba814381a841))).map Grid.toRows)
private def box12133_15_gram226_run0 : Option (Grid 12) := box12133_15_gram226_run0Rows.map Grid.ofRows
private theorem box12133_15_gram226_run0_eq : (box12133_15_gram225_left.bind (run row12133Orientation.signs 15 0xb3212130321021bab398b198ba85a285938491848243b5a1ba814381a841)) = box12133_15_gram226_run0 := by decide +kernel

private theorem box12133_15_gram226_run : box12133_15_gram225_left.bind (run row12133Orientation.signs 15 0xb3212130321021bab398b198ba85a285938491848243b5a1ba814381a841) = box12133_15_gram226_run0 :=
  box12133_15_gram226_run0_eq

def box12133_15_gram226 : Tree 12 := .close 15 0xb3212130321021bab398b198ba85a285938491848243b5a1ba814381a841
private theorem box12133_15_gram226_checked : box12133_15_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram225_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram226_run (by decide +kernel)

private def box12133_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram225_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a1a251ba4150a951b8b498b198b0985098ba85918490844081a841))).map Grid.toRows)
private def box12133_15_gram227_run0 : Option (Grid 12) := box12133_15_gram227_run0Rows.map Grid.ofRows
private theorem box12133_15_gram227_run0_eq : (box12133_15_gram225_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a1a251ba4150a951b8b498b198b0985098ba85918490844081a841)) = box12133_15_gram227_run0 := by decide +kernel

private theorem box12133_15_gram227_run : box12133_15_gram225_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a1a251ba4150a951b8b498b198b0985098ba85918490844081a841) = box12133_15_gram227_run0 :=
  box12133_15_gram227_run0_eq

def box12133_15_gram227 : Tree 12 := .close 16 0xb052b5a1b2a1a251ba4150a951b8b498b198b0985098ba85918490844081a841
private theorem box12133_15_gram227_checked : box12133_15_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram225_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram227_run (by decide +kernel)

def box12133_15_gram225 : Tree 12 := .split 21 0x3240421042a12130324042a12130ba85a041b5803240421051b8b198b0989381438190814081a8418031 4 8 (39229549071159) box12133_15_gram226 box12133_15_gram227
private theorem box12133_15_gram225_checked : box12133_15_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram224_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram225_run box12133_15_gram225_left_eq box12133_15_gram225_right_eq box12133_15_gram226_checked box12133_15_gram227_checked

private def box12133_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram224_right.bind (run row12133Orientation.signs 32 0xa052a2b1a0b1b2a1a251ba41a2b0b1802130321021ba50a990b8ba85a08550b2b052b5a1b2a1a251a2b0a890213051a950a9a095ba85b052b5a1b2a150a1ba81b481a941a0413240421051a951b8b198b0985098ba859184908490814081a8418031))).map Grid.toRows)
private def box12133_15_gram228_run0 : Option (Grid 12) := box12133_15_gram228_run0Rows.map Grid.ofRows
private theorem box12133_15_gram228_run0_eq : (box12133_15_gram224_right.bind (run row12133Orientation.signs 32 0xa052a2b1a0b1b2a1a251ba41a2b0b1802130321021ba50a990b8ba85a08550b2b052b5a1b2a1a251a2b0a890213051a950a9a095ba85b052b5a1b2a150a1ba81b481a941a0413240421051a951b8b198b0985098ba859184908490814081a8418031)) = box12133_15_gram228_run0 := by decide +kernel

private def box12133_15_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram228_run0.bind (run row12133Orientation.signs 17 0xa052a2b1a0b1b2a1a251ba41a2b0b1802130321021ba50a990b8ba85a08550b2b052))).map Grid.toRows)
private def box12133_15_gram228_run32 : Option (Grid 12) := box12133_15_gram228_run32Rows.map Grid.ofRows
private theorem box12133_15_gram228_run32_eq : (box12133_15_gram228_run0.bind (run row12133Orientation.signs 17 0xa052a2b1a0b1b2a1a251ba41a2b0b1802130321021ba50a990b8ba85a08550b2b052)) = box12133_15_gram228_run32 := by decide +kernel

private theorem box12133_15_gram228_run : box12133_15_gram224_right.bind (run row12133Orientation.signs 49 0xa052a2b1a0b1b2a1a251ba41a2b0b1802130321021ba50a990b8ba85a08550b2b052b5a1b2a1a251a2b0a890213051a950a9a095ba85b052b5a1b2a150a1ba81b481a941a0413240421051a951b8b198b0985098ba859184908490814081a8418031) = box12133_15_gram228_run32 :=
  run_from_eq row12133Orientation.signs 32 17 0xa052a2b1a0b1b2a1a251ba41a2b0b1802130321021ba50a990b8ba85a08550b2b052b5a1b2a1a251a2b0a890213051a950a9a095ba85b052b5a1b2a150a1ba81b481a941a0413240421051a951b8b198b0985098ba859184908490814081a8418031 box12133_15_gram228_run0_eq (box12133_15_gram228_run32_eq)

def box12133_15_gram228 : Tree 12 := .close 49 0xa052a2b1a0b1b2a1a251ba41a2b0b1802130321021ba50a990b8ba85a08550b2b052b5a1b2a1a251a2b0a890213051a950a9a095ba85b052b5a1b2a150a1ba81b481a941a0413240421051a951b8b198b0985098ba859184908490814081a8418031
private theorem box12133_15_gram228_checked : box12133_15_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram224_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram228_run (by decide +kernel)

def box12133_15_gram224 : Tree 12 := .split 3 0x51a942a1a941 1 8 (132722931492699) box12133_15_gram225 box12133_15_gram228
private theorem box12133_15_gram224_checked : box12133_15_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram223_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram224_run box12133_15_gram224_left_eq box12133_15_gram224_right_eq box12133_15_gram225_checked box12133_15_gram228_checked

private def box12133_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram223_right.bind (run row12133Orientation.signs 7 0x51a9ba8551a442a1a941a841a041))).map Grid.toRows)
private def box12133_15_gram229_run0 : Option (Grid 12) := box12133_15_gram229_run0Rows.map Grid.ofRows
private theorem box12133_15_gram229_run0_eq : (box12133_15_gram223_right.bind (run row12133Orientation.signs 7 0x51a9ba8551a442a1a941a841a041)) = box12133_15_gram229_run0 := by decide +kernel

private theorem box12133_15_gram229_run : box12133_15_gram223_right.bind (run row12133Orientation.signs 7 0x51a9ba8551a442a1a941a841a041) = box12133_15_gram229_run0 :=
  box12133_15_gram229_run0_eq

private def box12133_15_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram229_run0 0 0 1 8 (132722931492699) false).map Grid.toRows)
private def box12133_15_gram229_left : Option (Grid 12) := box12133_15_gram229_leftRows.map Grid.ofRows
private theorem box12133_15_gram229_left_eq : splitChild? row12133Orientation.signs box12133_15_gram229_run0 0 0 1 8 (132722931492699) false = box12133_15_gram229_left := by decide +kernel

private def box12133_15_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram229_run0 0 0 1 8 (132722931492699) true).map Grid.toRows)
private def box12133_15_gram229_right : Option (Grid 12) := box12133_15_gram229_rightRows.map Grid.ofRows
private theorem box12133_15_gram229_right_eq : splitChild? row12133Orientation.signs box12133_15_gram229_run0 0 0 1 8 (132722931492699) true = box12133_15_gram229_right := by decide +kernel

private def box12133_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram229_left.bind (run row12133Orientation.signs 32 0x218021308210321021ba82a5ba85a285b5a1a2b0b1808240421042a5ba85b052b5a1a2b0a840213050a954b8ba85b052b5a1b2a1ba81a0413240421050a951b8b198b0985098ba859084b5a1ba814381a08190814081a8418031))).map Grid.toRows)
private def box12133_15_gram230_run0 : Option (Grid 12) := box12133_15_gram230_run0Rows.map Grid.ofRows
private theorem box12133_15_gram230_run0_eq : (box12133_15_gram229_left.bind (run row12133Orientation.signs 32 0x218021308210321021ba82a5ba85a285b5a1a2b0b1808240421042a5ba85b052b5a1a2b0a840213050a954b8ba85b052b5a1b2a1ba81a0413240421050a951b8b198b0985098ba859084b5a1ba814381a08190814081a8418031)) = box12133_15_gram230_run0 := by decide +kernel

private def box12133_15_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram230_run0.bind (run row12133Orientation.signs 13 0x218021308210321021ba82a5ba85a285b5a1a2b0b18082404210))).map Grid.toRows)
private def box12133_15_gram230_run32 : Option (Grid 12) := box12133_15_gram230_run32Rows.map Grid.ofRows
private theorem box12133_15_gram230_run32_eq : (box12133_15_gram230_run0.bind (run row12133Orientation.signs 13 0x218021308210321021ba82a5ba85a285b5a1a2b0b18082404210)) = box12133_15_gram230_run32 := by decide +kernel

private theorem box12133_15_gram230_run : box12133_15_gram229_left.bind (run row12133Orientation.signs 45 0x218021308210321021ba82a5ba85a285b5a1a2b0b1808240421042a5ba85b052b5a1a2b0a840213050a954b8ba85b052b5a1b2a1ba81a0413240421050a951b8b198b0985098ba859084b5a1ba814381a08190814081a8418031) = box12133_15_gram230_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0x218021308210321021ba82a5ba85a285b5a1a2b0b1808240421042a5ba85b052b5a1a2b0a840213050a954b8ba85b052b5a1b2a1ba81a0413240421050a951b8b198b0985098ba859084b5a1ba814381a08190814081a8418031 box12133_15_gram230_run0_eq (box12133_15_gram230_run32_eq)

def box12133_15_gram230 : Tree 12 := .close 45 0x218021308210321021ba82a5ba85a285b5a1a2b0b1808240421042a5ba85b052b5a1a2b0a840213050a954b8ba85b052b5a1b2a1ba81a0413240421050a951b8b198b0985098ba859084b5a1ba814381a08190814081a8418031
private theorem box12133_15_gram230_checked : box12133_15_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram229_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram230_run (by decide +kernel)

private def box12133_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram229_right.bind (run row12133Orientation.signs 18 0x90b8b052b5a1b2a150a1ba81a04151b8b1985098ba859184b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_15_gram231_run0 : Option (Grid 12) := box12133_15_gram231_run0Rows.map Grid.ofRows
private theorem box12133_15_gram231_run0_eq : (box12133_15_gram229_right.bind (run row12133Orientation.signs 18 0x90b8b052b5a1b2a150a1ba81a04151b8b1985098ba859184b5a1ba8190814081a8418031)) = box12133_15_gram231_run0 := by decide +kernel

private theorem box12133_15_gram231_run : box12133_15_gram229_right.bind (run row12133Orientation.signs 18 0x90b8b052b5a1b2a150a1ba81a04151b8b1985098ba859184b5a1ba8190814081a8418031) = box12133_15_gram231_run0 :=
  box12133_15_gram231_run0_eq

def box12133_15_gram231 : Tree 12 := .close 18 0x90b8b052b5a1b2a150a1ba81a04151b8b1985098ba859184b5a1ba8190814081a8418031
private theorem box12133_15_gram231_checked : box12133_15_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram229_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram231_run (by decide +kernel)

def box12133_15_gram229 : Tree 12 := .split 7 0x51a9ba8551a442a1a941a841a041 1 8 (132722931492699) box12133_15_gram230 box12133_15_gram231
private theorem box12133_15_gram229_checked : box12133_15_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram223_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram229_run box12133_15_gram229_left_eq box12133_15_gram229_right_eq box12133_15_gram230_checked box12133_15_gram231_checked

def box12133_15_gram223 : Tree 12 := .split 9 0x51a454b8b58051b8b498b198b09891849084 1 10 (86070898733550) box12133_15_gram224 box12133_15_gram229
private theorem box12133_15_gram223_checked : box12133_15_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram222_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram223_run box12133_15_gram223_left_eq box12133_15_gram223_right_eq box12133_15_gram224_checked box12133_15_gram229_checked

private def box12133_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram222_right.bind (run row12133Orientation.signs 32 0x402142b021b0b180b240b13021304210321021ba40b8ba85b08440b3b052b2a1b5815081a25142512130ba8551a4324054b842a5b5a1ba4154b8ba8551a4b384b1845183b580421054b8b4985398b098509893849084ba8143814081a841))).map Grid.toRows)
private def box12133_15_gram232_run0 : Option (Grid 12) := box12133_15_gram232_run0Rows.map Grid.ofRows
private theorem box12133_15_gram232_run0_eq : (box12133_15_gram222_right.bind (run row12133Orientation.signs 32 0x402142b021b0b180b240b13021304210321021ba40b8ba85b08440b3b052b2a1b5815081a25142512130ba8551a4324054b842a5b5a1ba4154b8ba8551a4b384b1845183b580421054b8b4985398b098509893849084ba8143814081a841)) = box12133_15_gram232_run0 := by decide +kernel

private def box12133_15_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram232_run0.bind (run row12133Orientation.signs 15 0x402142b021b0b180b240b13021304210321021ba40b8ba85b08440b3b052))).map Grid.toRows)
private def box12133_15_gram232_run32 : Option (Grid 12) := box12133_15_gram232_run32Rows.map Grid.ofRows
private theorem box12133_15_gram232_run32_eq : (box12133_15_gram232_run0.bind (run row12133Orientation.signs 15 0x402142b021b0b180b240b13021304210321021ba40b8ba85b08440b3b052)) = box12133_15_gram232_run32 := by decide +kernel

private theorem box12133_15_gram232_run : box12133_15_gram222_right.bind (run row12133Orientation.signs 47 0x402142b021b0b180b240b13021304210321021ba40b8ba85b08440b3b052b2a1b5815081a25142512130ba8551a4324054b842a5b5a1ba4154b8ba8551a4b384b1845183b580421054b8b4985398b098509893849084ba8143814081a841) = box12133_15_gram232_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0x402142b021b0b180b240b13021304210321021ba40b8ba85b08440b3b052b2a1b5815081a25142512130ba8551a4324054b842a5b5a1ba4154b8ba8551a4b384b1845183b580421054b8b4985398b098509893849084ba8143814081a841 box12133_15_gram232_run0_eq (box12133_15_gram232_run32_eq)

def box12133_15_gram232 : Tree 12 := .close 47 0x402142b021b0b180b240b13021304210321021ba40b8ba85b08440b3b052b2a1b5815081a25142512130ba8551a4324054b842a5b5a1ba4154b8ba8551a4b384b1845183b580421054b8b4985398b098509893849084ba8143814081a841
private theorem box12133_15_gram232_checked : box12133_15_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram222_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram232_run (by decide +kernel)

def box12133_15_gram222 : Tree 12 := .split 11 0xb580b09890819031b198938490849381438140818031 4 8 (48582726188716) box12133_15_gram223 box12133_15_gram232
private theorem box12133_15_gram222_checked : box12133_15_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram221_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram222_run box12133_15_gram222_left_eq box12133_15_gram222_right_eq box12133_15_gram223_checked box12133_15_gram232_checked

private def box12133_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram221_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031))).map Grid.toRows)
private def box12133_15_gram233_run0 : Option (Grid 12) := box12133_15_gram233_run0Rows.map Grid.ofRows
private theorem box12133_15_gram233_run0_eq : (box12133_15_gram221_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031)) = box12133_15_gram233_run0 := by decide +kernel

private theorem box12133_15_gram233_run : box12133_15_gram221_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031) = box12133_15_gram233_run0 :=
  box12133_15_gram233_run0_eq

private def box12133_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram233_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram233_left : Option (Grid 12) := box12133_15_gram233_leftRows.map Grid.ofRows
private theorem box12133_15_gram233_left_eq : splitChild? row12133Orientation.signs box12133_15_gram233_run0 0 0 4 8 (48582726188716) false = box12133_15_gram233_left := by decide +kernel

private def box12133_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram233_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram233_right : Option (Grid 12) := box12133_15_gram233_rightRows.map Grid.ofRows
private theorem box12133_15_gram233_right_eq : splitChild? row12133Orientation.signs box12133_15_gram233_run0 0 0 4 8 (48582726188716) true = box12133_15_gram233_right := by decide +kernel

private def box12133_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram233_left.bind (run row12133Orientation.signs 25 0x51a95098ba8551a451839031b58054b8b3985398b098b4819381a9419031b580b498b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_15_gram234_run0 : Option (Grid 12) := box12133_15_gram234_run0Rows.map Grid.ofRows
private theorem box12133_15_gram234_run0_eq : (box12133_15_gram233_left.bind (run row12133Orientation.signs 25 0x51a95098ba8551a451839031b58054b8b3985398b098b4819381a9419031b580b498b198b09893849184908443814081a841)) = box12133_15_gram234_run0 := by decide +kernel

private theorem box12133_15_gram234_run : box12133_15_gram233_left.bind (run row12133Orientation.signs 25 0x51a95098ba8551a451839031b58054b8b3985398b098b4819381a9419031b580b498b198b09893849184908443814081a841) = box12133_15_gram234_run0 :=
  box12133_15_gram234_run0_eq

private def box12133_15_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram234_run0 0 0 1 10 (86070898733550) false).map Grid.toRows)
private def box12133_15_gram234_left : Option (Grid 12) := box12133_15_gram234_leftRows.map Grid.ofRows
private theorem box12133_15_gram234_left_eq : splitChild? row12133Orientation.signs box12133_15_gram234_run0 0 0 1 10 (86070898733550) false = box12133_15_gram234_left := by decide +kernel

private def box12133_15_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram234_run0 0 0 1 10 (86070898733550) true).map Grid.toRows)
private def box12133_15_gram234_right : Option (Grid 12) := box12133_15_gram234_rightRows.map Grid.ofRows
private theorem box12133_15_gram234_right_eq : splitChild? row12133Orientation.signs box12133_15_gram234_run0 0 0 1 10 (86070898733550) true = box12133_15_gram234_right := by decide +kernel

private def box12133_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram234_left.bind (run row12133Orientation.signs 32 0xb130b310b3989384b05243b1b5a1b2a1a251ba41b031a2b0ba90b13050a990b85098ba85b5845183b052a0b154a1b2a1a251a890b13051a950a995b890b8b0985098ba85b58453845183b052a0b154a150a995b890b8a095ba85b58453845183b05254a1b2a1a251a89051a950a995b8a095b584538454a1b581a051531051a950a954b8b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_15_gram235_run0 : Option (Grid 12) := box12133_15_gram235_run0Rows.map Grid.ofRows
private theorem box12133_15_gram235_run0_eq : (box12133_15_gram234_left.bind (run row12133Orientation.signs 32 0xb130b310b3989384b05243b1b5a1b2a1a251ba41b031a2b0ba90b13050a990b85098ba85b5845183b052a0b154a1b2a1a251a890b13051a950a995b890b8b0985098ba85b58453845183b052a0b154a150a995b890b8a095ba85b58453845183b05254a1b2a1a251a89051a950a995b8a095b584538454a1b581a051531051a950a954b8b5a1ba81a941a841a041)) = box12133_15_gram235_run0 := by decide +kernel

private def box12133_15_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram235_run0.bind (run row12133Orientation.signs 32 0xb130b310b3989384b05243b1b5a1b2a1a251ba41b031a2b0ba90b13050a990b85098ba85b5845183b052a0b154a1b2a1a251a890b13051a950a995b890b8b0985098ba85b58453845183b052a0b1))).map Grid.toRows)
private def box12133_15_gram235_run32 : Option (Grid 12) := box12133_15_gram235_run32Rows.map Grid.ofRows
private theorem box12133_15_gram235_run32_eq : (box12133_15_gram235_run0.bind (run row12133Orientation.signs 32 0xb130b310b3989384b05243b1b5a1b2a1a251ba41b031a2b0ba90b13050a990b85098ba85b5845183b052a0b154a1b2a1a251a890b13051a950a995b890b8b0985098ba85b58453845183b052a0b1)) = box12133_15_gram235_run32 := by decide +kernel

private def box12133_15_gram235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram235_run32.bind (run row12133Orientation.signs 7 0xb130b310b3989384b05243b1b5a1))).map Grid.toRows)
private def box12133_15_gram235_run64 : Option (Grid 12) := box12133_15_gram235_run64Rows.map Grid.ofRows
private theorem box12133_15_gram235_run64_eq : (box12133_15_gram235_run32.bind (run row12133Orientation.signs 7 0xb130b310b3989384b05243b1b5a1)) = box12133_15_gram235_run64 := by decide +kernel

private theorem box12133_15_gram235_run : box12133_15_gram234_left.bind (run row12133Orientation.signs 71 0xb130b310b3989384b05243b1b5a1b2a1a251ba41b031a2b0ba90b13050a990b85098ba85b5845183b052a0b154a1b2a1a251a890b13051a950a995b890b8b0985098ba85b58453845183b052a0b154a150a995b890b8a095ba85b58453845183b05254a1b2a1a251a89051a950a995b8a095b584538454a1b581a051531051a950a954b8b5a1ba81a941a841a041) = box12133_15_gram235_run64 :=
  run_from_eq row12133Orientation.signs 32 39 0xb130b310b3989384b05243b1b5a1b2a1a251ba41b031a2b0ba90b13050a990b85098ba85b5845183b052a0b154a1b2a1a251a890b13051a950a995b890b8b0985098ba85b58453845183b052a0b154a150a995b890b8a095ba85b58453845183b05254a1b2a1a251a89051a950a995b8a095b584538454a1b581a051531051a950a954b8b5a1ba81a941a841a041 box12133_15_gram235_run0_eq (run_from_eq row12133Orientation.signs 32 7 0xb130b310b3989384b05243b1b5a1b2a1a251ba41b031a2b0ba90b13050a990b85098ba85b5845183b052a0b154a1b2a1a251a890b13051a950a995b890b8b0985098ba85b58453845183b052a0b1 box12133_15_gram235_run32_eq (box12133_15_gram235_run64_eq))

def box12133_15_gram235 : Tree 12 := .close 71 0xb130b310b3989384b05243b1b5a1b2a1a251ba41b031a2b0ba90b13050a990b85098ba85b5845183b052a0b154a1b2a1a251a890b13051a950a995b890b8b0985098ba85b58453845183b052a0b154a150a995b890b8a095ba85b58453845183b05254a1b2a1a251a89051a950a995b8a095b584538454a1b581a051531051a950a954b8b5a1ba81a941a841a041
private theorem box12133_15_gram235_checked : box12133_15_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram234_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram235_run (by decide +kernel)

private def box12133_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram234_right.bind (run row12133Orientation.signs 13 0x10b3b052b2a150a1b581a251a05151a9509895a1ba81a941a041))).map Grid.toRows)
private def box12133_15_gram236_run0 : Option (Grid 12) := box12133_15_gram236_run0Rows.map Grid.ofRows
private theorem box12133_15_gram236_run0_eq : (box12133_15_gram234_right.bind (run row12133Orientation.signs 13 0x10b3b052b2a150a1b581a251a05151a9509895a1ba81a941a041)) = box12133_15_gram236_run0 := by decide +kernel

private theorem box12133_15_gram236_run : box12133_15_gram234_right.bind (run row12133Orientation.signs 13 0x10b3b052b2a150a1b581a251a05151a9509895a1ba81a941a041) = box12133_15_gram236_run0 :=
  box12133_15_gram236_run0_eq

def box12133_15_gram236 : Tree 12 := .close 13 0x10b3b052b2a150a1b581a251a05151a9509895a1ba81a941a041
private theorem box12133_15_gram236_checked : box12133_15_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram234_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram236_run (by decide +kernel)

def box12133_15_gram234 : Tree 12 := .split 25 0x51a95098ba8551a451839031b58054b8b3985398b098b4819381a9419031b580b498b198b09893849184908443814081a841 1 10 (86070898733550) box12133_15_gram235 box12133_15_gram236
private theorem box12133_15_gram234_checked : box12133_15_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram233_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram234_run box12133_15_gram234_left_eq box12133_15_gram234_right_eq box12133_15_gram235_checked box12133_15_gram236_checked

private def box12133_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram233_right.bind (run row12133Orientation.signs 13 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498ba81a841))).map Grid.toRows)
private def box12133_15_gram237_run0 : Option (Grid 12) := box12133_15_gram237_run0Rows.map Grid.ofRows
private theorem box12133_15_gram237_run0_eq : (box12133_15_gram233_right.bind (run row12133Orientation.signs 13 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498ba81a841)) = box12133_15_gram237_run0 := by decide +kernel

private theorem box12133_15_gram237_run : box12133_15_gram233_right.bind (run row12133Orientation.signs 13 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498ba81a841) = box12133_15_gram237_run0 :=
  box12133_15_gram237_run0_eq

def box12133_15_gram237 : Tree 12 := .close 13 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498ba81a841
private theorem box12133_15_gram237_checked : box12133_15_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram233_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram237_run (by decide +kernel)

def box12133_15_gram233 : Tree 12 := .split 9 0xb580b09890819031b1989384918443818031 4 8 (48582726188716) box12133_15_gram234 box12133_15_gram237
private theorem box12133_15_gram233_checked : box12133_15_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram221_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram233_run box12133_15_gram233_left_eq box12133_15_gram233_right_eq box12133_15_gram234_checked box12133_15_gram237_checked

def box12133_15_gram221 : Tree 12 := .split 0 0x0 1 8 (143719492372233) box12133_15_gram222 box12133_15_gram233
private theorem box12133_15_gram221_checked : box12133_15_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram220_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram221_run box12133_15_gram221_left_eq box12133_15_gram221_right_eq box12133_15_gram222_checked box12133_15_gram233_checked

private theorem box12133_15_gram238_run : box12133_15_gram220_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram220_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram220_right

private def box12133_15_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram220_right 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram238_left : Option (Grid 12) := box12133_15_gram238_leftRows.map Grid.ofRows
private theorem box12133_15_gram238_left_eq : splitChild? row12133Orientation.signs box12133_15_gram220_right 0 0 1 8 (143719492372233) false = box12133_15_gram238_left := by decide +kernel

private def box12133_15_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram220_right 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram238_right : Option (Grid 12) := box12133_15_gram238_rightRows.map Grid.ofRows
private theorem box12133_15_gram238_right_eq : splitChild? row12133Orientation.signs box12133_15_gram220_right 0 0 1 8 (143719492372233) true = box12133_15_gram238_right := by decide +kernel

private def box12133_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram238_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031))).map Grid.toRows)
private def box12133_15_gram239_run0 : Option (Grid 12) := box12133_15_gram239_run0Rows.map Grid.ofRows
private theorem box12133_15_gram239_run0_eq : (box12133_15_gram238_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031)) = box12133_15_gram239_run0 := by decide +kernel

private theorem box12133_15_gram239_run : box12133_15_gram238_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031) = box12133_15_gram239_run0 :=
  box12133_15_gram239_run0_eq

private def box12133_15_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram239_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram239_left : Option (Grid 12) := box12133_15_gram239_leftRows.map Grid.ofRows
private theorem box12133_15_gram239_left_eq : splitChild? row12133Orientation.signs box12133_15_gram239_run0 0 0 4 8 (48582726188716) false = box12133_15_gram239_left := by decide +kernel

private def box12133_15_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram239_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram239_right : Option (Grid 12) := box12133_15_gram239_rightRows.map Grid.ofRows
private theorem box12133_15_gram239_right_eq : splitChild? row12133Orientation.signs box12133_15_gram239_run0 0 0 4 8 (48582726188716) true = box12133_15_gram239_right := by decide +kernel

private def box12133_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram239_left.bind (run row12133Orientation.signs 14 0x51a951a454b8ba85a941b58051b8b498b198b098918490844081a841))).map Grid.toRows)
private def box12133_15_gram240_run0 : Option (Grid 12) := box12133_15_gram240_run0Rows.map Grid.ofRows
private theorem box12133_15_gram240_run0_eq : (box12133_15_gram239_left.bind (run row12133Orientation.signs 14 0x51a951a454b8ba85a941b58051b8b498b198b098918490844081a841)) = box12133_15_gram240_run0 := by decide +kernel

private theorem box12133_15_gram240_run : box12133_15_gram239_left.bind (run row12133Orientation.signs 14 0x51a951a454b8ba85a941b58051b8b498b198b098918490844081a841) = box12133_15_gram240_run0 :=
  box12133_15_gram240_run0_eq

private def box12133_15_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram240_run0 0 0 1 10 (108548709445530) false).map Grid.toRows)
private def box12133_15_gram240_left : Option (Grid 12) := box12133_15_gram240_leftRows.map Grid.ofRows
private theorem box12133_15_gram240_left_eq : splitChild? row12133Orientation.signs box12133_15_gram240_run0 0 0 1 10 (108548709445530) false = box12133_15_gram240_left := by decide +kernel

private def box12133_15_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram240_run0 0 0 1 10 (108548709445530) true).map Grid.toRows)
private def box12133_15_gram240_right : Option (Grid 12) := box12133_15_gram240_rightRows.map Grid.ofRows
private theorem box12133_15_gram240_right_eq : splitChild? row12133Orientation.signs box12133_15_gram240_run0 0 0 1 10 (108548709445530) true = box12133_15_gram240_right := by decide +kernel

private def box12133_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram240_left.bind (run row12133Orientation.signs 6 0x51a9ba85b5a1ba81a941a841))).map Grid.toRows)
private def box12133_15_gram241_run0 : Option (Grid 12) := box12133_15_gram241_run0Rows.map Grid.ofRows
private theorem box12133_15_gram241_run0_eq : (box12133_15_gram240_left.bind (run row12133Orientation.signs 6 0x51a9ba85b5a1ba81a941a841)) = box12133_15_gram241_run0 := by decide +kernel

private theorem box12133_15_gram241_run : box12133_15_gram240_left.bind (run row12133Orientation.signs 6 0x51a9ba85b5a1ba81a941a841) = box12133_15_gram241_run0 :=
  box12133_15_gram241_run0_eq

private def box12133_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram241_run0 0 0 1 8 (132722931492699) false).map Grid.toRows)
private def box12133_15_gram241_left : Option (Grid 12) := box12133_15_gram241_leftRows.map Grid.ofRows
private theorem box12133_15_gram241_left_eq : splitChild? row12133Orientation.signs box12133_15_gram241_run0 0 0 1 8 (132722931492699) false = box12133_15_gram241_left := by decide +kernel

private def box12133_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram241_run0 0 0 1 8 (132722931492699) true).map Grid.toRows)
private def box12133_15_gram241_right : Option (Grid 12) := box12133_15_gram241_rightRows.map Grid.ofRows
private theorem box12133_15_gram241_right_eq : splitChild? row12133Orientation.signs box12133_15_gram241_run0 0 0 1 8 (132722931492699) true = box12133_15_gram241_right := by decide +kernel

private def box12133_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram241_left.bind (run row12133Orientation.signs 30 0xa052a0b1a2b0ba90a94050a990b8a095ba85b584b052b5a154a1b2a150a1ba81a04154b851b8b198b0985098ba859084b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_15_gram242_run0 : Option (Grid 12) := box12133_15_gram242_run0Rows.map Grid.ofRows
private theorem box12133_15_gram242_run0_eq : (box12133_15_gram241_left.bind (run row12133Orientation.signs 30 0xa052a0b1a2b0ba90a94050a990b8a095ba85b584b052b5a154a1b2a150a1ba81a04154b851b8b198b0985098ba859084b5a1ba8190814081a8418031)) = box12133_15_gram242_run0 := by decide +kernel

private theorem box12133_15_gram242_run : box12133_15_gram241_left.bind (run row12133Orientation.signs 30 0xa052a0b1a2b0ba90a94050a990b8a095ba85b584b052b5a154a1b2a150a1ba81a04154b851b8b198b0985098ba859084b5a1ba8190814081a8418031) = box12133_15_gram242_run0 :=
  box12133_15_gram242_run0_eq

def box12133_15_gram242 : Tree 12 := .close 30 0xa052a0b1a2b0ba90a94050a990b8a095ba85b584b052b5a154a1b2a150a1ba81a04154b851b8b198b0985098ba859084b5a1ba8190814081a8418031
private theorem box12133_15_gram242_checked : box12133_15_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram241_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram242_run (by decide +kernel)

private def box12133_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram241_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8590814081a8418031))).map Grid.toRows)
private def box12133_15_gram243_run0 : Option (Grid 12) := box12133_15_gram243_run0Rows.map Grid.ofRows
private theorem box12133_15_gram243_run0_eq : (box12133_15_gram241_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8590814081a8418031)) = box12133_15_gram243_run0 := by decide +kernel

private theorem box12133_15_gram243_run : box12133_15_gram241_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8590814081a8418031) = box12133_15_gram243_run0 :=
  box12133_15_gram243_run0_eq

def box12133_15_gram243 : Tree 12 := .close 16 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8590814081a8418031
private theorem box12133_15_gram243_checked : box12133_15_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram241_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram243_run (by decide +kernel)

def box12133_15_gram241 : Tree 12 := .split 6 0x51a9ba85b5a1ba81a941a841 1 8 (132722931492699) box12133_15_gram242 box12133_15_gram243
private theorem box12133_15_gram241_checked : box12133_15_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram240_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram241_run box12133_15_gram241_left_eq box12133_15_gram241_right_eq box12133_15_gram242_checked box12133_15_gram243_checked

private def box12133_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram240_right.bind (run row12133Orientation.signs 25 0x813080b990b8b052b2a1a25150a95098ba85b58454a1b5819081a051a94151a954b851b8b19891a4b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_15_gram244_run0 : Option (Grid 12) := box12133_15_gram244_run0Rows.map Grid.ofRows
private theorem box12133_15_gram244_run0_eq : (box12133_15_gram240_right.bind (run row12133Orientation.signs 25 0x813080b990b8b052b2a1a25150a95098ba85b58454a1b5819081a051a94151a954b851b8b19891a4b5a1ba81a941a841a041)) = box12133_15_gram244_run0 := by decide +kernel

private theorem box12133_15_gram244_run : box12133_15_gram240_right.bind (run row12133Orientation.signs 25 0x813080b990b8b052b2a1a25150a95098ba85b58454a1b5819081a051a94151a954b851b8b19891a4b5a1ba81a941a841a041) = box12133_15_gram244_run0 :=
  box12133_15_gram244_run0_eq

def box12133_15_gram244 : Tree 12 := .close 25 0x813080b990b8b052b2a1a25150a95098ba85b58454a1b5819081a051a94151a954b851b8b19891a4b5a1ba81a941a841a041
private theorem box12133_15_gram244_checked : box12133_15_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram240_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram244_run (by decide +kernel)

def box12133_15_gram240 : Tree 12 := .split 14 0x51a951a454b8ba85a941b58051b8b498b198b098918490844081a841 1 10 (108548709445530) box12133_15_gram241 box12133_15_gram244
private theorem box12133_15_gram240_checked : box12133_15_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram239_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram240_run box12133_15_gram240_left_eq box12133_15_gram240_right_eq box12133_15_gram241_checked box12133_15_gram244_checked

private def box12133_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram239_right.bind (run row12133Orientation.signs 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081))).map Grid.toRows)
private def box12133_15_gram245_run0 : Option (Grid 12) := box12133_15_gram245_run0Rows.map Grid.ofRows
private theorem box12133_15_gram245_run0_eq : (box12133_15_gram239_right.bind (run row12133Orientation.signs 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081)) = box12133_15_gram245_run0 := by decide +kernel

private theorem box12133_15_gram245_run : box12133_15_gram239_right.bind (run row12133Orientation.signs 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081) = box12133_15_gram245_run0 :=
  box12133_15_gram245_run0_eq

def box12133_15_gram245 : Tree 12 := .close 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081
private theorem box12133_15_gram245_checked : box12133_15_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram239_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram245_run (by decide +kernel)

def box12133_15_gram239 : Tree 12 := .split 7 0x5098908190319384938143818031 4 8 (48582726188716) box12133_15_gram240 box12133_15_gram245
private theorem box12133_15_gram239_checked : box12133_15_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram238_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram239_run box12133_15_gram239_left_eq box12133_15_gram239_right_eq box12133_15_gram240_checked box12133_15_gram245_checked

private def box12133_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram238_right.bind (run row12133Orientation.signs 8 0xb580b098908190319384918443818031))).map Grid.toRows)
private def box12133_15_gram246_run0 : Option (Grid 12) := box12133_15_gram246_run0Rows.map Grid.ofRows
private theorem box12133_15_gram246_run0_eq : (box12133_15_gram238_right.bind (run row12133Orientation.signs 8 0xb580b098908190319384918443818031)) = box12133_15_gram246_run0 := by decide +kernel

private theorem box12133_15_gram246_run : box12133_15_gram238_right.bind (run row12133Orientation.signs 8 0xb580b098908190319384918443818031) = box12133_15_gram246_run0 :=
  box12133_15_gram246_run0_eq

private def box12133_15_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram246_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram246_left : Option (Grid 12) := box12133_15_gram246_leftRows.map Grid.ofRows
private theorem box12133_15_gram246_left_eq : splitChild? row12133Orientation.signs box12133_15_gram246_run0 0 0 4 8 (48582726188716) false = box12133_15_gram246_left := by decide +kernel

private def box12133_15_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram246_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram246_right : Option (Grid 12) := box12133_15_gram246_rightRows.map Grid.ofRows
private theorem box12133_15_gram246_right_eq : splitChild? row12133Orientation.signs box12133_15_gram246_run0 0 0 4 8 (48582726188716) true = box12133_15_gram246_right := by decide +kernel

private def box12133_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram246_left.bind (run row12133Orientation.signs 32 0xb052b2a1a251ba41215050a9a095ba85b58454a150a1b5815481a05151a9b098509851a4903154b8b4819381a941a041b58051b8b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_15_gram247_run0 : Option (Grid 12) := box12133_15_gram247_run0Rows.map Grid.ofRows
private theorem box12133_15_gram247_run0_eq : (box12133_15_gram246_left.bind (run row12133Orientation.signs 32 0xb052b2a1a251ba41215050a9a095ba85b58454a150a1b5815481a05151a9b098509851a4903154b8b4819381a941a041b58051b8b198b09893849184908443814081a841)) = box12133_15_gram247_run0 := by decide +kernel

private def box12133_15_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram247_run0.bind (run row12133Orientation.signs 2 0xb052b2a1))).map Grid.toRows)
private def box12133_15_gram247_run32 : Option (Grid 12) := box12133_15_gram247_run32Rows.map Grid.ofRows
private theorem box12133_15_gram247_run32_eq : (box12133_15_gram247_run0.bind (run row12133Orientation.signs 2 0xb052b2a1)) = box12133_15_gram247_run32 := by decide +kernel

private theorem box12133_15_gram247_run : box12133_15_gram246_left.bind (run row12133Orientation.signs 34 0xb052b2a1a251ba41215050a9a095ba85b58454a150a1b5815481a05151a9b098509851a4903154b8b4819381a941a041b58051b8b198b09893849184908443814081a841) = box12133_15_gram247_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb052b2a1a251ba41215050a9a095ba85b58454a150a1b5815481a05151a9b098509851a4903154b8b4819381a941a041b58051b8b198b09893849184908443814081a841 box12133_15_gram247_run0_eq (box12133_15_gram247_run32_eq)

def box12133_15_gram247 : Tree 12 := .close 34 0xb052b2a1a251ba41215050a9a095ba85b58454a150a1b5815481a05151a9b098509851a4903154b8b4819381a941a041b58051b8b198b09893849184908443814081a841
private theorem box12133_15_gram247_checked : box12133_15_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram246_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram247_run (by decide +kernel)

private def box12133_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram246_right.bind (run row12133Orientation.signs 10 0x51a4518454a154b8b58151a4518354b8b498b198))).map Grid.toRows)
private def box12133_15_gram248_run0 : Option (Grid 12) := box12133_15_gram248_run0Rows.map Grid.ofRows
private theorem box12133_15_gram248_run0_eq : (box12133_15_gram246_right.bind (run row12133Orientation.signs 10 0x51a4518454a154b8b58151a4518354b8b498b198)) = box12133_15_gram248_run0 := by decide +kernel

private theorem box12133_15_gram248_run : box12133_15_gram246_right.bind (run row12133Orientation.signs 10 0x51a4518454a154b8b58151a4518354b8b498b198) = box12133_15_gram248_run0 :=
  box12133_15_gram248_run0_eq

def box12133_15_gram248 : Tree 12 := .close 10 0x51a4518454a154b8b58151a4518354b8b498b198
private theorem box12133_15_gram248_checked : box12133_15_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram246_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram248_run (by decide +kernel)

def box12133_15_gram246 : Tree 12 := .split 8 0xb580b098908190319384918443818031 4 8 (48582726188716) box12133_15_gram247 box12133_15_gram248
private theorem box12133_15_gram246_checked : box12133_15_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram238_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram246_run box12133_15_gram246_left_eq box12133_15_gram246_right_eq box12133_15_gram247_checked box12133_15_gram248_checked

def box12133_15_gram238 : Tree 12 := .split 0 0x0 1 8 (143719492372233) box12133_15_gram239 box12133_15_gram246
private theorem box12133_15_gram238_checked : box12133_15_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram220_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram238_run box12133_15_gram238_left_eq box12133_15_gram238_right_eq box12133_15_gram239_checked box12133_15_gram246_checked

def box12133_15_gram220 : Tree 12 := .split 1 0x9184 1 10 (97309804089540) box12133_15_gram221 box12133_15_gram238
private theorem box12133_15_gram220_checked : box12133_15_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram219_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram220_run box12133_15_gram220_left_eq box12133_15_gram220_right_eq box12133_15_gram221_checked box12133_15_gram238_checked

private def box12133_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram219_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_15_gram249_run0 : Option (Grid 12) := box12133_15_gram249_run0Rows.map Grid.ofRows
private theorem box12133_15_gram249_run0_eq : (box12133_15_gram219_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_15_gram249_run0 := by decide +kernel

private theorem box12133_15_gram249_run : box12133_15_gram219_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_15_gram249_run0 :=
  box12133_15_gram249_run0_eq

private def box12133_15_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram249_run0 0 0 1 10 (97309804089540) false).map Grid.toRows)
private def box12133_15_gram249_left : Option (Grid 12) := box12133_15_gram249_leftRows.map Grid.ofRows
private theorem box12133_15_gram249_left_eq : splitChild? row12133Orientation.signs box12133_15_gram249_run0 0 0 1 10 (97309804089540) false = box12133_15_gram249_left := by decide +kernel

private def box12133_15_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram249_run0 0 0 1 10 (97309804089540) true).map Grid.toRows)
private def box12133_15_gram249_right : Option (Grid 12) := box12133_15_gram249_rightRows.map Grid.ofRows
private theorem box12133_15_gram249_right_eq : splitChild? row12133Orientation.signs box12133_15_gram249_run0 0 0 1 10 (97309804089540) true = box12133_15_gram249_right := by decide +kernel

private theorem box12133_15_gram250_run : box12133_15_gram249_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram249_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram249_left

private def box12133_15_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram249_left 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram250_left : Option (Grid 12) := box12133_15_gram250_leftRows.map Grid.ofRows
private theorem box12133_15_gram250_left_eq : splitChild? row12133Orientation.signs box12133_15_gram249_left 0 0 1 8 (143719492372233) false = box12133_15_gram250_left := by decide +kernel

private def box12133_15_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram249_left 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram250_right : Option (Grid 12) := box12133_15_gram250_rightRows.map Grid.ofRows
private theorem box12133_15_gram250_right_eq : splitChild? row12133Orientation.signs box12133_15_gram249_left 0 0 1 8 (143719492372233) true = box12133_15_gram250_right := by decide +kernel

private def box12133_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram250_left.bind (run row12133Orientation.signs 10 0x9031b5804210ba8493849184b084438140818031))).map Grid.toRows)
private def box12133_15_gram251_run0 : Option (Grid 12) := box12133_15_gram251_run0Rows.map Grid.ofRows
private theorem box12133_15_gram251_run0_eq : (box12133_15_gram250_left.bind (run row12133Orientation.signs 10 0x9031b5804210ba8493849184b084438140818031)) = box12133_15_gram251_run0 := by decide +kernel

private theorem box12133_15_gram251_run : box12133_15_gram250_left.bind (run row12133Orientation.signs 10 0x9031b5804210ba8493849184b084438140818031) = box12133_15_gram251_run0 :=
  box12133_15_gram251_run0_eq

private def box12133_15_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram251_run0 0 0 4 8 (85995434658944) false).map Grid.toRows)
private def box12133_15_gram251_left : Option (Grid 12) := box12133_15_gram251_leftRows.map Grid.ofRows
private theorem box12133_15_gram251_left_eq : splitChild? row12133Orientation.signs box12133_15_gram251_run0 0 0 4 8 (85995434658944) false = box12133_15_gram251_left := by decide +kernel

private def box12133_15_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram251_run0 0 0 4 8 (85995434658944) true).map Grid.toRows)
private def box12133_15_gram251_right : Option (Grid 12) := box12133_15_gram251_rightRows.map Grid.ofRows
private theorem box12133_15_gram251_right_eq : splitChild? row12133Orientation.signs box12133_15_gram251_run0 0 0 4 8 (85995434658944) true = box12133_15_gram251_right := by decide +kernel

private def box12133_15_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram251_left.bind (run row12133Orientation.signs 26 0xb08440b3b062b2a1a2512130ba8551a460b3ba41324054b8b59842a5b384b184b084958054b8b498b1985198918490844381a841))).map Grid.toRows)
private def box12133_15_gram252_run0 : Option (Grid 12) := box12133_15_gram252_run0Rows.map Grid.ofRows
private theorem box12133_15_gram252_run0_eq : (box12133_15_gram251_left.bind (run row12133Orientation.signs 26 0xb08440b3b062b2a1a2512130ba8551a460b3ba41324054b8b59842a5b384b184b084958054b8b498b1985198918490844381a841)) = box12133_15_gram252_run0 := by decide +kernel

private theorem box12133_15_gram252_run : box12133_15_gram251_left.bind (run row12133Orientation.signs 26 0xb08440b3b062b2a1a2512130ba8551a460b3ba41324054b8b59842a5b384b184b084958054b8b498b1985198918490844381a841) = box12133_15_gram252_run0 :=
  box12133_15_gram252_run0_eq

def box12133_15_gram252 : Tree 12 := .close 26 0xb08440b3b062b2a1a2512130ba8551a460b3ba41324054b8b59842a5b384b184b084958054b8b498b1985198918490844381a841
private theorem box12133_15_gram252_checked : box12133_15_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram251_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram252_run (by decide +kernel)

private def box12133_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram251_right.bind (run row12133Orientation.signs 31 0x932121b02130b120b210321092b882b521b5829551a4b243b0529231324054b8b5985198b084958092804250421054b8b498b19850989384918490844081))).map Grid.toRows)
private def box12133_15_gram253_run0 : Option (Grid 12) := box12133_15_gram253_run0Rows.map Grid.ofRows
private theorem box12133_15_gram253_run0_eq : (box12133_15_gram251_right.bind (run row12133Orientation.signs 31 0x932121b02130b120b210321092b882b521b5829551a4b243b0529231324054b8b5985198b084958092804250421054b8b498b19850989384918490844081)) = box12133_15_gram253_run0 := by decide +kernel

private theorem box12133_15_gram253_run : box12133_15_gram251_right.bind (run row12133Orientation.signs 31 0x932121b02130b120b210321092b882b521b5829551a4b243b0529231324054b8b5985198b084958092804250421054b8b498b19850989384918490844081) = box12133_15_gram253_run0 :=
  box12133_15_gram253_run0_eq

def box12133_15_gram253 : Tree 12 := .close 31 0x932121b02130b120b210321092b882b521b5829551a4b243b0529231324054b8b5985198b084958092804250421054b8b498b19850989384918490844081
private theorem box12133_15_gram253_checked : box12133_15_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram251_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram253_run (by decide +kernel)

def box12133_15_gram251 : Tree 12 := .split 10 0x9031b5804210ba8493849184b084438140818031 4 8 (85995434658944) box12133_15_gram252 box12133_15_gram253
private theorem box12133_15_gram251_checked : box12133_15_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram250_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram251_run box12133_15_gram251_left_eq box12133_15_gram251_right_eq box12133_15_gram252_checked box12133_15_gram253_checked

private def box12133_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram250_right.bind (run row12133Orientation.signs 9 0x9031b580ba8493849184b084438140818031))).map Grid.toRows)
private def box12133_15_gram254_run0 : Option (Grid 12) := box12133_15_gram254_run0Rows.map Grid.ofRows
private theorem box12133_15_gram254_run0_eq : (box12133_15_gram250_right.bind (run row12133Orientation.signs 9 0x9031b580ba8493849184b084438140818031)) = box12133_15_gram254_run0 := by decide +kernel

private theorem box12133_15_gram254_run : box12133_15_gram250_right.bind (run row12133Orientation.signs 9 0x9031b580ba8493849184b084438140818031) = box12133_15_gram254_run0 :=
  box12133_15_gram254_run0_eq

private def box12133_15_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram254_run0 0 0 4 8 (85995434658944) false).map Grid.toRows)
private def box12133_15_gram254_left : Option (Grid 12) := box12133_15_gram254_leftRows.map Grid.ofRows
private theorem box12133_15_gram254_left_eq : splitChild? row12133Orientation.signs box12133_15_gram254_run0 0 0 4 8 (85995434658944) false = box12133_15_gram254_left := by decide +kernel

private def box12133_15_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram254_run0 0 0 4 8 (85995434658944) true).map Grid.toRows)
private def box12133_15_gram254_right : Option (Grid 12) := box12133_15_gram254_rightRows.map Grid.ofRows
private theorem box12133_15_gram254_right_eq : splitChild? row12133Orientation.signs box12133_15_gram254_run0 0 0 4 8 (85995434658944) true = box12133_15_gram254_right := by decide +kernel

private def box12133_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram254_left.bind (run row12133Orientation.signs 29 0xa2b1a2512130321021b5b1a451a4b5a1b2a1a25154b8ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba859384b0844381a841))).map Grid.toRows)
private def box12133_15_gram255_run0 : Option (Grid 12) := box12133_15_gram255_run0Rows.map Grid.ofRows
private theorem box12133_15_gram255_run0_eq : (box12133_15_gram254_left.bind (run row12133Orientation.signs 29 0xa2b1a2512130321021b5b1a451a4b5a1b2a1a25154b8ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba859384b0844381a841)) = box12133_15_gram255_run0 := by decide +kernel

private theorem box12133_15_gram255_run : box12133_15_gram254_left.bind (run row12133Orientation.signs 29 0xa2b1a2512130321021b5b1a451a4b5a1b2a1a25154b8ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba859384b0844381a841) = box12133_15_gram255_run0 :=
  box12133_15_gram255_run0_eq

def box12133_15_gram255 : Tree 12 := .close 29 0xa2b1a2512130321021b5b1a451a4b5a1b2a1a25154b8ba8551a4b5a1ba4154b851a4b1845183b58054b8b4985398b198ba859384b0844381a841
private theorem box12133_15_gram255_checked : box12133_15_gram255.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram254_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram255_run (by decide +kernel)

private def box12133_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram254_right.bind (run row12133Orientation.signs 31 0xb1a4a1b2b1a2a2b1b2a1ba51a251ba412130321021b5b1a451a4b243425054b8b5985198ba859580b540421054b8b498b198509891849084b0434081a841))).map Grid.toRows)
private def box12133_15_gram256_run0 : Option (Grid 12) := box12133_15_gram256_run0Rows.map Grid.ofRows
private theorem box12133_15_gram256_run0_eq : (box12133_15_gram254_right.bind (run row12133Orientation.signs 31 0xb1a4a1b2b1a2a2b1b2a1ba51a251ba412130321021b5b1a451a4b243425054b8b5985198ba859580b540421054b8b498b198509891849084b0434081a841)) = box12133_15_gram256_run0 := by decide +kernel

private theorem box12133_15_gram256_run : box12133_15_gram254_right.bind (run row12133Orientation.signs 31 0xb1a4a1b2b1a2a2b1b2a1ba51a251ba412130321021b5b1a451a4b243425054b8b5985198ba859580b540421054b8b498b198509891849084b0434081a841) = box12133_15_gram256_run0 :=
  box12133_15_gram256_run0_eq

def box12133_15_gram256 : Tree 12 := .close 31 0xb1a4a1b2b1a2a2b1b2a1ba51a251ba412130321021b5b1a451a4b243425054b8b5985198ba859580b540421054b8b498b198509891849084b0434081a841
private theorem box12133_15_gram256_checked : box12133_15_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram254_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram256_run (by decide +kernel)

def box12133_15_gram254 : Tree 12 := .split 9 0x9031b580ba8493849184b084438140818031 4 8 (85995434658944) box12133_15_gram255 box12133_15_gram256
private theorem box12133_15_gram254_checked : box12133_15_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram250_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram254_run box12133_15_gram254_left_eq box12133_15_gram254_right_eq box12133_15_gram255_checked box12133_15_gram256_checked

def box12133_15_gram250 : Tree 12 := .split 0 0x0 1 8 (143719492372233) box12133_15_gram251 box12133_15_gram254
private theorem box12133_15_gram250_checked : box12133_15_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram249_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram250_run box12133_15_gram250_left_eq box12133_15_gram250_right_eq box12133_15_gram251_checked box12133_15_gram254_checked

private theorem box12133_15_gram257_run : box12133_15_gram249_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram249_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram249_right

private def box12133_15_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram249_right 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram257_left : Option (Grid 12) := box12133_15_gram257_leftRows.map Grid.ofRows
private theorem box12133_15_gram257_left_eq : splitChild? row12133Orientation.signs box12133_15_gram249_right 0 0 1 8 (143719492372233) false = box12133_15_gram257_left := by decide +kernel

private def box12133_15_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram249_right 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram257_right : Option (Grid 12) := box12133_15_gram257_rightRows.map Grid.ofRows
private theorem box12133_15_gram257_right_eq : splitChild? row12133Orientation.signs box12133_15_gram249_right 0 0 1 8 (143719492372233) true = box12133_15_gram257_right := by decide +kernel

private def box12133_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram257_left.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031))).map Grid.toRows)
private def box12133_15_gram258_run0 : Option (Grid 12) := box12133_15_gram258_run0Rows.map Grid.ofRows
private theorem box12133_15_gram258_run0_eq : (box12133_15_gram257_left.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031)) = box12133_15_gram258_run0 := by decide +kernel

private theorem box12133_15_gram258_run : box12133_15_gram257_left.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031) = box12133_15_gram258_run0 :=
  box12133_15_gram258_run0_eq

private def box12133_15_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram258_run0 0 0 4 8 (85995434658944) false).map Grid.toRows)
private def box12133_15_gram258_left : Option (Grid 12) := box12133_15_gram258_leftRows.map Grid.ofRows
private theorem box12133_15_gram258_left_eq : splitChild? row12133Orientation.signs box12133_15_gram258_run0 0 0 4 8 (85995434658944) false = box12133_15_gram258_left := by decide +kernel

private def box12133_15_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram258_run0 0 0 4 8 (85995434658944) true).map Grid.toRows)
private def box12133_15_gram258_right : Option (Grid 12) := box12133_15_gram258_rightRows.map Grid.ofRows
private theorem box12133_15_gram258_right_eq : splitChild? row12133Orientation.signs box12133_15_gram258_run0 0 0 4 8 (85995434658944) true = box12133_15_gram258_right := by decide +kernel

private def box12133_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram258_left.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841))).map Grid.toRows)
private def box12133_15_gram259_run0 : Option (Grid 12) := box12133_15_gram259_run0Rows.map Grid.ofRows
private theorem box12133_15_gram259_run0_eq : (box12133_15_gram258_left.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841)) = box12133_15_gram259_run0 := by decide +kernel

private theorem box12133_15_gram259_run : box12133_15_gram258_left.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841) = box12133_15_gram259_run0 :=
  box12133_15_gram259_run0_eq

def box12133_15_gram259 : Tree 12 := .close 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841
private theorem box12133_15_gram259_checked : box12133_15_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram258_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram259_run (by decide +kernel)

private def box12133_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram258_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841))).map Grid.toRows)
private def box12133_15_gram260_run0 : Option (Grid 12) := box12133_15_gram260_run0Rows.map Grid.ofRows
private theorem box12133_15_gram260_run0_eq : (box12133_15_gram258_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841)) = box12133_15_gram260_run0 := by decide +kernel

private theorem box12133_15_gram260_run : box12133_15_gram258_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841) = box12133_15_gram260_run0 :=
  box12133_15_gram260_run0_eq

def box12133_15_gram260 : Tree 12 := .close 11 0xa072a2b172b1b2a1ba41b731b1a4b498ba85b184a841
private theorem box12133_15_gram260_checked : box12133_15_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram258_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram260_run (by decide +kernel)

def box12133_15_gram258 : Tree 12 := .split 5 0xb580ba84b08440818031 4 8 (85995434658944) box12133_15_gram259 box12133_15_gram260
private theorem box12133_15_gram258_checked : box12133_15_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram257_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram258_run box12133_15_gram258_left_eq box12133_15_gram258_right_eq box12133_15_gram259_checked box12133_15_gram260_checked

private def box12133_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram257_right.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031))).map Grid.toRows)
private def box12133_15_gram261_run0 : Option (Grid 12) := box12133_15_gram261_run0Rows.map Grid.ofRows
private theorem box12133_15_gram261_run0_eq : (box12133_15_gram257_right.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031)) = box12133_15_gram261_run0 := by decide +kernel

private theorem box12133_15_gram261_run : box12133_15_gram257_right.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031) = box12133_15_gram261_run0 :=
  box12133_15_gram261_run0_eq

private def box12133_15_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram261_run0 0 0 4 8 (85995434658944) false).map Grid.toRows)
private def box12133_15_gram261_left : Option (Grid 12) := box12133_15_gram261_leftRows.map Grid.ofRows
private theorem box12133_15_gram261_left_eq : splitChild? row12133Orientation.signs box12133_15_gram261_run0 0 0 4 8 (85995434658944) false = box12133_15_gram261_left := by decide +kernel

private def box12133_15_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram261_run0 0 0 4 8 (85995434658944) true).map Grid.toRows)
private def box12133_15_gram261_right : Option (Grid 12) := box12133_15_gram261_rightRows.map Grid.ofRows
private theorem box12133_15_gram261_right_eq : splitChild? row12133Orientation.signs box12133_15_gram261_run0 0 0 4 8 (85995434658944) true = box12133_15_gram261_right := by decide +kernel

private def box12133_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram261_left.bind (run row12133Orientation.signs 25 0xb052b2a1b5815081a251ba41b03151a991b851b85098b1a451a4b384b1849084a941903154b8b498ba85938491844381a841))).map Grid.toRows)
private def box12133_15_gram262_run0 : Option (Grid 12) := box12133_15_gram262_run0Rows.map Grid.ofRows
private theorem box12133_15_gram262_run0_eq : (box12133_15_gram261_left.bind (run row12133Orientation.signs 25 0xb052b2a1b5815081a251ba41b03151a991b851b85098b1a451a4b384b1849084a941903154b8b498ba85938491844381a841)) = box12133_15_gram262_run0 := by decide +kernel

private theorem box12133_15_gram262_run : box12133_15_gram261_left.bind (run row12133Orientation.signs 25 0xb052b2a1b5815081a251ba41b03151a991b851b85098b1a451a4b384b1849084a941903154b8b498ba85938491844381a841) = box12133_15_gram262_run0 :=
  box12133_15_gram262_run0_eq

def box12133_15_gram262 : Tree 12 := .close 25 0xb052b2a1b5815081a251ba41b03151a991b851b85098b1a451a4b384b1849084a941903154b8b498ba85938491844381a841
private theorem box12133_15_gram262_checked : box12133_15_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram261_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram262_run (by decide +kernel)

private def box12133_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram261_right.bind (run row12133Orientation.signs 12 0xa072a2b172b1b271ba41b731a1b4b1a4b498ba85b184a841))).map Grid.toRows)
private def box12133_15_gram263_run0 : Option (Grid 12) := box12133_15_gram263_run0Rows.map Grid.ofRows
private theorem box12133_15_gram263_run0_eq : (box12133_15_gram261_right.bind (run row12133Orientation.signs 12 0xa072a2b172b1b271ba41b731a1b4b1a4b498ba85b184a841)) = box12133_15_gram263_run0 := by decide +kernel

private theorem box12133_15_gram263_run : box12133_15_gram261_right.bind (run row12133Orientation.signs 12 0xa072a2b172b1b271ba41b731a1b4b1a4b498ba85b184a841) = box12133_15_gram263_run0 :=
  box12133_15_gram263_run0_eq

def box12133_15_gram263 : Tree 12 := .close 12 0xa072a2b172b1b271ba41b731a1b4b1a4b498ba85b184a841
private theorem box12133_15_gram263_checked : box12133_15_gram263.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram261_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram263_run (by decide +kernel)

def box12133_15_gram261 : Tree 12 := .split 5 0xb580ba84b08440818031 4 8 (85995434658944) box12133_15_gram262 box12133_15_gram263
private theorem box12133_15_gram261_checked : box12133_15_gram261.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram257_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram261_run box12133_15_gram261_left_eq box12133_15_gram261_right_eq box12133_15_gram262_checked box12133_15_gram263_checked

def box12133_15_gram257 : Tree 12 := .split 0 0x0 1 8 (143719492372233) box12133_15_gram258 box12133_15_gram261
private theorem box12133_15_gram257_checked : box12133_15_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram249_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram257_run box12133_15_gram257_left_eq box12133_15_gram257_right_eq box12133_15_gram258_checked box12133_15_gram261_checked

def box12133_15_gram249 : Tree 12 := .split 1 0xb498 1 10 (97309804089540) box12133_15_gram250 box12133_15_gram257
private theorem box12133_15_gram249_checked : box12133_15_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram219_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram249_run box12133_15_gram249_left_eq box12133_15_gram249_right_eq box12133_15_gram250_checked box12133_15_gram257_checked

def box12133_15_gram219 : Tree 12 := .split 0 0x0 4 8 (67289080423830) box12133_15_gram220 box12133_15_gram249
theorem box12133_15_gram219_checked : box12133_15_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram218_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram219_run box12133_15_gram219_left_eq box12133_15_gram219_right_eq box12133_15_gram220_checked box12133_15_gram249_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
