module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_13_gram197_run : box12133_13_gram196_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram196_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram196_left

private def box12133_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram196_left 0 0 4 8 (65394931767721) false).map Grid.toRows)
private def box12133_13_gram197_left : Option (Grid 12) := box12133_13_gram197_leftRows.map Grid.ofRows
private theorem box12133_13_gram197_left_eq : splitChild? row12133Orientation.signs box12133_13_gram196_left 0 0 4 8 (65394931767721) false = box12133_13_gram197_left := by decide +kernel

private def box12133_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram196_left 0 0 4 8 (65394931767721) true).map Grid.toRows)
private def box12133_13_gram197_right : Option (Grid 12) := box12133_13_gram197_rightRows.map Grid.ofRows
private theorem box12133_13_gram197_right_eq : splitChild? row12133Orientation.signs box12133_13_gram196_left 0 0 4 8 (65394931767721) true = box12133_13_gram197_right := by decide +kernel

private def box12133_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram197_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_13_gram198_run0 : Option (Grid 12) := box12133_13_gram198_run0Rows.map Grid.ofRows
private theorem box12133_13_gram198_run0_eq : (box12133_13_gram197_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_13_gram198_run0 := by decide +kernel

private theorem box12133_13_gram198_run : box12133_13_gram197_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_13_gram198_run0 :=
  box12133_13_gram198_run0_eq

private def box12133_13_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram198_run0 0 0 1 10 (95661427252294) false).map Grid.toRows)
private def box12133_13_gram198_left : Option (Grid 12) := box12133_13_gram198_leftRows.map Grid.ofRows
private theorem box12133_13_gram198_left_eq : splitChild? row12133Orientation.signs box12133_13_gram198_run0 0 0 1 10 (95661427252294) false = box12133_13_gram198_left := by decide +kernel

private def box12133_13_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram198_run0 0 0 1 10 (95661427252294) true).map Grid.toRows)
private def box12133_13_gram198_right : Option (Grid 12) := box12133_13_gram198_rightRows.map Grid.ofRows
private theorem box12133_13_gram198_right_eq : splitChild? row12133Orientation.signs box12133_13_gram198_run0 0 0 1 10 (95661427252294) true = box12133_13_gram198_right := by decide +kernel

private theorem box12133_13_gram199_run : box12133_13_gram198_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram198_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram198_left

private def box12133_13_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram198_left 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram199_left : Option (Grid 12) := box12133_13_gram199_leftRows.map Grid.ofRows
private theorem box12133_13_gram199_left_eq : splitChild? row12133Orientation.signs box12133_13_gram198_left 0 0 1 8 (142481401950508) false = box12133_13_gram199_left := by decide +kernel

private def box12133_13_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram198_left 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram199_right : Option (Grid 12) := box12133_13_gram199_rightRows.map Grid.ofRows
private theorem box12133_13_gram199_right_eq : splitChild? row12133Orientation.signs box12133_13_gram198_left 0 0 1 8 (142481401950508) true = box12133_13_gram199_right := by decide +kernel

private def box12133_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram199_left.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384938143818031))).map Grid.toRows)
private def box12133_13_gram200_run0 : Option (Grid 12) := box12133_13_gram200_run0Rows.map Grid.ofRows
private theorem box12133_13_gram200_run0_eq : (box12133_13_gram199_left.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384938143818031)) = box12133_13_gram200_run0 := by decide +kernel

private theorem box12133_13_gram200_run : box12133_13_gram199_left.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384938143818031) = box12133_13_gram200_run0 :=
  box12133_13_gram200_run0_eq

private def box12133_13_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram200_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram200_left : Option (Grid 12) := box12133_13_gram200_leftRows.map Grid.ofRows
private theorem box12133_13_gram200_left_eq : splitChild? row12133Orientation.signs box12133_13_gram200_run0 0 0 4 8 (46538611935024) false = box12133_13_gram200_left := by decide +kernel

private def box12133_13_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram200_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram200_right : Option (Grid 12) := box12133_13_gram200_rightRows.map Grid.ofRows
private theorem box12133_13_gram200_right_eq : splitChild? row12133Orientation.signs box12133_13_gram200_run0 0 0 4 8 (46538611935024) true = box12133_13_gram200_right := by decide +kernel

private def box12133_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram200_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081))).map Grid.toRows)
private def box12133_13_gram201_run0 : Option (Grid 12) := box12133_13_gram201_run0Rows.map Grid.ofRows
private theorem box12133_13_gram201_run0_eq : (box12133_13_gram200_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081)) = box12133_13_gram201_run0 := by decide +kernel

private theorem box12133_13_gram201_run : box12133_13_gram200_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081) = box12133_13_gram201_run0 :=
  box12133_13_gram201_run0_eq

private def box12133_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram201_run0 0 0 1 10 (84331571393966) false).map Grid.toRows)
private def box12133_13_gram201_left : Option (Grid 12) := box12133_13_gram201_leftRows.map Grid.ofRows
private theorem box12133_13_gram201_left_eq : splitChild? row12133Orientation.signs box12133_13_gram201_run0 0 0 1 10 (84331571393966) false = box12133_13_gram201_left := by decide +kernel

private def box12133_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram201_run0 0 0 1 10 (84331571393966) true).map Grid.toRows)
private def box12133_13_gram201_right : Option (Grid 12) := box12133_13_gram201_rightRows.map Grid.ofRows
private theorem box12133_13_gram201_right_eq : splitChild? row12133Orientation.signs box12133_13_gram201_run0 0 0 1 10 (84331571393966) true = box12133_13_gram201_right := by decide +kernel

private def box12133_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram201_left.bind (run row12133Orientation.signs 6 0x51a9ba8542a1a941a841a041))).map Grid.toRows)
private def box12133_13_gram202_run0 : Option (Grid 12) := box12133_13_gram202_run0Rows.map Grid.ofRows
private theorem box12133_13_gram202_run0_eq : (box12133_13_gram201_left.bind (run row12133Orientation.signs 6 0x51a9ba8542a1a941a841a041)) = box12133_13_gram202_run0 := by decide +kernel

private theorem box12133_13_gram202_run : box12133_13_gram201_left.bind (run row12133Orientation.signs 6 0x51a9ba8542a1a941a841a041) = box12133_13_gram202_run0 :=
  box12133_13_gram202_run0_eq

private def box12133_13_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram202_run0 0 0 1 8 (131401637969664) false).map Grid.toRows)
private def box12133_13_gram202_left : Option (Grid 12) := box12133_13_gram202_leftRows.map Grid.ofRows
private theorem box12133_13_gram202_left_eq : splitChild? row12133Orientation.signs box12133_13_gram202_run0 0 0 1 8 (131401637969664) false = box12133_13_gram202_left := by decide +kernel

private def box12133_13_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram202_run0 0 0 1 8 (131401637969664) true).map Grid.toRows)
private def box12133_13_gram202_right : Option (Grid 12) := box12133_13_gram202_rightRows.map Grid.ofRows
private theorem box12133_13_gram202_right_eq : splitChild? row12133Orientation.signs box12133_13_gram202_run0 0 0 1 8 (131401637969664) true = box12133_13_gram202_right := by decide +kernel

private def box12133_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram202_left.bind (run row12133Orientation.signs 32 0x821082a521a5a2b1a2b02130321021bab098ba85a285a085824350b2b052b5a1b2a13240421050a990b8ba85b052b5a1b2a142a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b0985098438190814081a8418031))).map Grid.toRows)
private def box12133_13_gram203_run0 : Option (Grid 12) := box12133_13_gram203_run0Rows.map Grid.ofRows
private theorem box12133_13_gram203_run0_eq : (box12133_13_gram202_left.bind (run row12133Orientation.signs 32 0x821082a521a5a2b1a2b02130321021bab098ba85a285a085824350b2b052b5a1b2a13240421050a990b8ba85b052b5a1b2a142a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b0985098438190814081a8418031)) = box12133_13_gram203_run0 := by decide +kernel

private def box12133_13_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram203_run0.bind (run row12133Orientation.signs 13 0x821082a521a5a2b1a2b02130321021bab098ba85a285a0858243))).map Grid.toRows)
private def box12133_13_gram203_run32 : Option (Grid 12) := box12133_13_gram203_run32Rows.map Grid.ofRows
private theorem box12133_13_gram203_run32_eq : (box12133_13_gram203_run0.bind (run row12133Orientation.signs 13 0x821082a521a5a2b1a2b02130321021bab098ba85a285a0858243)) = box12133_13_gram203_run32 := by decide +kernel

private theorem box12133_13_gram203_run : box12133_13_gram202_left.bind (run row12133Orientation.signs 45 0x821082a521a5a2b1a2b02130321021bab098ba85a285a085824350b2b052b5a1b2a13240421050a990b8ba85b052b5a1b2a142a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b0985098438190814081a8418031) = box12133_13_gram203_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0x821082a521a5a2b1a2b02130321021bab098ba85a285a085824350b2b052b5a1b2a13240421050a990b8ba85b052b5a1b2a142a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b0985098438190814081a8418031 box12133_13_gram203_run0_eq (box12133_13_gram203_run32_eq)

def box12133_13_gram203 : Tree 12 := .close 45 0x821082a521a5a2b1a2b02130321021bab098ba85a285a085824350b2b052b5a1b2a13240421050a990b8ba85b052b5a1b2a142a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b0985098438190814081a8418031
private theorem box12133_13_gram203_checked : box12133_13_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram202_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram203_run (by decide +kernel)

private def box12133_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram202_right.bind (run row12133Orientation.signs 32 0xa052a2b1a0b1ba41a2b0b1802130321021ba50a9a095ba8550b2b052b5a1b2a150a1ba81b481a251a941a041a89051b8b198b0985098ba859184b5a1ba81a08190814081a8418031))).map Grid.toRows)
private def box12133_13_gram204_run0 : Option (Grid 12) := box12133_13_gram204_run0Rows.map Grid.ofRows
private theorem box12133_13_gram204_run0_eq : (box12133_13_gram202_right.bind (run row12133Orientation.signs 32 0xa052a2b1a0b1ba41a2b0b1802130321021ba50a9a095ba8550b2b052b5a1b2a150a1ba81b481a251a941a041a89051b8b198b0985098ba859184b5a1ba81a08190814081a8418031)) = box12133_13_gram204_run0 := by decide +kernel

private def box12133_13_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram204_run0.bind (run row12133Orientation.signs 4 0xa052a2b1a0b1ba41))).map Grid.toRows)
private def box12133_13_gram204_run32 : Option (Grid 12) := box12133_13_gram204_run32Rows.map Grid.ofRows
private theorem box12133_13_gram204_run32_eq : (box12133_13_gram204_run0.bind (run row12133Orientation.signs 4 0xa052a2b1a0b1ba41)) = box12133_13_gram204_run32 := by decide +kernel

private theorem box12133_13_gram204_run : box12133_13_gram202_right.bind (run row12133Orientation.signs 36 0xa052a2b1a0b1ba41a2b0b1802130321021ba50a9a095ba8550b2b052b5a1b2a150a1ba81b481a251a941a041a89051b8b198b0985098ba859184b5a1ba81a08190814081a8418031) = box12133_13_gram204_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xa052a2b1a0b1ba41a2b0b1802130321021ba50a9a095ba8550b2b052b5a1b2a150a1ba81b481a251a941a041a89051b8b198b0985098ba859184b5a1ba81a08190814081a8418031 box12133_13_gram204_run0_eq (box12133_13_gram204_run32_eq)

def box12133_13_gram204 : Tree 12 := .close 36 0xa052a2b1a0b1ba41a2b0b1802130321021ba50a9a095ba8550b2b052b5a1b2a150a1ba81b481a251a941a041a89051b8b198b0985098ba859184b5a1ba81a08190814081a8418031
private theorem box12133_13_gram204_checked : box12133_13_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram202_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram204_run (by decide +kernel)

def box12133_13_gram202 : Tree 12 := .split 6 0x51a9ba8542a1a941a841a041 1 8 (131401637969664) box12133_13_gram203 box12133_13_gram204
private theorem box12133_13_gram202_checked : box12133_13_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram201_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram202_run box12133_13_gram202_left_eq box12133_13_gram202_right_eq box12133_13_gram203_checked box12133_13_gram204_checked

private def box12133_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram201_right.bind (run row12133Orientation.signs 10 0x54b8b5a1ba85b5a151a9ba85ba81a941a841a041))).map Grid.toRows)
private def box12133_13_gram205_run0 : Option (Grid 12) := box12133_13_gram205_run0Rows.map Grid.ofRows
private theorem box12133_13_gram205_run0_eq : (box12133_13_gram201_right.bind (run row12133Orientation.signs 10 0x54b8b5a1ba85b5a151a9ba85ba81a941a841a041)) = box12133_13_gram205_run0 := by decide +kernel

private theorem box12133_13_gram205_run : box12133_13_gram201_right.bind (run row12133Orientation.signs 10 0x54b8b5a1ba85b5a151a9ba85ba81a941a841a041) = box12133_13_gram205_run0 :=
  box12133_13_gram205_run0_eq

private def box12133_13_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram205_run0 0 0 1 8 (131401637969664) false).map Grid.toRows)
private def box12133_13_gram205_left : Option (Grid 12) := box12133_13_gram205_leftRows.map Grid.ofRows
private theorem box12133_13_gram205_left_eq : splitChild? row12133Orientation.signs box12133_13_gram205_run0 0 0 1 8 (131401637969664) false = box12133_13_gram205_left := by decide +kernel

private def box12133_13_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram205_run0 0 0 1 8 (131401637969664) true).map Grid.toRows)
private def box12133_13_gram205_right : Option (Grid 12) := box12133_13_gram205_rightRows.map Grid.ofRows
private theorem box12133_13_gram205_right_eq : splitChild? row12133Orientation.signs box12133_13_gram205_run0 0 0 1 8 (131401637969664) true = box12133_13_gram205_right := by decide +kernel

private def box12133_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram205_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1a251a2b0b180213050a990b8ba8551a4b052b5a1b2a1ba81a041a8403240421050a954b851b8b198b098509842a5ba859084b5a1ba814381a08190814081a8418031))).map Grid.toRows)
private def box12133_13_gram206_run0 : Option (Grid 12) := box12133_13_gram206_run0Rows.map Grid.ofRows
private theorem box12133_13_gram206_run0_eq : (box12133_13_gram205_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1a251a2b0b180213050a990b8ba8551a4b052b5a1b2a1ba81a041a8403240421050a954b851b8b198b098509842a5ba859084b5a1ba814381a08190814081a8418031)) = box12133_13_gram206_run0 := by decide +kernel

private def box12133_13_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram206_run0.bind (run row12133Orientation.signs 4 0xb052b5a1b2a1a251))).map Grid.toRows)
private def box12133_13_gram206_run32 : Option (Grid 12) := box12133_13_gram206_run32Rows.map Grid.ofRows
private theorem box12133_13_gram206_run32_eq : (box12133_13_gram206_run0.bind (run row12133Orientation.signs 4 0xb052b5a1b2a1a251)) = box12133_13_gram206_run32 := by decide +kernel

private theorem box12133_13_gram206_run : box12133_13_gram205_left.bind (run row12133Orientation.signs 36 0xb052b5a1b2a1a251a2b0b180213050a990b8ba8551a4b052b5a1b2a1ba81a041a8403240421050a954b851b8b198b098509842a5ba859084b5a1ba814381a08190814081a8418031) = box12133_13_gram206_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb052b5a1b2a1a251a2b0b180213050a990b8ba8551a4b052b5a1b2a1ba81a041a8403240421050a954b851b8b198b098509842a5ba859084b5a1ba814381a08190814081a8418031 box12133_13_gram206_run0_eq (box12133_13_gram206_run32_eq)

def box12133_13_gram206 : Tree 12 := .close 36 0xb052b5a1b2a1a251a2b0b180213050a990b8ba8551a4b052b5a1b2a1ba81a041a8403240421050a954b851b8b198b098509842a5ba859084b5a1ba814381a08190814081a8418031
private theorem box12133_13_gram206_checked : box12133_13_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram205_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram206_run (by decide +kernel)

private def box12133_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram205_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba85918490814081a8418031))).map Grid.toRows)
private def box12133_13_gram207_run0 : Option (Grid 12) := box12133_13_gram207_run0Rows.map Grid.ofRows
private theorem box12133_13_gram207_run0_eq : (box12133_13_gram205_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba85918490814081a8418031)) = box12133_13_gram207_run0 := by decide +kernel

private theorem box12133_13_gram207_run : box12133_13_gram205_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba85918490814081a8418031) = box12133_13_gram207_run0 :=
  box12133_13_gram207_run0_eq

def box12133_13_gram207 : Tree 12 := .close 16 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba85918490814081a8418031
private theorem box12133_13_gram207_checked : box12133_13_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram205_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram207_run (by decide +kernel)

def box12133_13_gram205 : Tree 12 := .split 10 0x54b8b5a1ba85b5a151a9ba85ba81a941a841a041 1 8 (131401637969664) box12133_13_gram206 box12133_13_gram207
private theorem box12133_13_gram205_checked : box12133_13_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram201_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram205_run box12133_13_gram205_left_eq box12133_13_gram205_right_eq box12133_13_gram206_checked box12133_13_gram207_checked

def box12133_13_gram201 : Tree 12 := .split 10 0x51a454b8b58051b8b498b198b098918490844081 1 10 (84331571393966) box12133_13_gram202 box12133_13_gram205
private theorem box12133_13_gram201_checked : box12133_13_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram200_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram201_run box12133_13_gram201_left_eq box12133_13_gram201_right_eq box12133_13_gram202_checked box12133_13_gram205_checked

private def box12133_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram200_right.bind (run row12133Orientation.signs 32 0xb052b2a1b5815081a2512130ba8551a4324054b842a5b5a154b8ba8551a4b184b0845183ba41b580421054b8b4985398b198b0985098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_13_gram208_run0 : Option (Grid 12) := box12133_13_gram208_run0Rows.map Grid.ofRows
private theorem box12133_13_gram208_run0_eq : (box12133_13_gram200_right.bind (run row12133Orientation.signs 32 0xb052b2a1b5815081a2512130ba8551a4324054b842a5b5a154b8ba8551a4b184b0845183ba41b580421054b8b4985398b198b0985098938491849084ba8143814081a841)) = box12133_13_gram208_run0 := by decide +kernel

private def box12133_13_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram208_run0.bind (run row12133Orientation.signs 2 0xb052b2a1))).map Grid.toRows)
private def box12133_13_gram208_run32 : Option (Grid 12) := box12133_13_gram208_run32Rows.map Grid.ofRows
private theorem box12133_13_gram208_run32_eq : (box12133_13_gram208_run0.bind (run row12133Orientation.signs 2 0xb052b2a1)) = box12133_13_gram208_run32 := by decide +kernel

private theorem box12133_13_gram208_run : box12133_13_gram200_right.bind (run row12133Orientation.signs 34 0xb052b2a1b5815081a2512130ba8551a4324054b842a5b5a154b8ba8551a4b184b0845183ba41b580421054b8b4985398b198b0985098938491849084ba8143814081a841) = box12133_13_gram208_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb052b2a1b5815081a2512130ba8551a4324054b842a5b5a154b8ba8551a4b184b0845183ba41b580421054b8b4985398b198b0985098938491849084ba8143814081a841 box12133_13_gram208_run0_eq (box12133_13_gram208_run32_eq)

def box12133_13_gram208 : Tree 12 := .close 34 0xb052b2a1b5815081a2512130ba8551a4324054b842a5b5a154b8ba8551a4b184b0845183ba41b580421054b8b4985398b198b0985098938491849084ba8143814081a841
private theorem box12133_13_gram208_checked : box12133_13_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram200_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram208_run (by decide +kernel)

def box12133_13_gram200 : Tree 12 := .split 9 0xb580b09890819031b1989384938143818031 4 8 (46538611935024) box12133_13_gram201 box12133_13_gram208
private theorem box12133_13_gram200_checked : box12133_13_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram199_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram200_run box12133_13_gram200_left_eq box12133_13_gram200_right_eq box12133_13_gram201_checked box12133_13_gram208_checked

private def box12133_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram199_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031))).map Grid.toRows)
private def box12133_13_gram209_run0 : Option (Grid 12) := box12133_13_gram209_run0Rows.map Grid.ofRows
private theorem box12133_13_gram209_run0_eq : (box12133_13_gram199_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031)) = box12133_13_gram209_run0 := by decide +kernel

private theorem box12133_13_gram209_run : box12133_13_gram199_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031) = box12133_13_gram209_run0 :=
  box12133_13_gram209_run0_eq

private def box12133_13_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram209_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram209_left : Option (Grid 12) := box12133_13_gram209_leftRows.map Grid.ofRows
private theorem box12133_13_gram209_left_eq : splitChild? row12133Orientation.signs box12133_13_gram209_run0 0 0 4 8 (46538611935024) false = box12133_13_gram209_left := by decide +kernel

private def box12133_13_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram209_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram209_right : Option (Grid 12) := box12133_13_gram209_rightRows.map Grid.ofRows
private theorem box12133_13_gram209_right_eq : splitChild? row12133Orientation.signs box12133_13_gram209_run0 0 0 4 8 (46538611935024) true = box12133_13_gram209_right := by decide +kernel

private def box12133_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram209_left.bind (run row12133Orientation.signs 17 0x51a9509851a45183903154b85398b4819381a941b580b198b0989384918490844081))).map Grid.toRows)
private def box12133_13_gram210_run0 : Option (Grid 12) := box12133_13_gram210_run0Rows.map Grid.ofRows
private theorem box12133_13_gram210_run0_eq : (box12133_13_gram209_left.bind (run row12133Orientation.signs 17 0x51a9509851a45183903154b85398b4819381a941b580b198b0989384918490844081)) = box12133_13_gram210_run0 := by decide +kernel

private theorem box12133_13_gram210_run : box12133_13_gram209_left.bind (run row12133Orientation.signs 17 0x51a9509851a45183903154b85398b4819381a941b580b198b0989384918490844081) = box12133_13_gram210_run0 :=
  box12133_13_gram210_run0_eq

private def box12133_13_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram210_run0 0 0 1 10 (84331571393966) false).map Grid.toRows)
private def box12133_13_gram210_left : Option (Grid 12) := box12133_13_gram210_leftRows.map Grid.ofRows
private theorem box12133_13_gram210_left_eq : splitChild? row12133Orientation.signs box12133_13_gram210_run0 0 0 1 10 (84331571393966) false = box12133_13_gram210_left := by decide +kernel

private def box12133_13_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram210_run0 0 0 1 10 (84331571393966) true).map Grid.toRows)
private def box12133_13_gram210_right : Option (Grid 12) := box12133_13_gram210_rightRows.map Grid.ofRows
private theorem box12133_13_gram210_right_eq : splitChild? row12133Orientation.signs box12133_13_gram210_run0 0 0 1 10 (84331571393966) true = box12133_13_gram210_right := by decide +kernel

private def box12133_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram210_left.bind (run row12133Orientation.signs 23 0x80b990b8b052b2a1a2512130321021baba85b58454a1b581a251a89051a950a9a09550a1ba81a051a941a841a041))).map Grid.toRows)
private def box12133_13_gram211_run0 : Option (Grid 12) := box12133_13_gram211_run0Rows.map Grid.ofRows
private theorem box12133_13_gram211_run0_eq : (box12133_13_gram210_left.bind (run row12133Orientation.signs 23 0x80b990b8b052b2a1a2512130321021baba85b58454a1b581a251a89051a950a9a09550a1ba81a051a941a841a041)) = box12133_13_gram211_run0 := by decide +kernel

private theorem box12133_13_gram211_run : box12133_13_gram210_left.bind (run row12133Orientation.signs 23 0x80b990b8b052b2a1a2512130321021baba85b58454a1b581a251a89051a950a9a09550a1ba81a051a941a841a041) = box12133_13_gram211_run0 :=
  box12133_13_gram211_run0_eq

def box12133_13_gram211 : Tree 12 := .close 23 0x80b990b8b052b2a1a2512130321021baba85b58454a1b581a251a89051a950a9a09550a1ba81a051a941a841a041
private theorem box12133_13_gram211_checked : box12133_13_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram210_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram211_run (by decide +kernel)

private def box12133_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram210_right.bind (run row12133Orientation.signs 10 0xb052b2a1b5815081a25151a9ba85ba81a941a841))).map Grid.toRows)
private def box12133_13_gram212_run0 : Option (Grid 12) := box12133_13_gram212_run0Rows.map Grid.ofRows
private theorem box12133_13_gram212_run0_eq : (box12133_13_gram210_right.bind (run row12133Orientation.signs 10 0xb052b2a1b5815081a25151a9ba85ba81a941a841)) = box12133_13_gram212_run0 := by decide +kernel

private theorem box12133_13_gram212_run : box12133_13_gram210_right.bind (run row12133Orientation.signs 10 0xb052b2a1b5815081a25151a9ba85ba81a941a841) = box12133_13_gram212_run0 :=
  box12133_13_gram212_run0_eq

def box12133_13_gram212 : Tree 12 := .close 10 0xb052b2a1b5815081a25151a9ba85ba81a941a841
private theorem box12133_13_gram212_checked : box12133_13_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram210_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram212_run (by decide +kernel)

def box12133_13_gram210 : Tree 12 := .split 17 0x51a9509851a45183903154b85398b4819381a941b580b198b0989384918490844081 1 10 (84331571393966) box12133_13_gram211 box12133_13_gram212
private theorem box12133_13_gram210_checked : box12133_13_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram209_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram210_run box12133_13_gram210_left_eq box12133_13_gram210_right_eq box12133_13_gram211_checked box12133_13_gram212_checked

private def box12133_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram209_right.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4b184518354b8b49853989384ba81a841))).map Grid.toRows)
private def box12133_13_gram213_run0 : Option (Grid 12) := box12133_13_gram213_run0Rows.map Grid.ofRows
private theorem box12133_13_gram213_run0_eq : (box12133_13_gram209_right.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4b184518354b8b49853989384ba81a841)) = box12133_13_gram213_run0 := by decide +kernel

private theorem box12133_13_gram213_run : box12133_13_gram209_right.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4b184518354b8b49853989384ba81a841) = box12133_13_gram213_run0 :=
  box12133_13_gram213_run0_eq

def box12133_13_gram213 : Tree 12 := .close 15 0x108551a454b8b5a1ba41ba8551a4b184518354b8b49853989384ba81a841
private theorem box12133_13_gram213_checked : box12133_13_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram209_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram213_run (by decide +kernel)

def box12133_13_gram209 : Tree 12 := .split 9 0xb5809081b0319031b1989384918443818031 4 8 (46538611935024) box12133_13_gram210 box12133_13_gram213
private theorem box12133_13_gram209_checked : box12133_13_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram199_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram209_run box12133_13_gram209_left_eq box12133_13_gram209_right_eq box12133_13_gram210_checked box12133_13_gram213_checked

def box12133_13_gram199 : Tree 12 := .split 0 0x0 1 8 (142481401950508) box12133_13_gram200 box12133_13_gram209
private theorem box12133_13_gram199_checked : box12133_13_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram198_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram199_run box12133_13_gram199_left_eq box12133_13_gram199_right_eq box12133_13_gram200_checked box12133_13_gram209_checked

private theorem box12133_13_gram214_run : box12133_13_gram198_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram198_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram198_right

private def box12133_13_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram198_right 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram214_left : Option (Grid 12) := box12133_13_gram214_leftRows.map Grid.ofRows
private theorem box12133_13_gram214_left_eq : splitChild? row12133Orientation.signs box12133_13_gram198_right 0 0 1 8 (142481401950508) false = box12133_13_gram214_left := by decide +kernel

private def box12133_13_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram198_right 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram214_right : Option (Grid 12) := box12133_13_gram214_rightRows.map Grid.ofRows
private theorem box12133_13_gram214_right_eq : splitChild? row12133Orientation.signs box12133_13_gram198_right 0 0 1 8 (142481401950508) true = box12133_13_gram214_right := by decide +kernel

private def box12133_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram214_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031))).map Grid.toRows)
private def box12133_13_gram215_run0 : Option (Grid 12) := box12133_13_gram215_run0Rows.map Grid.ofRows
private theorem box12133_13_gram215_run0_eq : (box12133_13_gram214_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031)) = box12133_13_gram215_run0 := by decide +kernel

private theorem box12133_13_gram215_run : box12133_13_gram214_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031) = box12133_13_gram215_run0 :=
  box12133_13_gram215_run0_eq

private def box12133_13_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram215_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram215_left : Option (Grid 12) := box12133_13_gram215_leftRows.map Grid.ofRows
private theorem box12133_13_gram215_left_eq : splitChild? row12133Orientation.signs box12133_13_gram215_run0 0 0 4 8 (46538611935024) false = box12133_13_gram215_left := by decide +kernel

private def box12133_13_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram215_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram215_right : Option (Grid 12) := box12133_13_gram215_rightRows.map Grid.ofRows
private theorem box12133_13_gram215_right_eq : splitChild? row12133Orientation.signs box12133_13_gram215_run0 0 0 4 8 (46538611935024) true = box12133_13_gram215_right := by decide +kernel

private def box12133_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram215_left.bind (run row12133Orientation.signs 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841))).map Grid.toRows)
private def box12133_13_gram216_run0 : Option (Grid 12) := box12133_13_gram216_run0Rows.map Grid.ofRows
private theorem box12133_13_gram216_run0_eq : (box12133_13_gram215_left.bind (run row12133Orientation.signs 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841)) = box12133_13_gram216_run0 := by decide +kernel

private theorem box12133_13_gram216_run : box12133_13_gram215_left.bind (run row12133Orientation.signs 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841) = box12133_13_gram216_run0 :=
  box12133_13_gram216_run0_eq

private def box12133_13_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram216_run0 0 0 1 10 (106991283110622) false).map Grid.toRows)
private def box12133_13_gram216_left : Option (Grid 12) := box12133_13_gram216_leftRows.map Grid.ofRows
private theorem box12133_13_gram216_left_eq : splitChild? row12133Orientation.signs box12133_13_gram216_run0 0 0 1 10 (106991283110622) false = box12133_13_gram216_left := by decide +kernel

private def box12133_13_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram216_run0 0 0 1 10 (106991283110622) true).map Grid.toRows)
private def box12133_13_gram216_right : Option (Grid 12) := box12133_13_gram216_rightRows.map Grid.ofRows
private theorem box12133_13_gram216_right_eq : splitChild? row12133Orientation.signs box12133_13_gram216_run0 0 0 1 10 (106991283110622) true = box12133_13_gram216_right := by decide +kernel

private def box12133_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram216_left.bind (run row12133Orientation.signs 15 0x51a454b8b5a1ba8551a4b5a154b8ba85b5a151a9ba85b5a1ba81a941a841))).map Grid.toRows)
private def box12133_13_gram217_run0 : Option (Grid 12) := box12133_13_gram217_run0Rows.map Grid.ofRows
private theorem box12133_13_gram217_run0_eq : (box12133_13_gram216_left.bind (run row12133Orientation.signs 15 0x51a454b8b5a1ba8551a4b5a154b8ba85b5a151a9ba85b5a1ba81a941a841)) = box12133_13_gram217_run0 := by decide +kernel

private theorem box12133_13_gram217_run : box12133_13_gram216_left.bind (run row12133Orientation.signs 15 0x51a454b8b5a1ba8551a4b5a154b8ba85b5a151a9ba85b5a1ba81a941a841) = box12133_13_gram217_run0 :=
  box12133_13_gram217_run0_eq

private def box12133_13_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram217_run0 0 0 1 8 (131401637969664) false).map Grid.toRows)
private def box12133_13_gram217_left : Option (Grid 12) := box12133_13_gram217_leftRows.map Grid.ofRows
private theorem box12133_13_gram217_left_eq : splitChild? row12133Orientation.signs box12133_13_gram217_run0 0 0 1 8 (131401637969664) false = box12133_13_gram217_left := by decide +kernel

private def box12133_13_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram217_run0 0 0 1 8 (131401637969664) true).map Grid.toRows)
private def box12133_13_gram217_right : Option (Grid 12) := box12133_13_gram217_rightRows.map Grid.ofRows
private theorem box12133_13_gram217_right_eq : splitChild? row12133Orientation.signs box12133_13_gram217_run0 0 0 1 8 (131401637969664) true = box12133_13_gram217_right := by decide +kernel

private def box12133_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram217_left.bind (run row12133Orientation.signs 17 0xb052b5a1b2a150a1a251a0412130321021bab198b098ba85ba814081a251a8418031))).map Grid.toRows)
private def box12133_13_gram218_run0 : Option (Grid 12) := box12133_13_gram218_run0Rows.map Grid.ofRows
private theorem box12133_13_gram218_run0_eq : (box12133_13_gram217_left.bind (run row12133Orientation.signs 17 0xb052b5a1b2a150a1a251a0412130321021bab198b098ba85ba814081a251a8418031)) = box12133_13_gram218_run0 := by decide +kernel

private theorem box12133_13_gram218_run : box12133_13_gram217_left.bind (run row12133Orientation.signs 17 0xb052b5a1b2a150a1a251a0412130321021bab198b098ba85ba814081a251a8418031) = box12133_13_gram218_run0 :=
  box12133_13_gram218_run0_eq

def box12133_13_gram218 : Tree 12 := .close 17 0xb052b5a1b2a150a1a251a0412130321021bab198b098ba85ba814081a251a8418031
private theorem box12133_13_gram218_checked : box12133_13_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram217_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram218_run (by decide +kernel)

private def box12133_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram217_right.bind (run row12133Orientation.signs 13 0x80b990b8b052b2a150a1ba81b581a0819081a251a051a8418031))).map Grid.toRows)
private def box12133_13_gram219_run0 : Option (Grid 12) := box12133_13_gram219_run0Rows.map Grid.ofRows
private theorem box12133_13_gram219_run0_eq : (box12133_13_gram217_right.bind (run row12133Orientation.signs 13 0x80b990b8b052b2a150a1ba81b581a0819081a251a051a8418031)) = box12133_13_gram219_run0 := by decide +kernel

private theorem box12133_13_gram219_run : box12133_13_gram217_right.bind (run row12133Orientation.signs 13 0x80b990b8b052b2a150a1ba81b581a0819081a251a051a8418031) = box12133_13_gram219_run0 :=
  box12133_13_gram219_run0_eq

def box12133_13_gram219 : Tree 12 := .close 13 0x80b990b8b052b2a150a1ba81b581a0819081a251a051a8418031
private theorem box12133_13_gram219_checked : box12133_13_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram217_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram219_run (by decide +kernel)

def box12133_13_gram217 : Tree 12 := .split 15 0x51a454b8b5a1ba8551a4b5a154b8ba85b5a151a9ba85b5a1ba81a941a841 1 8 (131401637969664) box12133_13_gram218 box12133_13_gram219
private theorem box12133_13_gram217_checked : box12133_13_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram216_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram217_run box12133_13_gram217_left_eq box12133_13_gram217_right_eq box12133_13_gram218_checked box12133_13_gram219_checked

private def box12133_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram216_right.bind (run row12133Orientation.signs 19 0x90b8b052b2a1a25150a95098ba85b58454a1ba81b5819081a051a94151a9b19891a4a941a041))).map Grid.toRows)
private def box12133_13_gram220_run0 : Option (Grid 12) := box12133_13_gram220_run0Rows.map Grid.ofRows
private theorem box12133_13_gram220_run0_eq : (box12133_13_gram216_right.bind (run row12133Orientation.signs 19 0x90b8b052b2a1a25150a95098ba85b58454a1ba81b5819081a051a94151a9b19891a4a941a041)) = box12133_13_gram220_run0 := by decide +kernel

private theorem box12133_13_gram220_run : box12133_13_gram216_right.bind (run row12133Orientation.signs 19 0x90b8b052b2a1a25150a95098ba85b58454a1ba81b5819081a051a94151a9b19891a4a941a041) = box12133_13_gram220_run0 :=
  box12133_13_gram220_run0_eq

def box12133_13_gram220 : Tree 12 := .close 19 0x90b8b052b2a1a25150a95098ba85b58454a1ba81b5819081a051a94151a9b19891a4a941a041
private theorem box12133_13_gram220_checked : box12133_13_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram216_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram220_run (by decide +kernel)

def box12133_13_gram216 : Tree 12 := .split 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841 1 10 (106991283110622) box12133_13_gram217 box12133_13_gram220
private theorem box12133_13_gram216_checked : box12133_13_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram215_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram216_run box12133_13_gram216_left_eq box12133_13_gram216_right_eq box12133_13_gram217_checked box12133_13_gram220_checked

private def box12133_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram215_right.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a251b198ba85918551a454b8b184b0845183b580b4985398b198b0985098938490844081a841))).map Grid.toRows)
private def box12133_13_gram221_run0 : Option (Grid 12) := box12133_13_gram221_run0Rows.map Grid.ofRows
private theorem box12133_13_gram221_run0_eq : (box12133_13_gram215_right.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a251b198ba85918551a454b8b184b0845183b580b4985398b198b0985098938490844081a841)) = box12133_13_gram221_run0 := by decide +kernel

private theorem box12133_13_gram221_run : box12133_13_gram215_right.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a251b198ba85918551a454b8b184b0845183b580b4985398b198b0985098938490844081a841) = box12133_13_gram221_run0 :=
  box12133_13_gram221_run0_eq

def box12133_13_gram221 : Tree 12 := .close 23 0xb052b2a1b5815081a251b198ba85918551a454b8b184b0845183b580b4985398b198b0985098938490844081a841
private theorem box12133_13_gram221_checked : box12133_13_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram215_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram221_run (by decide +kernel)

def box12133_13_gram215 : Tree 12 := .split 7 0x5098908190319384938143818031 4 8 (46538611935024) box12133_13_gram216 box12133_13_gram221
private theorem box12133_13_gram215_checked : box12133_13_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram214_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram215_run box12133_13_gram215_left_eq box12133_13_gram215_right_eq box12133_13_gram216_checked box12133_13_gram221_checked

private def box12133_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram214_right.bind (run row12133Orientation.signs 8 0xb580b098908190319384918443818031))).map Grid.toRows)
private def box12133_13_gram222_run0 : Option (Grid 12) := box12133_13_gram222_run0Rows.map Grid.ofRows
private theorem box12133_13_gram222_run0_eq : (box12133_13_gram214_right.bind (run row12133Orientation.signs 8 0xb580b098908190319384918443818031)) = box12133_13_gram222_run0 := by decide +kernel

private theorem box12133_13_gram222_run : box12133_13_gram214_right.bind (run row12133Orientation.signs 8 0xb580b098908190319384918443818031) = box12133_13_gram222_run0 :=
  box12133_13_gram222_run0_eq

private def box12133_13_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram222_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram222_left : Option (Grid 12) := box12133_13_gram222_leftRows.map Grid.ofRows
private theorem box12133_13_gram222_left_eq : splitChild? row12133Orientation.signs box12133_13_gram222_run0 0 0 4 8 (46538611935024) false = box12133_13_gram222_left := by decide +kernel

private def box12133_13_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram222_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram222_right : Option (Grid 12) := box12133_13_gram222_rightRows.map Grid.ofRows
private theorem box12133_13_gram222_right_eq : splitChild? row12133Orientation.signs box12133_13_gram222_run0 0 0 4 8 (46538611935024) true = box12133_13_gram222_right := by decide +kernel

private def box12133_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram222_left.bind (run row12133Orientation.signs 12 0x108551a4548151a951a454b8a941b580b498b09891849084))).map Grid.toRows)
private def box12133_13_gram223_run0 : Option (Grid 12) := box12133_13_gram223_run0Rows.map Grid.ofRows
private theorem box12133_13_gram223_run0_eq : (box12133_13_gram222_left.bind (run row12133Orientation.signs 12 0x108551a4548151a951a454b8a941b580b498b09891849084)) = box12133_13_gram223_run0 := by decide +kernel

private theorem box12133_13_gram223_run : box12133_13_gram222_left.bind (run row12133Orientation.signs 12 0x108551a4548151a951a454b8a941b580b498b09891849084) = box12133_13_gram223_run0 :=
  box12133_13_gram223_run0_eq

def box12133_13_gram223 : Tree 12 := .close 12 0x108551a4548151a951a454b8a941b580b498b09891849084
private theorem box12133_13_gram223_checked : box12133_13_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram222_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram223_run (by decide +kernel)

private def box12133_13_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram222_right.bind (run row12133Orientation.signs 15 0xa154518354b8538454a1b581538151a4518354b8b4985398b19893844381))).map Grid.toRows)
private def box12133_13_gram224_run0 : Option (Grid 12) := box12133_13_gram224_run0Rows.map Grid.ofRows
private theorem box12133_13_gram224_run0_eq : (box12133_13_gram222_right.bind (run row12133Orientation.signs 15 0xa154518354b8538454a1b581538151a4518354b8b4985398b19893844381)) = box12133_13_gram224_run0 := by decide +kernel

private theorem box12133_13_gram224_run : box12133_13_gram222_right.bind (run row12133Orientation.signs 15 0xa154518354b8538454a1b581538151a4518354b8b4985398b19893844381) = box12133_13_gram224_run0 :=
  box12133_13_gram224_run0_eq

def box12133_13_gram224 : Tree 12 := .close 15 0xa154518354b8538454a1b581538151a4518354b8b4985398b19893844381
private theorem box12133_13_gram224_checked : box12133_13_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram222_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram224_run (by decide +kernel)

def box12133_13_gram222 : Tree 12 := .split 8 0xb580b098908190319384918443818031 4 8 (46538611935024) box12133_13_gram223 box12133_13_gram224
private theorem box12133_13_gram222_checked : box12133_13_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram214_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram222_run box12133_13_gram222_left_eq box12133_13_gram222_right_eq box12133_13_gram223_checked box12133_13_gram224_checked

def box12133_13_gram214 : Tree 12 := .split 0 0x0 1 8 (142481401950508) box12133_13_gram215 box12133_13_gram222
private theorem box12133_13_gram214_checked : box12133_13_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram198_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram214_run box12133_13_gram214_left_eq box12133_13_gram214_right_eq box12133_13_gram215_checked box12133_13_gram222_checked

def box12133_13_gram198 : Tree 12 := .split 1 0x9184 1 10 (95661427252294) box12133_13_gram199 box12133_13_gram214
private theorem box12133_13_gram198_checked : box12133_13_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram197_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram198_run box12133_13_gram198_left_eq box12133_13_gram198_right_eq box12133_13_gram199_checked box12133_13_gram214_checked

private def box12133_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram197_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_13_gram225_run0 : Option (Grid 12) := box12133_13_gram225_run0Rows.map Grid.ofRows
private theorem box12133_13_gram225_run0_eq : (box12133_13_gram197_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_13_gram225_run0 := by decide +kernel

private theorem box12133_13_gram225_run : box12133_13_gram197_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_13_gram225_run0 :=
  box12133_13_gram225_run0_eq

private def box12133_13_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram225_run0 0 0 1 10 (95661427252294) false).map Grid.toRows)
private def box12133_13_gram225_left : Option (Grid 12) := box12133_13_gram225_leftRows.map Grid.ofRows
private theorem box12133_13_gram225_left_eq : splitChild? row12133Orientation.signs box12133_13_gram225_run0 0 0 1 10 (95661427252294) false = box12133_13_gram225_left := by decide +kernel

private def box12133_13_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram225_run0 0 0 1 10 (95661427252294) true).map Grid.toRows)
private def box12133_13_gram225_right : Option (Grid 12) := box12133_13_gram225_rightRows.map Grid.ofRows
private theorem box12133_13_gram225_right_eq : splitChild? row12133Orientation.signs box12133_13_gram225_run0 0 0 1 10 (95661427252294) true = box12133_13_gram225_right := by decide +kernel

private theorem box12133_13_gram226_run : box12133_13_gram225_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram225_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram225_left

private def box12133_13_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram225_left 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram226_left : Option (Grid 12) := box12133_13_gram226_leftRows.map Grid.ofRows
private theorem box12133_13_gram226_left_eq : splitChild? row12133Orientation.signs box12133_13_gram225_left 0 0 1 8 (142481401950508) false = box12133_13_gram226_left := by decide +kernel

private def box12133_13_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram225_left 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram226_right : Option (Grid 12) := box12133_13_gram226_rightRows.map Grid.ofRows
private theorem box12133_13_gram226_right_eq : splitChild? row12133Orientation.signs box12133_13_gram225_left 0 0 1 8 (142481401950508) true = box12133_13_gram226_right := by decide +kernel

private def box12133_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram226_left.bind (run row12133Orientation.signs 9 0x9031b580ba8493849184b084438140818031))).map Grid.toRows)
private def box12133_13_gram227_run0 : Option (Grid 12) := box12133_13_gram227_run0Rows.map Grid.ofRows
private theorem box12133_13_gram227_run0_eq : (box12133_13_gram226_left.bind (run row12133Orientation.signs 9 0x9031b580ba8493849184b084438140818031)) = box12133_13_gram227_run0 := by decide +kernel

private theorem box12133_13_gram227_run : box12133_13_gram226_left.bind (run row12133Orientation.signs 9 0x9031b580ba8493849184b084438140818031) = box12133_13_gram227_run0 :=
  box12133_13_gram227_run0_eq

private def box12133_13_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram227_run0 0 0 4 8 (84251251600417) false).map Grid.toRows)
private def box12133_13_gram227_left : Option (Grid 12) := box12133_13_gram227_leftRows.map Grid.ofRows
private theorem box12133_13_gram227_left_eq : splitChild? row12133Orientation.signs box12133_13_gram227_run0 0 0 4 8 (84251251600417) false = box12133_13_gram227_left := by decide +kernel

private def box12133_13_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram227_run0 0 0 4 8 (84251251600417) true).map Grid.toRows)
private def box12133_13_gram227_right : Option (Grid 12) := box12133_13_gram227_rightRows.map Grid.ofRows
private theorem box12133_13_gram227_right_eq : splitChild? row12133Orientation.signs box12133_13_gram227_run0 0 0 4 8 (84251251600417) true = box12133_13_gram227_right := by decide +kernel

private def box12133_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram227_left.bind (run row12133Orientation.signs 21 0xb480b41040b8b062b2a1a251ba41ba8551a4b18460b35183b58054b8b4985398b1989384b0844381a841))).map Grid.toRows)
private def box12133_13_gram228_run0 : Option (Grid 12) := box12133_13_gram228_run0Rows.map Grid.ofRows
private theorem box12133_13_gram228_run0_eq : (box12133_13_gram227_left.bind (run row12133Orientation.signs 21 0xb480b41040b8b062b2a1a251ba41ba8551a4b18460b35183b58054b8b4985398b1989384b0844381a841)) = box12133_13_gram228_run0 := by decide +kernel

private theorem box12133_13_gram228_run : box12133_13_gram227_left.bind (run row12133Orientation.signs 21 0xb480b41040b8b062b2a1a251ba41ba8551a4b18460b35183b58054b8b4985398b1989384b0844381a841) = box12133_13_gram228_run0 :=
  box12133_13_gram228_run0_eq

def box12133_13_gram228 : Tree 12 := .close 21 0xb480b41040b8b062b2a1a251ba41ba8551a4b18460b35183b58054b8b4985398b1989384b0844381a841
private theorem box12133_13_gram228_checked : box12133_13_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram227_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram228_run (by decide +kernel)

private def box12133_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram227_right.bind (run row12133Orientation.signs 20 0x312021a551a4a2b1b2a154b8b598ba85ba419580b54054b8b498b19851985098918490844081a841))).map Grid.toRows)
private def box12133_13_gram229_run0 : Option (Grid 12) := box12133_13_gram229_run0Rows.map Grid.ofRows
private theorem box12133_13_gram229_run0_eq : (box12133_13_gram227_right.bind (run row12133Orientation.signs 20 0x312021a551a4a2b1b2a154b8b598ba85ba419580b54054b8b498b19851985098918490844081a841)) = box12133_13_gram229_run0 := by decide +kernel

private theorem box12133_13_gram229_run : box12133_13_gram227_right.bind (run row12133Orientation.signs 20 0x312021a551a4a2b1b2a154b8b598ba85ba419580b54054b8b498b19851985098918490844081a841) = box12133_13_gram229_run0 :=
  box12133_13_gram229_run0_eq

def box12133_13_gram229 : Tree 12 := .close 20 0x312021a551a4a2b1b2a154b8b598ba85ba419580b54054b8b498b19851985098918490844081a841
private theorem box12133_13_gram229_checked : box12133_13_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram227_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram229_run (by decide +kernel)

def box12133_13_gram227 : Tree 12 := .split 9 0x9031b580ba8493849184b084438140818031 4 8 (84251251600417) box12133_13_gram228 box12133_13_gram229
private theorem box12133_13_gram227_checked : box12133_13_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram226_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram227_run box12133_13_gram227_left_eq box12133_13_gram227_right_eq box12133_13_gram228_checked box12133_13_gram229_checked

private def box12133_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram226_right.bind (run row12133Orientation.signs 10 0x9031b580ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_13_gram230_run0 : Option (Grid 12) := box12133_13_gram230_run0Rows.map Grid.ofRows
private theorem box12133_13_gram230_run0_eq : (box12133_13_gram226_right.bind (run row12133Orientation.signs 10 0x9031b580ba8493849184b08443814081a8418031)) = box12133_13_gram230_run0 := by decide +kernel

private theorem box12133_13_gram230_run : box12133_13_gram226_right.bind (run row12133Orientation.signs 10 0x9031b580ba8493849184b08443814081a8418031) = box12133_13_gram230_run0 :=
  box12133_13_gram230_run0_eq

private def box12133_13_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram230_run0 0 0 4 8 (84251251600417) false).map Grid.toRows)
private def box12133_13_gram230_left : Option (Grid 12) := box12133_13_gram230_leftRows.map Grid.ofRows
private theorem box12133_13_gram230_left_eq : splitChild? row12133Orientation.signs box12133_13_gram230_run0 0 0 4 8 (84251251600417) false = box12133_13_gram230_left := by decide +kernel

private def box12133_13_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram230_run0 0 0 4 8 (84251251600417) true).map Grid.toRows)
private def box12133_13_gram230_right : Option (Grid 12) := box12133_13_gram230_rightRows.map Grid.ofRows
private theorem box12133_13_gram230_right_eq : splitChild? row12133Orientation.signs box12133_13_gram230_run0 0 0 4 8 (84251251600417) true = box12133_13_gram230_right := by decide +kernel

private def box12133_13_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram230_left.bind (run row12133Orientation.signs 18 0x418551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b1989384b0844381a841))).map Grid.toRows)
private def box12133_13_gram231_run0 : Option (Grid 12) := box12133_13_gram231_run0Rows.map Grid.ofRows
private theorem box12133_13_gram231_run0_eq : (box12133_13_gram230_left.bind (run row12133Orientation.signs 18 0x418551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b1989384b0844381a841)) = box12133_13_gram231_run0 := by decide +kernel

private theorem box12133_13_gram231_run : box12133_13_gram230_left.bind (run row12133Orientation.signs 18 0x418551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b1989384b0844381a841) = box12133_13_gram231_run0 :=
  box12133_13_gram231_run0_eq

def box12133_13_gram231 : Tree 12 := .close 18 0x418551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b1989384b0844381a841
private theorem box12133_13_gram231_checked : box12133_13_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram230_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram231_run (by decide +kernel)

private def box12133_13_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram230_right.bind (run row12133Orientation.signs 26 0xa2b1a251ba412130321021b5b1a451a4b2a1ba4154b8b598ba8551839580b54054b8b4985398b198509893849084b0434081a841))).map Grid.toRows)
private def box12133_13_gram232_run0 : Option (Grid 12) := box12133_13_gram232_run0Rows.map Grid.ofRows
private theorem box12133_13_gram232_run0_eq : (box12133_13_gram230_right.bind (run row12133Orientation.signs 26 0xa2b1a251ba412130321021b5b1a451a4b2a1ba4154b8b598ba8551839580b54054b8b4985398b198509893849084b0434081a841)) = box12133_13_gram232_run0 := by decide +kernel

private theorem box12133_13_gram232_run : box12133_13_gram230_right.bind (run row12133Orientation.signs 26 0xa2b1a251ba412130321021b5b1a451a4b2a1ba4154b8b598ba8551839580b54054b8b4985398b198509893849084b0434081a841) = box12133_13_gram232_run0 :=
  box12133_13_gram232_run0_eq

def box12133_13_gram232 : Tree 12 := .close 26 0xa2b1a251ba412130321021b5b1a451a4b2a1ba4154b8b598ba8551839580b54054b8b4985398b198509893849084b0434081a841
private theorem box12133_13_gram232_checked : box12133_13_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram230_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram232_run (by decide +kernel)

def box12133_13_gram230 : Tree 12 := .split 10 0x9031b580ba8493849184b08443814081a8418031 4 8 (84251251600417) box12133_13_gram231 box12133_13_gram232
private theorem box12133_13_gram230_checked : box12133_13_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram226_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram230_run box12133_13_gram230_left_eq box12133_13_gram230_right_eq box12133_13_gram231_checked box12133_13_gram232_checked

def box12133_13_gram226 : Tree 12 := .split 0 0x0 1 8 (142481401950508) box12133_13_gram227 box12133_13_gram230
private theorem box12133_13_gram226_checked : box12133_13_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram225_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram226_run box12133_13_gram226_left_eq box12133_13_gram226_right_eq box12133_13_gram227_checked box12133_13_gram230_checked

private theorem box12133_13_gram233_run : box12133_13_gram225_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram225_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram225_right

private def box12133_13_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram225_right 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram233_left : Option (Grid 12) := box12133_13_gram233_leftRows.map Grid.ofRows
private theorem box12133_13_gram233_left_eq : splitChild? row12133Orientation.signs box12133_13_gram225_right 0 0 1 8 (142481401950508) false = box12133_13_gram233_left := by decide +kernel

private def box12133_13_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram225_right 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram233_right : Option (Grid 12) := box12133_13_gram233_rightRows.map Grid.ofRows
private theorem box12133_13_gram233_right_eq : splitChild? row12133Orientation.signs box12133_13_gram225_right 0 0 1 8 (142481401950508) true = box12133_13_gram233_right := by decide +kernel

private def box12133_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram233_left.bind (run row12133Orientation.signs 9 0x51a454b8a041b58090b4ba84b08440818031))).map Grid.toRows)
private def box12133_13_gram234_run0 : Option (Grid 12) := box12133_13_gram234_run0Rows.map Grid.ofRows
private theorem box12133_13_gram234_run0_eq : (box12133_13_gram233_left.bind (run row12133Orientation.signs 9 0x51a454b8a041b58090b4ba84b08440818031)) = box12133_13_gram234_run0 := by decide +kernel

private theorem box12133_13_gram234_run : box12133_13_gram233_left.bind (run row12133Orientation.signs 9 0x51a454b8a041b58090b4ba84b08440818031) = box12133_13_gram234_run0 :=
  box12133_13_gram234_run0_eq

private def box12133_13_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram234_run0 0 0 4 8 (84251251600417) false).map Grid.toRows)
private def box12133_13_gram234_left : Option (Grid 12) := box12133_13_gram234_leftRows.map Grid.ofRows
private theorem box12133_13_gram234_left_eq : splitChild? row12133Orientation.signs box12133_13_gram234_run0 0 0 4 8 (84251251600417) false = box12133_13_gram234_left := by decide +kernel

private def box12133_13_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram234_run0 0 0 4 8 (84251251600417) true).map Grid.toRows)
private def box12133_13_gram234_right : Option (Grid 12) := box12133_13_gram234_rightRows.map Grid.ofRows
private theorem box12133_13_gram234_right_eq : splitChild? row12133Orientation.signs box12133_13_gram234_run0 0 0 4 8 (84251251600417) true = box12133_13_gram234_right := by decide +kernel

private def box12133_13_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram234_left.bind (run row12133Orientation.signs 25 0xb062b2a1a25160a951b8a6b7a0b4b1a451a4b052b5a1ba41a941b73154b8b498b19851985098ba85b1849184b0849084a841))).map Grid.toRows)
private def box12133_13_gram235_run0 : Option (Grid 12) := box12133_13_gram235_run0Rows.map Grid.ofRows
private theorem box12133_13_gram235_run0_eq : (box12133_13_gram234_left.bind (run row12133Orientation.signs 25 0xb062b2a1a25160a951b8a6b7a0b4b1a451a4b052b5a1ba41a941b73154b8b498b19851985098ba85b1849184b0849084a841)) = box12133_13_gram235_run0 := by decide +kernel

private theorem box12133_13_gram235_run : box12133_13_gram234_left.bind (run row12133Orientation.signs 25 0xb062b2a1a25160a951b8a6b7a0b4b1a451a4b052b5a1ba41a941b73154b8b498b19851985098ba85b1849184b0849084a841) = box12133_13_gram235_run0 :=
  box12133_13_gram235_run0_eq

def box12133_13_gram235 : Tree 12 := .close 25 0xb062b2a1a25160a951b8a6b7a0b4b1a451a4b052b5a1ba41a941b73154b8b498b19851985098ba85b1849184b0849084a841
private theorem box12133_13_gram235_checked : box12133_13_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram234_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram235_run (by decide +kernel)

private def box12133_13_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram234_right.bind (run row12133Orientation.signs 29 0xa2b1b2a1a251ba41ba2121b021a0a21051b8a1b4a0b4b1a451a4b084b052b5a1b2a1a251ba415480b498b19851985098ba85918490844081a841))).map Grid.toRows)
private def box12133_13_gram236_run0 : Option (Grid 12) := box12133_13_gram236_run0Rows.map Grid.ofRows
private theorem box12133_13_gram236_run0_eq : (box12133_13_gram234_right.bind (run row12133Orientation.signs 29 0xa2b1b2a1a251ba41ba2121b021a0a21051b8a1b4a0b4b1a451a4b084b052b5a1b2a1a251ba415480b498b19851985098ba85918490844081a841)) = box12133_13_gram236_run0 := by decide +kernel

private theorem box12133_13_gram236_run : box12133_13_gram234_right.bind (run row12133Orientation.signs 29 0xa2b1b2a1a251ba41ba2121b021a0a21051b8a1b4a0b4b1a451a4b084b052b5a1b2a1a251ba415480b498b19851985098ba85918490844081a841) = box12133_13_gram236_run0 :=
  box12133_13_gram236_run0_eq

def box12133_13_gram236 : Tree 12 := .close 29 0xa2b1b2a1a251ba41ba2121b021a0a21051b8a1b4a0b4b1a451a4b084b052b5a1b2a1a251ba415480b498b19851985098ba85918490844081a841
private theorem box12133_13_gram236_checked : box12133_13_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram234_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram236_run (by decide +kernel)

def box12133_13_gram234 : Tree 12 := .split 9 0x51a454b8a041b58090b4ba84b08440818031 4 8 (84251251600417) box12133_13_gram235 box12133_13_gram236
private theorem box12133_13_gram234_checked : box12133_13_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram233_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram234_run box12133_13_gram234_left_eq box12133_13_gram234_right_eq box12133_13_gram235_checked box12133_13_gram236_checked

private def box12133_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram233_right.bind (run row12133Orientation.signs 8 0x9083b580ba849384b084438140818031))).map Grid.toRows)
private def box12133_13_gram237_run0 : Option (Grid 12) := box12133_13_gram237_run0Rows.map Grid.ofRows
private theorem box12133_13_gram237_run0_eq : (box12133_13_gram233_right.bind (run row12133Orientation.signs 8 0x9083b580ba849384b084438140818031)) = box12133_13_gram237_run0 := by decide +kernel

private theorem box12133_13_gram237_run : box12133_13_gram233_right.bind (run row12133Orientation.signs 8 0x9083b580ba849384b084438140818031) = box12133_13_gram237_run0 :=
  box12133_13_gram237_run0_eq

private def box12133_13_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram237_run0 0 0 4 8 (84251251600417) false).map Grid.toRows)
private def box12133_13_gram237_left : Option (Grid 12) := box12133_13_gram237_leftRows.map Grid.ofRows
private theorem box12133_13_gram237_left_eq : splitChild? row12133Orientation.signs box12133_13_gram237_run0 0 0 4 8 (84251251600417) false = box12133_13_gram237_left := by decide +kernel

private def box12133_13_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram237_run0 0 0 4 8 (84251251600417) true).map Grid.toRows)
private def box12133_13_gram237_right : Option (Grid 12) := box12133_13_gram237_rightRows.map Grid.ofRows
private theorem box12133_13_gram237_right_eq : splitChild? row12133Orientation.signs box12133_13_gram237_run0 0 0 4 8 (84251251600417) true = box12133_13_gram237_right := by decide +kernel

private def box12133_13_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram237_left.bind (run row12133Orientation.signs 17 0xba51ba4151a9a1b4b1a451a4b1845183a94154b8b4985398ba85938491844381a841))).map Grid.toRows)
private def box12133_13_gram238_run0 : Option (Grid 12) := box12133_13_gram238_run0Rows.map Grid.ofRows
private theorem box12133_13_gram238_run0_eq : (box12133_13_gram237_left.bind (run row12133Orientation.signs 17 0xba51ba4151a9a1b4b1a451a4b1845183a94154b8b4985398ba85938491844381a841)) = box12133_13_gram238_run0 := by decide +kernel

private theorem box12133_13_gram238_run : box12133_13_gram237_left.bind (run row12133Orientation.signs 17 0xba51ba4151a9a1b4b1a451a4b1845183a94154b8b4985398ba85938491844381a841) = box12133_13_gram238_run0 :=
  box12133_13_gram238_run0_eq

def box12133_13_gram238 : Tree 12 := .close 17 0xba51ba4151a9a1b4b1a451a4b1845183a94154b8b4985398ba85938491844381a841
private theorem box12133_13_gram238_checked : box12133_13_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram237_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram238_run (by decide +kernel)

private def box12133_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram237_right.bind (run row12133Orientation.signs 19 0xba81a841ba85a8b4a1b481b4b1a4ba41b54054b8b498b1985098ba8591849084b0434081a841))).map Grid.toRows)
private def box12133_13_gram239_run0 : Option (Grid 12) := box12133_13_gram239_run0Rows.map Grid.ofRows
private theorem box12133_13_gram239_run0_eq : (box12133_13_gram237_right.bind (run row12133Orientation.signs 19 0xba81a841ba85a8b4a1b481b4b1a4ba41b54054b8b498b1985098ba8591849084b0434081a841)) = box12133_13_gram239_run0 := by decide +kernel

private theorem box12133_13_gram239_run : box12133_13_gram237_right.bind (run row12133Orientation.signs 19 0xba81a841ba85a8b4a1b481b4b1a4ba41b54054b8b498b1985098ba8591849084b0434081a841) = box12133_13_gram239_run0 :=
  box12133_13_gram239_run0_eq

def box12133_13_gram239 : Tree 12 := .close 19 0xba81a841ba85a8b4a1b481b4b1a4ba41b54054b8b498b1985098ba8591849084b0434081a841
private theorem box12133_13_gram239_checked : box12133_13_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram237_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram239_run (by decide +kernel)

def box12133_13_gram237 : Tree 12 := .split 8 0x9083b580ba849384b084438140818031 4 8 (84251251600417) box12133_13_gram238 box12133_13_gram239
private theorem box12133_13_gram237_checked : box12133_13_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram233_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram237_run box12133_13_gram237_left_eq box12133_13_gram237_right_eq box12133_13_gram238_checked box12133_13_gram239_checked

def box12133_13_gram233 : Tree 12 := .split 0 0x0 1 8 (142481401950508) box12133_13_gram234 box12133_13_gram237
private theorem box12133_13_gram233_checked : box12133_13_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram225_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram233_run box12133_13_gram233_left_eq box12133_13_gram233_right_eq box12133_13_gram234_checked box12133_13_gram237_checked

def box12133_13_gram225 : Tree 12 := .split 1 0xb498 1 10 (95661427252294) box12133_13_gram226 box12133_13_gram233
private theorem box12133_13_gram225_checked : box12133_13_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram197_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram225_run box12133_13_gram225_left_eq box12133_13_gram225_right_eq box12133_13_gram226_checked box12133_13_gram233_checked

def box12133_13_gram197 : Tree 12 := .split 0 0x0 4 8 (65394931767721) box12133_13_gram198 box12133_13_gram225
theorem box12133_13_gram197_checked : box12133_13_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram196_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram197_run box12133_13_gram197_left_eq box12133_13_gram197_right_eq box12133_13_gram198_checked box12133_13_gram225_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
