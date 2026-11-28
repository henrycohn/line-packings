module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_12_gram191_run : box12133_12_gram190_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram190_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram190_left

private def box12133_12_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram190_left 0 0 4 8 (64450177252509) false).map Grid.toRows)
private def box12133_12_gram191_left : Option (Grid 12) := box12133_12_gram191_leftRows.map Grid.ofRows
private theorem box12133_12_gram191_left_eq : splitChild? row12133Orientation.signs box12133_12_gram190_left 0 0 4 8 (64450177252509) false = box12133_12_gram191_left := by decide +kernel

private def box12133_12_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram190_left 0 0 4 8 (64450177252509) true).map Grid.toRows)
private def box12133_12_gram191_right : Option (Grid 12) := box12133_12_gram191_rightRows.map Grid.ofRows
private theorem box12133_12_gram191_right_eq : splitChild? row12133Orientation.signs box12133_12_gram190_left 0 0 4 8 (64450177252509) true = box12133_12_gram191_right := by decide +kernel

private def box12133_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram191_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_12_gram192_run0 : Option (Grid 12) := box12133_12_gram192_run0Rows.map Grid.ofRows
private theorem box12133_12_gram192_run0_eq : (box12133_12_gram191_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_12_gram192_run0 := by decide +kernel

private theorem box12133_12_gram192_run : box12133_12_gram191_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_12_gram192_run0 :=
  box12133_12_gram192_run0_eq

private def box12133_12_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram192_run0 0 0 1 10 (94839057151026) false).map Grid.toRows)
private def box12133_12_gram192_left : Option (Grid 12) := box12133_12_gram192_leftRows.map Grid.ofRows
private theorem box12133_12_gram192_left_eq : splitChild? row12133Orientation.signs box12133_12_gram192_run0 0 0 1 10 (94839057151026) false = box12133_12_gram192_left := by decide +kernel

private def box12133_12_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram192_run0 0 0 1 10 (94839057151026) true).map Grid.toRows)
private def box12133_12_gram192_right : Option (Grid 12) := box12133_12_gram192_rightRows.map Grid.ofRows
private theorem box12133_12_gram192_right_eq : splitChild? row12133Orientation.signs box12133_12_gram192_run0 0 0 1 10 (94839057151026) true = box12133_12_gram192_right := by decide +kernel

private theorem box12133_12_gram193_run : box12133_12_gram192_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram192_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram192_left

private def box12133_12_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram192_left 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram193_left : Option (Grid 12) := box12133_12_gram193_leftRows.map Grid.ofRows
private theorem box12133_12_gram193_left_eq : splitChild? row12133Orientation.signs box12133_12_gram192_left 0 0 1 8 (141863825270063) false = box12133_12_gram193_left := by decide +kernel

private def box12133_12_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram192_left 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram193_right : Option (Grid 12) := box12133_12_gram193_rightRows.map Grid.ofRows
private theorem box12133_12_gram193_right_eq : splitChild? row12133Orientation.signs box12133_12_gram192_left 0 0 1 8 (141863825270063) true = box12133_12_gram193_right := by decide +kernel

private def box12133_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram193_left.bind (run row12133Orientation.signs 6 0x908190319384938143818031))).map Grid.toRows)
private def box12133_12_gram194_run0 : Option (Grid 12) := box12133_12_gram194_run0Rows.map Grid.ofRows
private theorem box12133_12_gram194_run0_eq : (box12133_12_gram193_left.bind (run row12133Orientation.signs 6 0x908190319384938143818031)) = box12133_12_gram194_run0 := by decide +kernel

private theorem box12133_12_gram194_run : box12133_12_gram193_left.bind (run row12133Orientation.signs 6 0x908190319384938143818031) = box12133_12_gram194_run0 :=
  box12133_12_gram194_run0_eq

private def box12133_12_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram194_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram194_left : Option (Grid 12) := box12133_12_gram194_leftRows.map Grid.ofRows
private theorem box12133_12_gram194_left_eq : splitChild? row12133Orientation.signs box12133_12_gram194_run0 0 0 4 8 (45519169368483) false = box12133_12_gram194_left := by decide +kernel

private def box12133_12_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram194_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram194_right : Option (Grid 12) := box12133_12_gram194_rightRows.map Grid.ofRows
private theorem box12133_12_gram194_right_eq : splitChild? row12133Orientation.signs box12133_12_gram194_run0 0 0 4 8 (45519169368483) true = box12133_12_gram194_right := by decide +kernel

private def box12133_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram194_left.bind (run row12133Orientation.signs 9 0x51a454b8b58051b8b498b198b09891849084))).map Grid.toRows)
private def box12133_12_gram195_run0 : Option (Grid 12) := box12133_12_gram195_run0Rows.map Grid.ofRows
private theorem box12133_12_gram195_run0_eq : (box12133_12_gram194_left.bind (run row12133Orientation.signs 9 0x51a454b8b58051b8b498b198b09891849084)) = box12133_12_gram195_run0 := by decide +kernel

private theorem box12133_12_gram195_run : box12133_12_gram194_left.bind (run row12133Orientation.signs 9 0x51a454b8b58051b8b498b198b09891849084) = box12133_12_gram195_run0 :=
  box12133_12_gram195_run0_eq

private def box12133_12_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram195_run0 0 0 1 10 (83463907873264) false).map Grid.toRows)
private def box12133_12_gram195_left : Option (Grid 12) := box12133_12_gram195_leftRows.map Grid.ofRows
private theorem box12133_12_gram195_left_eq : splitChild? row12133Orientation.signs box12133_12_gram195_run0 0 0 1 10 (83463907873264) false = box12133_12_gram195_left := by decide +kernel

private def box12133_12_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram195_run0 0 0 1 10 (83463907873264) true).map Grid.toRows)
private def box12133_12_gram195_right : Option (Grid 12) := box12133_12_gram195_rightRows.map Grid.ofRows
private theorem box12133_12_gram195_right_eq : splitChild? row12133Orientation.signs box12133_12_gram195_run0 0 0 1 10 (83463907873264) true = box12133_12_gram195_right := by decide +kernel

private def box12133_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram195_left.bind (run row12133Orientation.signs 5 0x51a9ba8542a1a941a841))).map Grid.toRows)
private def box12133_12_gram196_run0 : Option (Grid 12) := box12133_12_gram196_run0Rows.map Grid.ofRows
private theorem box12133_12_gram196_run0_eq : (box12133_12_gram195_left.bind (run row12133Orientation.signs 5 0x51a9ba8542a1a941a841)) = box12133_12_gram196_run0 := by decide +kernel

private theorem box12133_12_gram196_run : box12133_12_gram195_left.bind (run row12133Orientation.signs 5 0x51a9ba8542a1a941a841) = box12133_12_gram196_run0 :=
  box12133_12_gram196_run0_eq

private def box12133_12_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram196_run0 0 0 1 8 (130742704493633) false).map Grid.toRows)
private def box12133_12_gram196_left : Option (Grid 12) := box12133_12_gram196_leftRows.map Grid.ofRows
private theorem box12133_12_gram196_left_eq : splitChild? row12133Orientation.signs box12133_12_gram196_run0 0 0 1 8 (130742704493633) false = box12133_12_gram196_left := by decide +kernel

private def box12133_12_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram196_run0 0 0 1 8 (130742704493633) true).map Grid.toRows)
private def box12133_12_gram196_right : Option (Grid 12) := box12133_12_gram196_rightRows.map Grid.ofRows
private theorem box12133_12_gram196_right_eq : splitChild? row12133Orientation.signs box12133_12_gram196_run0 0 0 1 8 (130742704493633) true = box12133_12_gram196_right := by decide +kernel

private def box12133_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram196_left.bind (run row12133Orientation.signs 32 0xa08550b2b052a052a2b1b5a1b2a1a251a2b0b1802130321021baba85b052b5a1b2a1a251a890213050a9ba85ba81a041b5803240421051b8b198b0985098438190814081a8418031))).map Grid.toRows)
private def box12133_12_gram197_run0 : Option (Grid 12) := box12133_12_gram197_run0Rows.map Grid.ofRows
private theorem box12133_12_gram197_run0_eq : (box12133_12_gram196_left.bind (run row12133Orientation.signs 32 0xa08550b2b052a052a2b1b5a1b2a1a251a2b0b1802130321021baba85b052b5a1b2a1a251a890213050a9ba85ba81a041b5803240421051b8b198b0985098438190814081a8418031)) = box12133_12_gram197_run0 := by decide +kernel

private def box12133_12_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram197_run0.bind (run row12133Orientation.signs 4 0xa08550b2b052a052))).map Grid.toRows)
private def box12133_12_gram197_run32 : Option (Grid 12) := box12133_12_gram197_run32Rows.map Grid.ofRows
private theorem box12133_12_gram197_run32_eq : (box12133_12_gram197_run0.bind (run row12133Orientation.signs 4 0xa08550b2b052a052)) = box12133_12_gram197_run32 := by decide +kernel

private theorem box12133_12_gram197_run : box12133_12_gram196_left.bind (run row12133Orientation.signs 36 0xa08550b2b052a052a2b1b5a1b2a1a251a2b0b1802130321021baba85b052b5a1b2a1a251a890213050a9ba85ba81a041b5803240421051b8b198b0985098438190814081a8418031) = box12133_12_gram197_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xa08550b2b052a052a2b1b5a1b2a1a251a2b0b1802130321021baba85b052b5a1b2a1a251a890213050a9ba85ba81a041b5803240421051b8b198b0985098438190814081a8418031 box12133_12_gram197_run0_eq (box12133_12_gram197_run32_eq)

def box12133_12_gram197 : Tree 12 := .close 36 0xa08550b2b052a052a2b1b5a1b2a1a251a2b0b1802130321021baba85b052b5a1b2a1a251a890213050a9ba85ba81a041b5803240421051b8b198b0985098438190814081a8418031
private theorem box12133_12_gram197_checked : box12133_12_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram196_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram197_run (by decide +kernel)

private def box12133_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram196_right.bind (run row12133Orientation.signs 22 0x81b08190b18090b8b052b5a1b2a150a1ba81a04151a951b8b1985098ba859184b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_12_gram198_run0 : Option (Grid 12) := box12133_12_gram198_run0Rows.map Grid.ofRows
private theorem box12133_12_gram198_run0_eq : (box12133_12_gram196_right.bind (run row12133Orientation.signs 22 0x81b08190b18090b8b052b5a1b2a150a1ba81a04151a951b8b1985098ba859184b5a1ba8190814081a8418031)) = box12133_12_gram198_run0 := by decide +kernel

private theorem box12133_12_gram198_run : box12133_12_gram196_right.bind (run row12133Orientation.signs 22 0x81b08190b18090b8b052b5a1b2a150a1ba81a04151a951b8b1985098ba859184b5a1ba8190814081a8418031) = box12133_12_gram198_run0 :=
  box12133_12_gram198_run0_eq

def box12133_12_gram198 : Tree 12 := .close 22 0x81b08190b18090b8b052b5a1b2a150a1ba81a04151a951b8b1985098ba859184b5a1ba8190814081a8418031
private theorem box12133_12_gram198_checked : box12133_12_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram196_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram198_run (by decide +kernel)

def box12133_12_gram196 : Tree 12 := .split 5 0x51a9ba8542a1a941a841 1 8 (130742704493633) box12133_12_gram197 box12133_12_gram198
private theorem box12133_12_gram196_checked : box12133_12_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram195_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram196_run box12133_12_gram196_left_eq box12133_12_gram196_right_eq box12133_12_gram197_checked box12133_12_gram198_checked

private def box12133_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram195_right.bind (run row12133Orientation.signs 2 0x51a9a941))).map Grid.toRows)
private def box12133_12_gram199_run0 : Option (Grid 12) := box12133_12_gram199_run0Rows.map Grid.ofRows
private theorem box12133_12_gram199_run0_eq : (box12133_12_gram195_right.bind (run row12133Orientation.signs 2 0x51a9a941)) = box12133_12_gram199_run0 := by decide +kernel

private theorem box12133_12_gram199_run : box12133_12_gram195_right.bind (run row12133Orientation.signs 2 0x51a9a941) = box12133_12_gram199_run0 :=
  box12133_12_gram199_run0_eq

private def box12133_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram199_run0 0 0 1 8 (130742704493633) false).map Grid.toRows)
private def box12133_12_gram199_left : Option (Grid 12) := box12133_12_gram199_leftRows.map Grid.ofRows
private theorem box12133_12_gram199_left_eq : splitChild? row12133Orientation.signs box12133_12_gram199_run0 0 0 1 8 (130742704493633) false = box12133_12_gram199_left := by decide +kernel

private def box12133_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram199_run0 0 0 1 8 (130742704493633) true).map Grid.toRows)
private def box12133_12_gram199_right : Option (Grid 12) := box12133_12_gram199_rightRows.map Grid.ofRows
private theorem box12133_12_gram199_right_eq : splitChild? row12133Orientation.signs box12133_12_gram199_run0 0 0 1 8 (130742704493633) true = box12133_12_gram199_right := by decide +kernel

private def box12133_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram199_left.bind (run row12133Orientation.signs 22 0xb052b5a1b2a1a2512130321021ba50a9ba85b5a1ba81a251a04151b8b198b0985098ba8590814081a8418031))).map Grid.toRows)
private def box12133_12_gram200_run0 : Option (Grid 12) := box12133_12_gram200_run0Rows.map Grid.ofRows
private theorem box12133_12_gram200_run0_eq : (box12133_12_gram199_left.bind (run row12133Orientation.signs 22 0xb052b5a1b2a1a2512130321021ba50a9ba85b5a1ba81a251a04151b8b198b0985098ba8590814081a8418031)) = box12133_12_gram200_run0 := by decide +kernel

private theorem box12133_12_gram200_run : box12133_12_gram199_left.bind (run row12133Orientation.signs 22 0xb052b5a1b2a1a2512130321021ba50a9ba85b5a1ba81a251a04151b8b198b0985098ba8590814081a8418031) = box12133_12_gram200_run0 :=
  box12133_12_gram200_run0_eq

def box12133_12_gram200 : Tree 12 := .close 22 0xb052b5a1b2a1a2512130321021ba50a9ba85b5a1ba81a251a04151b8b198b0985098ba8590814081a8418031
private theorem box12133_12_gram200_checked : box12133_12_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram199_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram200_run (by decide +kernel)

private def box12133_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram199_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba85b58190814081a8418031))).map Grid.toRows)
private def box12133_12_gram201_run0 : Option (Grid 12) := box12133_12_gram201_run0Rows.map Grid.ofRows
private theorem box12133_12_gram201_run0_eq : (box12133_12_gram199_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba85b58190814081a8418031)) = box12133_12_gram201_run0 := by decide +kernel

private theorem box12133_12_gram201_run : box12133_12_gram199_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba85b58190814081a8418031) = box12133_12_gram201_run0 :=
  box12133_12_gram201_run0_eq

def box12133_12_gram201 : Tree 12 := .close 16 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba85b58190814081a8418031
private theorem box12133_12_gram201_checked : box12133_12_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram199_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram201_run (by decide +kernel)

def box12133_12_gram199 : Tree 12 := .split 2 0x51a9a941 1 8 (130742704493633) box12133_12_gram200 box12133_12_gram201
private theorem box12133_12_gram199_checked : box12133_12_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram195_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram199_run box12133_12_gram199_left_eq box12133_12_gram199_right_eq box12133_12_gram200_checked box12133_12_gram201_checked

def box12133_12_gram195 : Tree 12 := .split 9 0x51a454b8b58051b8b498b198b09891849084 1 10 (83463907873264) box12133_12_gram196 box12133_12_gram199
private theorem box12133_12_gram195_checked : box12133_12_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram194_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram195_run box12133_12_gram195_left_eq box12133_12_gram195_right_eq box12133_12_gram196_checked box12133_12_gram199_checked

private def box12133_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram194_right.bind (run row12133Orientation.signs 20 0xb052b2a1b5815081a251ba8551a454b8b580b184b0845183b4985398b1985098938490844081a841))).map Grid.toRows)
private def box12133_12_gram202_run0 : Option (Grid 12) := box12133_12_gram202_run0Rows.map Grid.ofRows
private theorem box12133_12_gram202_run0_eq : (box12133_12_gram194_right.bind (run row12133Orientation.signs 20 0xb052b2a1b5815081a251ba8551a454b8b580b184b0845183b4985398b1985098938490844081a841)) = box12133_12_gram202_run0 := by decide +kernel

private theorem box12133_12_gram202_run : box12133_12_gram194_right.bind (run row12133Orientation.signs 20 0xb052b2a1b5815081a251ba8551a454b8b580b184b0845183b4985398b1985098938490844081a841) = box12133_12_gram202_run0 :=
  box12133_12_gram202_run0_eq

def box12133_12_gram202 : Tree 12 := .close 20 0xb052b2a1b5815081a251ba8551a454b8b580b184b0845183b4985398b1985098938490844081a841
private theorem box12133_12_gram202_checked : box12133_12_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram194_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram202_run (by decide +kernel)

def box12133_12_gram194 : Tree 12 := .split 6 0x908190319384938143818031 4 8 (45519169368483) box12133_12_gram195 box12133_12_gram202
private theorem box12133_12_gram194_checked : box12133_12_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram193_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram194_run box12133_12_gram194_left_eq box12133_12_gram194_right_eq box12133_12_gram195_checked box12133_12_gram202_checked

private def box12133_12_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram193_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031))).map Grid.toRows)
private def box12133_12_gram203_run0 : Option (Grid 12) := box12133_12_gram203_run0Rows.map Grid.ofRows
private theorem box12133_12_gram203_run0_eq : (box12133_12_gram193_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031)) = box12133_12_gram203_run0 := by decide +kernel

private theorem box12133_12_gram203_run : box12133_12_gram193_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031) = box12133_12_gram203_run0 :=
  box12133_12_gram203_run0_eq

private def box12133_12_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram203_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram203_left : Option (Grid 12) := box12133_12_gram203_leftRows.map Grid.ofRows
private theorem box12133_12_gram203_left_eq : splitChild? row12133Orientation.signs box12133_12_gram203_run0 0 0 4 8 (45519169368483) false = box12133_12_gram203_left := by decide +kernel

private def box12133_12_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram203_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram203_right : Option (Grid 12) := box12133_12_gram203_rightRows.map Grid.ofRows
private theorem box12133_12_gram203_right_eq : splitChild? row12133Orientation.signs box12133_12_gram203_run0 0 0 4 8 (45519169368483) true = box12133_12_gram203_right := by decide +kernel

private def box12133_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram203_left.bind (run row12133Orientation.signs 19 0xa05151a9509851a4903154b8b398b4819381a941a041b58051b8b198b0989384918490844081))).map Grid.toRows)
private def box12133_12_gram204_run0 : Option (Grid 12) := box12133_12_gram204_run0Rows.map Grid.ofRows
private theorem box12133_12_gram204_run0_eq : (box12133_12_gram203_left.bind (run row12133Orientation.signs 19 0xa05151a9509851a4903154b8b398b4819381a941a041b58051b8b198b0989384918490844081)) = box12133_12_gram204_run0 := by decide +kernel

private theorem box12133_12_gram204_run : box12133_12_gram203_left.bind (run row12133Orientation.signs 19 0xa05151a9509851a4903154b8b398b4819381a941a041b58051b8b198b0989384918490844081) = box12133_12_gram204_run0 :=
  box12133_12_gram204_run0_eq

private def box12133_12_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram204_run0 0 0 1 10 (83463907873264) false).map Grid.toRows)
private def box12133_12_gram204_left : Option (Grid 12) := box12133_12_gram204_leftRows.map Grid.ofRows
private theorem box12133_12_gram204_left_eq : splitChild? row12133Orientation.signs box12133_12_gram204_run0 0 0 1 10 (83463907873264) false = box12133_12_gram204_left := by decide +kernel

private def box12133_12_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram204_run0 0 0 1 10 (83463907873264) true).map Grid.toRows)
private def box12133_12_gram204_right : Option (Grid 12) := box12133_12_gram204_rightRows.map Grid.ofRows
private theorem box12133_12_gram204_right_eq : splitChild? row12133Orientation.signs box12133_12_gram204_run0 0 0 1 10 (83463907873264) true = box12133_12_gram204_right := by decide +kernel

private def box12133_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram204_left.bind (run row12133Orientation.signs 25 0xb052b2a1a251ba41b031b1302130321021ba50a9a095ba85b584b05254a1b2a1b581a251a89051a950a9ba81ba41a941a841))).map Grid.toRows)
private def box12133_12_gram205_run0 : Option (Grid 12) := box12133_12_gram205_run0Rows.map Grid.ofRows
private theorem box12133_12_gram205_run0_eq : (box12133_12_gram204_left.bind (run row12133Orientation.signs 25 0xb052b2a1a251ba41b031b1302130321021ba50a9a095ba85b584b05254a1b2a1b581a251a89051a950a9ba81ba41a941a841)) = box12133_12_gram205_run0 := by decide +kernel

private theorem box12133_12_gram205_run : box12133_12_gram204_left.bind (run row12133Orientation.signs 25 0xb052b2a1a251ba41b031b1302130321021ba50a9a095ba85b584b05254a1b2a1b581a251a89051a950a9ba81ba41a941a841) = box12133_12_gram205_run0 :=
  box12133_12_gram205_run0_eq

def box12133_12_gram205 : Tree 12 := .close 25 0xb052b2a1a251ba41b031b1302130321021ba50a9a095ba85b584b05254a1b2a1b581a251a89051a950a9ba81ba41a941a841
private theorem box12133_12_gram205_checked : box12133_12_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram204_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram205_run (by decide +kernel)

private def box12133_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram204_right.bind (run row12133Orientation.signs 3 0x805151a9a941))).map Grid.toRows)
private def box12133_12_gram206_run0 : Option (Grid 12) := box12133_12_gram206_run0Rows.map Grid.ofRows
private theorem box12133_12_gram206_run0_eq : (box12133_12_gram204_right.bind (run row12133Orientation.signs 3 0x805151a9a941)) = box12133_12_gram206_run0 := by decide +kernel

private theorem box12133_12_gram206_run : box12133_12_gram204_right.bind (run row12133Orientation.signs 3 0x805151a9a941) = box12133_12_gram206_run0 :=
  box12133_12_gram206_run0_eq

def box12133_12_gram206 : Tree 12 := .close 3 0x805151a9a941
private theorem box12133_12_gram206_checked : box12133_12_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram204_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram206_run (by decide +kernel)

def box12133_12_gram204 : Tree 12 := .split 19 0xa05151a9509851a4903154b8b398b4819381a941a041b58051b8b198b0989384918490844081 1 10 (83463907873264) box12133_12_gram205 box12133_12_gram206
private theorem box12133_12_gram204_checked : box12133_12_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram203_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram204_run box12133_12_gram204_left_eq box12133_12_gram204_right_eq box12133_12_gram205_checked box12133_12_gram206_checked

private def box12133_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram203_right.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b498b098ba81a841))).map Grid.toRows)
private def box12133_12_gram207_run0 : Option (Grid 12) := box12133_12_gram207_run0Rows.map Grid.ofRows
private theorem box12133_12_gram207_run0_eq : (box12133_12_gram203_right.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b498b098ba81a841)) = box12133_12_gram207_run0 := by decide +kernel

private theorem box12133_12_gram207_run : box12133_12_gram203_right.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b498b098ba81a841) = box12133_12_gram207_run0 :=
  box12133_12_gram207_run0_eq

def box12133_12_gram207 : Tree 12 := .close 15 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b498b098ba81a841
private theorem box12133_12_gram207_checked : box12133_12_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram203_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram207_run (by decide +kernel)

def box12133_12_gram203 : Tree 12 := .split 9 0xb5809081b0319031b1989384918443818031 4 8 (45519169368483) box12133_12_gram204 box12133_12_gram207
private theorem box12133_12_gram203_checked : box12133_12_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram193_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram203_run box12133_12_gram203_left_eq box12133_12_gram203_right_eq box12133_12_gram204_checked box12133_12_gram207_checked

def box12133_12_gram193 : Tree 12 := .split 0 0x0 1 8 (141863825270063) box12133_12_gram194 box12133_12_gram203
private theorem box12133_12_gram193_checked : box12133_12_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram192_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram193_run box12133_12_gram193_left_eq box12133_12_gram193_right_eq box12133_12_gram194_checked box12133_12_gram203_checked

private theorem box12133_12_gram208_run : box12133_12_gram192_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram192_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram192_right

private def box12133_12_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram192_right 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram208_left : Option (Grid 12) := box12133_12_gram208_leftRows.map Grid.ofRows
private theorem box12133_12_gram208_left_eq : splitChild? row12133Orientation.signs box12133_12_gram192_right 0 0 1 8 (141863825270063) false = box12133_12_gram208_left := by decide +kernel

private def box12133_12_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram192_right 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram208_right : Option (Grid 12) := box12133_12_gram208_rightRows.map Grid.ofRows
private theorem box12133_12_gram208_right_eq : splitChild? row12133Orientation.signs box12133_12_gram192_right 0 0 1 8 (141863825270063) true = box12133_12_gram208_right := by decide +kernel

private def box12133_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram208_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031))).map Grid.toRows)
private def box12133_12_gram209_run0 : Option (Grid 12) := box12133_12_gram209_run0Rows.map Grid.ofRows
private theorem box12133_12_gram209_run0_eq : (box12133_12_gram208_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031)) = box12133_12_gram209_run0 := by decide +kernel

private theorem box12133_12_gram209_run : box12133_12_gram208_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031) = box12133_12_gram209_run0 :=
  box12133_12_gram209_run0_eq

private def box12133_12_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram209_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram209_left : Option (Grid 12) := box12133_12_gram209_leftRows.map Grid.ofRows
private theorem box12133_12_gram209_left_eq : splitChild? row12133Orientation.signs box12133_12_gram209_run0 0 0 4 8 (45519169368483) false = box12133_12_gram209_left := by decide +kernel

private def box12133_12_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram209_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram209_right : Option (Grid 12) := box12133_12_gram209_rightRows.map Grid.ofRows
private theorem box12133_12_gram209_right_eq : splitChild? row12133Orientation.signs box12133_12_gram209_run0 0 0 4 8 (45519169368483) true = box12133_12_gram209_right := by decide +kernel

private def box12133_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram209_left.bind (run row12133Orientation.signs 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841))).map Grid.toRows)
private def box12133_12_gram210_run0 : Option (Grid 12) := box12133_12_gram210_run0Rows.map Grid.ofRows
private theorem box12133_12_gram210_run0_eq : (box12133_12_gram209_left.bind (run row12133Orientation.signs 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841)) = box12133_12_gram210_run0 := by decide +kernel

private theorem box12133_12_gram210_run : box12133_12_gram209_left.bind (run row12133Orientation.signs 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841) = box12133_12_gram210_run0 :=
  box12133_12_gram210_run0_eq

private def box12133_12_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram210_run0 0 0 1 10 (106214206428787) false).map Grid.toRows)
private def box12133_12_gram210_left : Option (Grid 12) := box12133_12_gram210_leftRows.map Grid.ofRows
private theorem box12133_12_gram210_left_eq : splitChild? row12133Orientation.signs box12133_12_gram210_run0 0 0 1 10 (106214206428787) false = box12133_12_gram210_left := by decide +kernel

private def box12133_12_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram210_run0 0 0 1 10 (106214206428787) true).map Grid.toRows)
private def box12133_12_gram210_right : Option (Grid 12) := box12133_12_gram210_rightRows.map Grid.ofRows
private theorem box12133_12_gram210_right_eq : splitChild? row12133Orientation.signs box12133_12_gram210_run0 0 0 1 10 (106214206428787) true = box12133_12_gram210_right := by decide +kernel

private def box12133_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram210_left.bind (run row12133Orientation.signs 24 0xba85518454a1b581518454a1518454a151a4518454a154b851a4b5a154b8ba8551a4b5a154b8ba85b5a1ba81a941a841))).map Grid.toRows)
private def box12133_12_gram211_run0 : Option (Grid 12) := box12133_12_gram211_run0Rows.map Grid.ofRows
private theorem box12133_12_gram211_run0_eq : (box12133_12_gram210_left.bind (run row12133Orientation.signs 24 0xba85518454a1b581518454a1518454a151a4518454a154b851a4b5a154b8ba8551a4b5a154b8ba85b5a1ba81a941a841)) = box12133_12_gram211_run0 := by decide +kernel

private theorem box12133_12_gram211_run : box12133_12_gram210_left.bind (run row12133Orientation.signs 24 0xba85518454a1b581518454a1518454a151a4518454a154b851a4b5a154b8ba8551a4b5a154b8ba85b5a1ba81a941a841) = box12133_12_gram211_run0 :=
  box12133_12_gram211_run0_eq

private def box12133_12_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram211_run0 0 0 1 8 (130742704493633) false).map Grid.toRows)
private def box12133_12_gram211_left : Option (Grid 12) := box12133_12_gram211_leftRows.map Grid.ofRows
private theorem box12133_12_gram211_left_eq : splitChild? row12133Orientation.signs box12133_12_gram211_run0 0 0 1 8 (130742704493633) false = box12133_12_gram211_left := by decide +kernel

private def box12133_12_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram211_run0 0 0 1 8 (130742704493633) true).map Grid.toRows)
private def box12133_12_gram211_right : Option (Grid 12) := box12133_12_gram211_rightRows.map Grid.ofRows
private theorem box12133_12_gram211_right_eq : splitChild? row12133Orientation.signs box12133_12_gram211_run0 0 0 1 8 (130742704493633) true = box12133_12_gram211_right := by decide +kernel

private def box12133_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram211_left.bind (run row12133Orientation.signs 25 0xa2b1ba81a251a2b0b1802130321021ba51b8b198b098a095ba85b584b052b5a1b2a150a1ba81a0819081a251a051a8418031))).map Grid.toRows)
private def box12133_12_gram212_run0 : Option (Grid 12) := box12133_12_gram212_run0Rows.map Grid.ofRows
private theorem box12133_12_gram212_run0_eq : (box12133_12_gram211_left.bind (run row12133Orientation.signs 25 0xa2b1ba81a251a2b0b1802130321021ba51b8b198b098a095ba85b584b052b5a1b2a150a1ba81a0819081a251a051a8418031)) = box12133_12_gram212_run0 := by decide +kernel

private theorem box12133_12_gram212_run : box12133_12_gram211_left.bind (run row12133Orientation.signs 25 0xa2b1ba81a251a2b0b1802130321021ba51b8b198b098a095ba85b584b052b5a1b2a150a1ba81a0819081a251a051a8418031) = box12133_12_gram212_run0 :=
  box12133_12_gram212_run0_eq

def box12133_12_gram212 : Tree 12 := .close 25 0xa2b1ba81a251a2b0b1802130321021ba51b8b198b098a095ba85b584b052b5a1b2a150a1ba81a0819081a251a051a8418031
private theorem box12133_12_gram212_checked : box12133_12_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram211_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram212_run (by decide +kernel)

private def box12133_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram211_right.bind (run row12133Orientation.signs 14 0xb0989084b052b2a150a1ba81b581a08190814081a251a051a8418031))).map Grid.toRows)
private def box12133_12_gram213_run0 : Option (Grid 12) := box12133_12_gram213_run0Rows.map Grid.ofRows
private theorem box12133_12_gram213_run0_eq : (box12133_12_gram211_right.bind (run row12133Orientation.signs 14 0xb0989084b052b2a150a1ba81b581a08190814081a251a051a8418031)) = box12133_12_gram213_run0 := by decide +kernel

private theorem box12133_12_gram213_run : box12133_12_gram211_right.bind (run row12133Orientation.signs 14 0xb0989084b052b2a150a1ba81b581a08190814081a251a051a8418031) = box12133_12_gram213_run0 :=
  box12133_12_gram213_run0_eq

def box12133_12_gram213 : Tree 12 := .close 14 0xb0989084b052b2a150a1ba81b581a08190814081a251a051a8418031
private theorem box12133_12_gram213_checked : box12133_12_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram211_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram213_run (by decide +kernel)

def box12133_12_gram211 : Tree 12 := .split 24 0xba85518454a1b581518454a1518454a151a4518454a154b851a4b5a154b8ba8551a4b5a154b8ba85b5a1ba81a941a841 1 8 (130742704493633) box12133_12_gram212 box12133_12_gram213
private theorem box12133_12_gram211_checked : box12133_12_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram210_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram211_run box12133_12_gram211_left_eq box12133_12_gram211_right_eq box12133_12_gram212_checked box12133_12_gram213_checked

private def box12133_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram210_right.bind (run row12133Orientation.signs 22 0xb052b2a1ba8150a9b0985098a095ba85b584508454a1b5819081a251a051a94151a951b8b19891a4a941a041))).map Grid.toRows)
private def box12133_12_gram214_run0 : Option (Grid 12) := box12133_12_gram214_run0Rows.map Grid.ofRows
private theorem box12133_12_gram214_run0_eq : (box12133_12_gram210_right.bind (run row12133Orientation.signs 22 0xb052b2a1ba8150a9b0985098a095ba85b584508454a1b5819081a251a051a94151a951b8b19891a4a941a041)) = box12133_12_gram214_run0 := by decide +kernel

private theorem box12133_12_gram214_run : box12133_12_gram210_right.bind (run row12133Orientation.signs 22 0xb052b2a1ba8150a9b0985098a095ba85b584508454a1b5819081a251a051a94151a951b8b19891a4a941a041) = box12133_12_gram214_run0 :=
  box12133_12_gram214_run0_eq

def box12133_12_gram214 : Tree 12 := .close 22 0xb052b2a1ba8150a9b0985098a095ba85b584508454a1b5819081a251a051a94151a951b8b19891a4a941a041
private theorem box12133_12_gram214_checked : box12133_12_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram210_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram214_run (by decide +kernel)

def box12133_12_gram210 : Tree 12 := .split 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841 1 10 (106214206428787) box12133_12_gram211 box12133_12_gram214
private theorem box12133_12_gram210_checked : box12133_12_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram209_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram210_run box12133_12_gram210_left_eq box12133_12_gram210_right_eq box12133_12_gram211_checked box12133_12_gram214_checked

private def box12133_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram209_right.bind (run row12133Orientation.signs 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081))).map Grid.toRows)
private def box12133_12_gram215_run0 : Option (Grid 12) := box12133_12_gram215_run0Rows.map Grid.ofRows
private theorem box12133_12_gram215_run0_eq : (box12133_12_gram209_right.bind (run row12133Orientation.signs 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081)) = box12133_12_gram215_run0 := by decide +kernel

private theorem box12133_12_gram215_run : box12133_12_gram209_right.bind (run row12133Orientation.signs 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081) = box12133_12_gram215_run0 :=
  box12133_12_gram215_run0_eq

def box12133_12_gram215 : Tree 12 := .close 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081
private theorem box12133_12_gram215_checked : box12133_12_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram209_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram215_run (by decide +kernel)

def box12133_12_gram209 : Tree 12 := .split 7 0x5098908190319384938143818031 4 8 (45519169368483) box12133_12_gram210 box12133_12_gram215
private theorem box12133_12_gram209_checked : box12133_12_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram208_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram209_run box12133_12_gram209_left_eq box12133_12_gram209_right_eq box12133_12_gram210_checked box12133_12_gram215_checked

private def box12133_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram208_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031))).map Grid.toRows)
private def box12133_12_gram216_run0 : Option (Grid 12) := box12133_12_gram216_run0Rows.map Grid.ofRows
private theorem box12133_12_gram216_run0_eq : (box12133_12_gram208_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031)) = box12133_12_gram216_run0 := by decide +kernel

private theorem box12133_12_gram216_run : box12133_12_gram208_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031) = box12133_12_gram216_run0 :=
  box12133_12_gram216_run0_eq

private def box12133_12_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram216_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram216_left : Option (Grid 12) := box12133_12_gram216_leftRows.map Grid.ofRows
private theorem box12133_12_gram216_left_eq : splitChild? row12133Orientation.signs box12133_12_gram216_run0 0 0 4 8 (45519169368483) false = box12133_12_gram216_left := by decide +kernel

private def box12133_12_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram216_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram216_right : Option (Grid 12) := box12133_12_gram216_rightRows.map Grid.ofRows
private theorem box12133_12_gram216_right_eq : splitChild? row12133Orientation.signs box12133_12_gram216_run0 0 0 4 8 (45519169368483) true = box12133_12_gram216_right := by decide +kernel

private def box12133_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram216_left.bind (run row12133Orientation.signs 29 0x10b3b052b2a150a1b581a251a05151a95098ba8551a45183903154b8b39853989381a941a041b580b498b198b098938491849084ba814081a841))).map Grid.toRows)
private def box12133_12_gram217_run0 : Option (Grid 12) := box12133_12_gram217_run0Rows.map Grid.ofRows
private theorem box12133_12_gram217_run0_eq : (box12133_12_gram216_left.bind (run row12133Orientation.signs 29 0x10b3b052b2a150a1b581a251a05151a95098ba8551a45183903154b8b39853989381a941a041b580b498b198b098938491849084ba814081a841)) = box12133_12_gram217_run0 := by decide +kernel

private theorem box12133_12_gram217_run : box12133_12_gram216_left.bind (run row12133Orientation.signs 29 0x10b3b052b2a150a1b581a251a05151a95098ba8551a45183903154b8b39853989381a941a041b580b498b198b098938491849084ba814081a841) = box12133_12_gram217_run0 :=
  box12133_12_gram217_run0_eq

def box12133_12_gram217 : Tree 12 := .close 29 0x10b3b052b2a150a1b581a251a05151a95098ba8551a45183903154b8b39853989381a941a041b580b498b198b098938491849084ba814081a841
private theorem box12133_12_gram217_checked : box12133_12_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram216_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram217_run (by decide +kernel)

private def box12133_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram216_right.bind (run row12133Orientation.signs 19 0xa15454a154b851a4b5a154b8ba8551a45183ba41b58054b8b4985398b0989384ba814381a841))).map Grid.toRows)
private def box12133_12_gram218_run0 : Option (Grid 12) := box12133_12_gram218_run0Rows.map Grid.ofRows
private theorem box12133_12_gram218_run0_eq : (box12133_12_gram216_right.bind (run row12133Orientation.signs 19 0xa15454a154b851a4b5a154b8ba8551a45183ba41b58054b8b4985398b0989384ba814381a841)) = box12133_12_gram218_run0 := by decide +kernel

private theorem box12133_12_gram218_run : box12133_12_gram216_right.bind (run row12133Orientation.signs 19 0xa15454a154b851a4b5a154b8ba8551a45183ba41b58054b8b4985398b0989384ba814381a841) = box12133_12_gram218_run0 :=
  box12133_12_gram218_run0_eq

def box12133_12_gram218 : Tree 12 := .close 19 0xa15454a154b851a4b5a154b8ba8551a45183ba41b58054b8b4985398b0989384ba814381a841
private theorem box12133_12_gram218_checked : box12133_12_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram216_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram218_run (by decide +kernel)

def box12133_12_gram216 : Tree 12 := .split 9 0xb5809081b0319031b1989384918443818031 4 8 (45519169368483) box12133_12_gram217 box12133_12_gram218
private theorem box12133_12_gram216_checked : box12133_12_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram208_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram216_run box12133_12_gram216_left_eq box12133_12_gram216_right_eq box12133_12_gram217_checked box12133_12_gram218_checked

def box12133_12_gram208 : Tree 12 := .split 0 0x0 1 8 (141863825270063) box12133_12_gram209 box12133_12_gram216
private theorem box12133_12_gram208_checked : box12133_12_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram192_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram208_run box12133_12_gram208_left_eq box12133_12_gram208_right_eq box12133_12_gram209_checked box12133_12_gram216_checked

def box12133_12_gram192 : Tree 12 := .split 1 0x9184 1 10 (94839057151026) box12133_12_gram193 box12133_12_gram208
private theorem box12133_12_gram192_checked : box12133_12_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram191_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram192_run box12133_12_gram192_left_eq box12133_12_gram192_right_eq box12133_12_gram193_checked box12133_12_gram208_checked

private def box12133_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram191_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_12_gram219_run0 : Option (Grid 12) := box12133_12_gram219_run0Rows.map Grid.ofRows
private theorem box12133_12_gram219_run0_eq : (box12133_12_gram191_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_12_gram219_run0 := by decide +kernel

private theorem box12133_12_gram219_run : box12133_12_gram191_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_12_gram219_run0 :=
  box12133_12_gram219_run0_eq

private def box12133_12_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram219_run0 0 0 1 10 (94839057151026) false).map Grid.toRows)
private def box12133_12_gram219_left : Option (Grid 12) := box12133_12_gram219_leftRows.map Grid.ofRows
private theorem box12133_12_gram219_left_eq : splitChild? row12133Orientation.signs box12133_12_gram219_run0 0 0 1 10 (94839057151026) false = box12133_12_gram219_left := by decide +kernel

private def box12133_12_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram219_run0 0 0 1 10 (94839057151026) true).map Grid.toRows)
private def box12133_12_gram219_right : Option (Grid 12) := box12133_12_gram219_rightRows.map Grid.ofRows
private theorem box12133_12_gram219_right_eq : splitChild? row12133Orientation.signs box12133_12_gram219_run0 0 0 1 10 (94839057151026) true = box12133_12_gram219_right := by decide +kernel

private theorem box12133_12_gram220_run : box12133_12_gram219_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram219_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram219_left

private def box12133_12_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram219_left 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram220_left : Option (Grid 12) := box12133_12_gram220_leftRows.map Grid.ofRows
private theorem box12133_12_gram220_left_eq : splitChild? row12133Orientation.signs box12133_12_gram219_left 0 0 1 8 (141863825270063) false = box12133_12_gram220_left := by decide +kernel

private def box12133_12_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram219_left 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram220_right : Option (Grid 12) := box12133_12_gram220_rightRows.map Grid.ofRows
private theorem box12133_12_gram220_right_eq : splitChild? row12133Orientation.signs box12133_12_gram219_left 0 0 1 8 (141863825270063) true = box12133_12_gram220_right := by decide +kernel

private def box12133_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram220_left.bind (run row12133Orientation.signs 11 0x5183b5805340539890b4ba849384b084438140818031))).map Grid.toRows)
private def box12133_12_gram221_run0 : Option (Grid 12) := box12133_12_gram221_run0Rows.map Grid.ofRows
private theorem box12133_12_gram221_run0_eq : (box12133_12_gram220_left.bind (run row12133Orientation.signs 11 0x5183b5805340539890b4ba849384b084438140818031)) = box12133_12_gram221_run0 := by decide +kernel

private theorem box12133_12_gram221_run : box12133_12_gram220_left.bind (run row12133Orientation.signs 11 0x5183b5805340539890b4ba849384b084438140818031) = box12133_12_gram221_run0 :=
  box12133_12_gram221_run0_eq

private def box12133_12_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram221_run0 0 0 4 8 (83381185136534) false).map Grid.toRows)
private def box12133_12_gram221_left : Option (Grid 12) := box12133_12_gram221_leftRows.map Grid.ofRows
private theorem box12133_12_gram221_left_eq : splitChild? row12133Orientation.signs box12133_12_gram221_run0 0 0 4 8 (83381185136534) false = box12133_12_gram221_left := by decide +kernel

private def box12133_12_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram221_run0 0 0 4 8 (83381185136534) true).map Grid.toRows)
private def box12133_12_gram221_right : Option (Grid 12) := box12133_12_gram221_rightRows.map Grid.ofRows
private theorem box12133_12_gram221_right_eq : splitChild? row12133Orientation.signs box12133_12_gram221_run0 0 0 4 8 (83381185136534) true = box12133_12_gram221_right := by decide +kernel

private def box12133_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram221_left.bind (run row12133Orientation.signs 17 0x40b8b062b2a1a251ba41ba8551a4b18460b3518354b8b4985398b1989384b084a841))).map Grid.toRows)
private def box12133_12_gram222_run0 : Option (Grid 12) := box12133_12_gram222_run0Rows.map Grid.ofRows
private theorem box12133_12_gram222_run0_eq : (box12133_12_gram221_left.bind (run row12133Orientation.signs 17 0x40b8b062b2a1a251ba41ba8551a4b18460b3518354b8b4985398b1989384b084a841)) = box12133_12_gram222_run0 := by decide +kernel

private theorem box12133_12_gram222_run : box12133_12_gram221_left.bind (run row12133Orientation.signs 17 0x40b8b062b2a1a251ba41ba8551a4b18460b3518354b8b4985398b1989384b084a841) = box12133_12_gram222_run0 :=
  box12133_12_gram222_run0_eq

def box12133_12_gram222 : Tree 12 := .close 17 0x40b8b062b2a1a251ba41ba8551a4b18460b3518354b8b4985398b1989384b084a841
private theorem box12133_12_gram222_checked : box12133_12_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram221_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram222_run (by decide +kernel)

private def box12133_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram221_right.bind (run row12133Orientation.signs 19 0xa072a2b172b12130321021a5a2b1b2a1ba41b7315180b498b1985098ba85918490844081a841))).map Grid.toRows)
private def box12133_12_gram223_run0 : Option (Grid 12) := box12133_12_gram223_run0Rows.map Grid.ofRows
private theorem box12133_12_gram223_run0_eq : (box12133_12_gram221_right.bind (run row12133Orientation.signs 19 0xa072a2b172b12130321021a5a2b1b2a1ba41b7315180b498b1985098ba85918490844081a841)) = box12133_12_gram223_run0 := by decide +kernel

private theorem box12133_12_gram223_run : box12133_12_gram221_right.bind (run row12133Orientation.signs 19 0xa072a2b172b12130321021a5a2b1b2a1ba41b7315180b498b1985098ba85918490844081a841) = box12133_12_gram223_run0 :=
  box12133_12_gram223_run0_eq

def box12133_12_gram223 : Tree 12 := .close 19 0xa072a2b172b12130321021a5a2b1b2a1ba41b7315180b498b1985098ba85918490844081a841
private theorem box12133_12_gram223_checked : box12133_12_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram221_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram223_run (by decide +kernel)

def box12133_12_gram221 : Tree 12 := .split 11 0x5183b5805340539890b4ba849384b084438140818031 4 8 (83381185136534) box12133_12_gram222 box12133_12_gram223
private theorem box12133_12_gram221_checked : box12133_12_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram220_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram221_run box12133_12_gram221_left_eq box12133_12_gram221_right_eq box12133_12_gram222_checked box12133_12_gram223_checked

private def box12133_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram220_right.bind (run row12133Orientation.signs 9 0x9083b580ba849384b08443814081a8418031))).map Grid.toRows)
private def box12133_12_gram224_run0 : Option (Grid 12) := box12133_12_gram224_run0Rows.map Grid.ofRows
private theorem box12133_12_gram224_run0_eq : (box12133_12_gram220_right.bind (run row12133Orientation.signs 9 0x9083b580ba849384b08443814081a8418031)) = box12133_12_gram224_run0 := by decide +kernel

private theorem box12133_12_gram224_run : box12133_12_gram220_right.bind (run row12133Orientation.signs 9 0x9083b580ba849384b08443814081a8418031) = box12133_12_gram224_run0 :=
  box12133_12_gram224_run0_eq

private def box12133_12_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram224_run0 0 0 4 8 (83381185136534) false).map Grid.toRows)
private def box12133_12_gram224_left : Option (Grid 12) := box12133_12_gram224_leftRows.map Grid.ofRows
private theorem box12133_12_gram224_left_eq : splitChild? row12133Orientation.signs box12133_12_gram224_run0 0 0 4 8 (83381185136534) false = box12133_12_gram224_left := by decide +kernel

private def box12133_12_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram224_run0 0 0 4 8 (83381185136534) true).map Grid.toRows)
private def box12133_12_gram224_right : Option (Grid 12) := box12133_12_gram224_rightRows.map Grid.ofRows
private theorem box12133_12_gram224_right_eq : splitChild? row12133Orientation.signs box12133_12_gram224_run0 0 0 4 8 (83381185136534) true = box12133_12_gram224_right := by decide +kernel

private def box12133_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram224_left.bind (run row12133Orientation.signs 16 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b1989384b084))).map Grid.toRows)
private def box12133_12_gram225_run0 : Option (Grid 12) := box12133_12_gram225_run0Rows.map Grid.ofRows
private theorem box12133_12_gram225_run0_eq : (box12133_12_gram224_left.bind (run row12133Orientation.signs 16 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b1989384b084)) = box12133_12_gram225_run0 := by decide +kernel

private theorem box12133_12_gram225_run : box12133_12_gram224_left.bind (run row12133Orientation.signs 16 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b1989384b084) = box12133_12_gram225_run0 :=
  box12133_12_gram225_run0_eq

def box12133_12_gram225 : Tree 12 := .close 16 0x108551a454b8b5a1ba41ba8551a4b1845183b58054b8b4985398b1989384b084
private theorem box12133_12_gram225_checked : box12133_12_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram224_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram225_run (by decide +kernel)

private def box12133_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram224_right.bind (run row12133Orientation.signs 24 0xa2b1a2512130321021b5b1a451a4b2a1ba4154b8b59851989580b54054b8b498b1985098ba8591849084b0434081a841))).map Grid.toRows)
private def box12133_12_gram226_run0 : Option (Grid 12) := box12133_12_gram226_run0Rows.map Grid.ofRows
private theorem box12133_12_gram226_run0_eq : (box12133_12_gram224_right.bind (run row12133Orientation.signs 24 0xa2b1a2512130321021b5b1a451a4b2a1ba4154b8b59851989580b54054b8b498b1985098ba8591849084b0434081a841)) = box12133_12_gram226_run0 := by decide +kernel

private theorem box12133_12_gram226_run : box12133_12_gram224_right.bind (run row12133Orientation.signs 24 0xa2b1a2512130321021b5b1a451a4b2a1ba4154b8b59851989580b54054b8b498b1985098ba8591849084b0434081a841) = box12133_12_gram226_run0 :=
  box12133_12_gram226_run0_eq

def box12133_12_gram226 : Tree 12 := .close 24 0xa2b1a2512130321021b5b1a451a4b2a1ba4154b8b59851989580b54054b8b498b1985098ba8591849084b0434081a841
private theorem box12133_12_gram226_checked : box12133_12_gram226.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram224_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram226_run (by decide +kernel)

def box12133_12_gram224 : Tree 12 := .split 9 0x9083b580ba849384b08443814081a8418031 4 8 (83381185136534) box12133_12_gram225 box12133_12_gram226
private theorem box12133_12_gram224_checked : box12133_12_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram220_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram224_run box12133_12_gram224_left_eq box12133_12_gram224_right_eq box12133_12_gram225_checked box12133_12_gram226_checked

def box12133_12_gram220 : Tree 12 := .split 0 0x0 1 8 (141863825270063) box12133_12_gram221 box12133_12_gram224
private theorem box12133_12_gram220_checked : box12133_12_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram219_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram220_run box12133_12_gram220_left_eq box12133_12_gram220_right_eq box12133_12_gram221_checked box12133_12_gram224_checked

private theorem box12133_12_gram227_run : box12133_12_gram219_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram219_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram219_right

private def box12133_12_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram219_right 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram227_left : Option (Grid 12) := box12133_12_gram227_leftRows.map Grid.ofRows
private theorem box12133_12_gram227_left_eq : splitChild? row12133Orientation.signs box12133_12_gram219_right 0 0 1 8 (141863825270063) false = box12133_12_gram227_left := by decide +kernel

private def box12133_12_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram219_right 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram227_right : Option (Grid 12) := box12133_12_gram227_rightRows.map Grid.ofRows
private theorem box12133_12_gram227_right_eq : splitChild? row12133Orientation.signs box12133_12_gram219_right 0 0 1 8 (141863825270063) true = box12133_12_gram227_right := by decide +kernel

private def box12133_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram227_left.bind (run row12133Orientation.signs 9 0x51a454b8a041b58090b4ba84b08440818031))).map Grid.toRows)
private def box12133_12_gram228_run0 : Option (Grid 12) := box12133_12_gram228_run0Rows.map Grid.ofRows
private theorem box12133_12_gram228_run0_eq : (box12133_12_gram227_left.bind (run row12133Orientation.signs 9 0x51a454b8a041b58090b4ba84b08440818031)) = box12133_12_gram228_run0 := by decide +kernel

private theorem box12133_12_gram228_run : box12133_12_gram227_left.bind (run row12133Orientation.signs 9 0x51a454b8a041b58090b4ba84b08440818031) = box12133_12_gram228_run0 :=
  box12133_12_gram228_run0_eq

private def box12133_12_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram228_run0 0 0 4 8 (83381185136534) false).map Grid.toRows)
private def box12133_12_gram228_left : Option (Grid 12) := box12133_12_gram228_leftRows.map Grid.ofRows
private theorem box12133_12_gram228_left_eq : splitChild? row12133Orientation.signs box12133_12_gram228_run0 0 0 4 8 (83381185136534) false = box12133_12_gram228_left := by decide +kernel

private def box12133_12_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram228_run0 0 0 4 8 (83381185136534) true).map Grid.toRows)
private def box12133_12_gram228_right : Option (Grid 12) := box12133_12_gram228_rightRows.map Grid.ofRows
private theorem box12133_12_gram228_right_eq : splitChild? row12133Orientation.signs box12133_12_gram228_run0 0 0 4 8 (83381185136534) true = box12133_12_gram228_right := by decide +kernel

private def box12133_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram228_left.bind (run row12133Orientation.signs 20 0xb062b2a1a25160a951b8a6b7a0b4b1a451a4b084ba41a941b73154b8b498b198ba8591849084a841))).map Grid.toRows)
private def box12133_12_gram229_run0 : Option (Grid 12) := box12133_12_gram229_run0Rows.map Grid.ofRows
private theorem box12133_12_gram229_run0_eq : (box12133_12_gram228_left.bind (run row12133Orientation.signs 20 0xb062b2a1a25160a951b8a6b7a0b4b1a451a4b084ba41a941b73154b8b498b198ba8591849084a841)) = box12133_12_gram229_run0 := by decide +kernel

private theorem box12133_12_gram229_run : box12133_12_gram228_left.bind (run row12133Orientation.signs 20 0xb062b2a1a25160a951b8a6b7a0b4b1a451a4b084ba41a941b73154b8b498b198ba8591849084a841) = box12133_12_gram229_run0 :=
  box12133_12_gram229_run0_eq

def box12133_12_gram229 : Tree 12 := .close 20 0xb062b2a1a25160a951b8a6b7a0b4b1a451a4b084ba41a941b73154b8b498b198ba8591849084a841
private theorem box12133_12_gram229_checked : box12133_12_gram229.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram228_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram229_run (by decide +kernel)

private def box12133_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram228_right.bind (run row12133Orientation.signs 25 0xba41ba2121b021a0a210b198a1b481b4a0b4b1a4b084b052b5a1b2a1a251ba41b498b19851985098ba85918490844081a841))).map Grid.toRows)
private def box12133_12_gram230_run0 : Option (Grid 12) := box12133_12_gram230_run0Rows.map Grid.ofRows
private theorem box12133_12_gram230_run0_eq : (box12133_12_gram228_right.bind (run row12133Orientation.signs 25 0xba41ba2121b021a0a210b198a1b481b4a0b4b1a4b084b052b5a1b2a1a251ba41b498b19851985098ba85918490844081a841)) = box12133_12_gram230_run0 := by decide +kernel

private theorem box12133_12_gram230_run : box12133_12_gram228_right.bind (run row12133Orientation.signs 25 0xba41ba2121b021a0a210b198a1b481b4a0b4b1a4b084b052b5a1b2a1a251ba41b498b19851985098ba85918490844081a841) = box12133_12_gram230_run0 :=
  box12133_12_gram230_run0_eq

def box12133_12_gram230 : Tree 12 := .close 25 0xba41ba2121b021a0a210b198a1b481b4a0b4b1a4b084b052b5a1b2a1a251ba41b498b19851985098ba85918490844081a841
private theorem box12133_12_gram230_checked : box12133_12_gram230.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram228_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram230_run (by decide +kernel)

def box12133_12_gram228 : Tree 12 := .split 9 0x51a454b8a041b58090b4ba84b08440818031 4 8 (83381185136534) box12133_12_gram229 box12133_12_gram230
private theorem box12133_12_gram228_checked : box12133_12_gram228.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram227_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram228_run box12133_12_gram228_left_eq box12133_12_gram228_right_eq box12133_12_gram229_checked box12133_12_gram230_checked

private def box12133_12_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram227_right.bind (run row12133Orientation.signs 8 0x9083b580ba849384b084438140818031))).map Grid.toRows)
private def box12133_12_gram231_run0 : Option (Grid 12) := box12133_12_gram231_run0Rows.map Grid.ofRows
private theorem box12133_12_gram231_run0_eq : (box12133_12_gram227_right.bind (run row12133Orientation.signs 8 0x9083b580ba849384b084438140818031)) = box12133_12_gram231_run0 := by decide +kernel

private theorem box12133_12_gram231_run : box12133_12_gram227_right.bind (run row12133Orientation.signs 8 0x9083b580ba849384b084438140818031) = box12133_12_gram231_run0 :=
  box12133_12_gram231_run0_eq

private def box12133_12_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram231_run0 0 0 4 8 (83381185136534) false).map Grid.toRows)
private def box12133_12_gram231_left : Option (Grid 12) := box12133_12_gram231_leftRows.map Grid.ofRows
private theorem box12133_12_gram231_left_eq : splitChild? row12133Orientation.signs box12133_12_gram231_run0 0 0 4 8 (83381185136534) false = box12133_12_gram231_left := by decide +kernel

private def box12133_12_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram231_run0 0 0 4 8 (83381185136534) true).map Grid.toRows)
private def box12133_12_gram231_right : Option (Grid 12) := box12133_12_gram231_rightRows.map Grid.ofRows
private theorem box12133_12_gram231_right_eq : splitChild? row12133Orientation.signs box12133_12_gram231_run0 0 0 4 8 (83381185136534) true = box12133_12_gram231_right := by decide +kernel

private def box12133_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram231_left.bind (run row12133Orientation.signs 13 0xba51ba4151a951b8b1a451a4b184a94154b8b498ba859184a841))).map Grid.toRows)
private def box12133_12_gram232_run0 : Option (Grid 12) := box12133_12_gram232_run0Rows.map Grid.ofRows
private theorem box12133_12_gram232_run0_eq : (box12133_12_gram231_left.bind (run row12133Orientation.signs 13 0xba51ba4151a951b8b1a451a4b184a94154b8b498ba859184a841)) = box12133_12_gram232_run0 := by decide +kernel

private theorem box12133_12_gram232_run : box12133_12_gram231_left.bind (run row12133Orientation.signs 13 0xba51ba4151a951b8b1a451a4b184a94154b8b498ba859184a841) = box12133_12_gram232_run0 :=
  box12133_12_gram232_run0_eq

def box12133_12_gram232 : Tree 12 := .close 13 0xba51ba4151a951b8b1a451a4b184a94154b8b498ba859184a841
private theorem box12133_12_gram232_checked : box12133_12_gram232.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram231_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram232_run (by decide +kernel)

private def box12133_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram231_right.bind (run row12133Orientation.signs 18 0xba41b198ba85a8b481b4b1a4ba41b54054b8b498b1985098ba8591849084b0434081a841))).map Grid.toRows)
private def box12133_12_gram233_run0 : Option (Grid 12) := box12133_12_gram233_run0Rows.map Grid.ofRows
private theorem box12133_12_gram233_run0_eq : (box12133_12_gram231_right.bind (run row12133Orientation.signs 18 0xba41b198ba85a8b481b4b1a4ba41b54054b8b498b1985098ba8591849084b0434081a841)) = box12133_12_gram233_run0 := by decide +kernel

private theorem box12133_12_gram233_run : box12133_12_gram231_right.bind (run row12133Orientation.signs 18 0xba41b198ba85a8b481b4b1a4ba41b54054b8b498b1985098ba8591849084b0434081a841) = box12133_12_gram233_run0 :=
  box12133_12_gram233_run0_eq

def box12133_12_gram233 : Tree 12 := .close 18 0xba41b198ba85a8b481b4b1a4ba41b54054b8b498b1985098ba8591849084b0434081a841
private theorem box12133_12_gram233_checked : box12133_12_gram233.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram231_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram233_run (by decide +kernel)

def box12133_12_gram231 : Tree 12 := .split 8 0x9083b580ba849384b084438140818031 4 8 (83381185136534) box12133_12_gram232 box12133_12_gram233
private theorem box12133_12_gram231_checked : box12133_12_gram231.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram227_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram231_run box12133_12_gram231_left_eq box12133_12_gram231_right_eq box12133_12_gram232_checked box12133_12_gram233_checked

def box12133_12_gram227 : Tree 12 := .split 0 0x0 1 8 (141863825270063) box12133_12_gram228 box12133_12_gram231
private theorem box12133_12_gram227_checked : box12133_12_gram227.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram219_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram227_run box12133_12_gram227_left_eq box12133_12_gram227_right_eq box12133_12_gram228_checked box12133_12_gram231_checked

def box12133_12_gram219 : Tree 12 := .split 1 0xb498 1 10 (94839057151026) box12133_12_gram220 box12133_12_gram227
private theorem box12133_12_gram219_checked : box12133_12_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram191_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram219_run box12133_12_gram219_left_eq box12133_12_gram219_right_eq box12133_12_gram220_checked box12133_12_gram227_checked

def box12133_12_gram191 : Tree 12 := .split 0 0x0 4 8 (64450177252509) box12133_12_gram192 box12133_12_gram219
theorem box12133_12_gram191_checked : box12133_12_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram190_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram191_run box12133_12_gram191_left_eq box12133_12_gram191_right_eq box12133_12_gram192_checked box12133_12_gram219_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
