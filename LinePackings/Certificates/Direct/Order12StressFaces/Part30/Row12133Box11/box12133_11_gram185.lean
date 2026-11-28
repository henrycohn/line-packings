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
private theorem box12133_11_gram185_run : box12133_11_gram184_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram184_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram184_left

private def box12133_11_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram184_left 0 0 4 8 (63506969555342) false).map Grid.toRows)
private def box12133_11_gram185_left : Option (Grid 12) := box12133_11_gram185_leftRows.map Grid.ofRows
private theorem box12133_11_gram185_left_eq : splitChild? row12133Orientation.signs box12133_11_gram184_left 0 0 4 8 (63506969555342) false = box12133_11_gram185_left := by decide +kernel

private def box12133_11_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram184_left 0 0 4 8 (63506969555342) true).map Grid.toRows)
private def box12133_11_gram185_right : Option (Grid 12) := box12133_11_gram185_rightRows.map Grid.ofRows
private theorem box12133_11_gram185_right_eq : splitChild? row12133Orientation.signs box12133_11_gram184_left 0 0 4 8 (63506969555342) true = box12133_11_gram185_right := by decide +kernel

private def box12133_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram185_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_11_gram186_run0 : Option (Grid 12) := box12133_11_gram186_run0Rows.map Grid.ofRows
private theorem box12133_11_gram186_run0_eq : (box12133_11_gram185_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_11_gram186_run0 := by decide +kernel

private theorem box12133_11_gram186_run : box12133_11_gram185_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_11_gram186_run0 :=
  box12133_11_gram186_run0_eq

private def box12133_11_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram186_run0 0 0 1 10 (94017899261326) false).map Grid.toRows)
private def box12133_11_gram186_left : Option (Grid 12) := box12133_11_gram186_leftRows.map Grid.ofRows
private theorem box12133_11_gram186_left_eq : splitChild? row12133Orientation.signs box12133_11_gram186_run0 0 0 1 10 (94017899261326) false = box12133_11_gram186_left := by decide +kernel

private def box12133_11_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram186_run0 0 0 1 10 (94017899261326) true).map Grid.toRows)
private def box12133_11_gram186_right : Option (Grid 12) := box12133_11_gram186_rightRows.map Grid.ofRows
private theorem box12133_11_gram186_right_eq : splitChild? row12133Orientation.signs box12133_11_gram186_run0 0 0 1 10 (94017899261326) true = box12133_11_gram186_right := by decide +kernel

private theorem box12133_11_gram187_run : box12133_11_gram186_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram186_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram186_left

private def box12133_11_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram186_left 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram187_left : Option (Grid 12) := box12133_11_gram187_leftRows.map Grid.ofRows
private theorem box12133_11_gram187_left_eq : splitChild? row12133Orientation.signs box12133_11_gram186_left 0 0 1 8 (141247229609602) false = box12133_11_gram187_left := by decide +kernel

private def box12133_11_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram186_left 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram187_right : Option (Grid 12) := box12133_11_gram187_rightRows.map Grid.ofRows
private theorem box12133_11_gram187_right_eq : splitChild? row12133Orientation.signs box12133_11_gram186_left 0 0 1 8 (141247229609602) true = box12133_11_gram187_right := by decide +kernel

private def box12133_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram187_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031))).map Grid.toRows)
private def box12133_11_gram188_run0 : Option (Grid 12) := box12133_11_gram188_run0Rows.map Grid.ofRows
private theorem box12133_11_gram188_run0_eq : (box12133_11_gram187_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031)) = box12133_11_gram188_run0 := by decide +kernel

private theorem box12133_11_gram188_run : box12133_11_gram187_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031) = box12133_11_gram188_run0 :=
  box12133_11_gram188_run0_eq

private def box12133_11_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram188_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram188_left : Option (Grid 12) := box12133_11_gram188_leftRows.map Grid.ofRows
private theorem box12133_11_gram188_left_eq : splitChild? row12133Orientation.signs box12133_11_gram188_run0 0 0 4 8 (44501469980220) false = box12133_11_gram188_left := by decide +kernel

private def box12133_11_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram188_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram188_right : Option (Grid 12) := box12133_11_gram188_rightRows.map Grid.ofRows
private theorem box12133_11_gram188_right_eq : splitChild? row12133Orientation.signs box12133_11_gram188_run0 0 0 4 8 (44501469980220) true = box12133_11_gram188_right := by decide +kernel

private def box12133_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram188_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081))).map Grid.toRows)
private def box12133_11_gram189_run0 : Option (Grid 12) := box12133_11_gram189_run0Rows.map Grid.ofRows
private theorem box12133_11_gram189_run0_eq : (box12133_11_gram188_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081)) = box12133_11_gram189_run0 := by decide +kernel

private theorem box12133_11_gram189_run : box12133_11_gram188_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081) = box12133_11_gram189_run0 :=
  box12133_11_gram189_run0_eq

private def box12133_11_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram189_run0 0 0 1 10 (82597577785288) false).map Grid.toRows)
private def box12133_11_gram189_left : Option (Grid 12) := box12133_11_gram189_leftRows.map Grid.ofRows
private theorem box12133_11_gram189_left_eq : splitChild? row12133Orientation.signs box12133_11_gram189_run0 0 0 1 10 (82597577785288) false = box12133_11_gram189_left := by decide +kernel

private def box12133_11_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram189_run0 0 0 1 10 (82597577785288) true).map Grid.toRows)
private def box12133_11_gram189_right : Option (Grid 12) := box12133_11_gram189_rightRows.map Grid.ofRows
private theorem box12133_11_gram189_right_eq : splitChild? row12133Orientation.signs box12133_11_gram189_run0 0 0 1 10 (82597577785288) true = box12133_11_gram189_right := by decide +kernel

private def box12133_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram189_left.bind (run row12133Orientation.signs 5 0xba8551a942a1a941a841))).map Grid.toRows)
private def box12133_11_gram190_run0 : Option (Grid 12) := box12133_11_gram190_run0Rows.map Grid.ofRows
private theorem box12133_11_gram190_run0_eq : (box12133_11_gram189_left.bind (run row12133Orientation.signs 5 0xba8551a942a1a941a841)) = box12133_11_gram190_run0 := by decide +kernel

private theorem box12133_11_gram190_run : box12133_11_gram189_left.bind (run row12133Orientation.signs 5 0xba8551a942a1a941a841) = box12133_11_gram190_run0 :=
  box12133_11_gram190_run0_eq

private def box12133_11_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram190_run0 0 0 1 8 (130084915540918) false).map Grid.toRows)
private def box12133_11_gram190_left : Option (Grid 12) := box12133_11_gram190_leftRows.map Grid.ofRows
private theorem box12133_11_gram190_left_eq : splitChild? row12133Orientation.signs box12133_11_gram190_run0 0 0 1 8 (130084915540918) false = box12133_11_gram190_left := by decide +kernel

private def box12133_11_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram190_run0 0 0 1 8 (130084915540918) true).map Grid.toRows)
private def box12133_11_gram190_right : Option (Grid 12) := box12133_11_gram190_rightRows.map Grid.ofRows
private theorem box12133_11_gram190_right_eq : splitChild? row12133Orientation.signs box12133_11_gram190_run0 0 0 1 8 (130084915540918) true = box12133_11_gram190_right := by decide +kernel

private def box12133_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram190_left.bind (run row12133Orientation.signs 32 0xa032a3b1a2b132b1b2a1b381a251ba41ba21b321a2b081b0b490b18051802130321021ba90b8ba85a08550b2b052b5a1b2a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b098ba859084b5a1ba81438190814081a8418031))).map Grid.toRows)
private def box12133_11_gram191_run0 : Option (Grid 12) := box12133_11_gram191_run0Rows.map Grid.ofRows
private theorem box12133_11_gram191_run0_eq : (box12133_11_gram190_left.bind (run row12133Orientation.signs 32 0xa032a3b1a2b132b1b2a1b381a251ba41ba21b321a2b081b0b490b18051802130321021ba90b8ba85a08550b2b052b5a1b2a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b098ba859084b5a1ba81438190814081a8418031)) = box12133_11_gram191_run0 := by decide +kernel

private def box12133_11_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram191_run0.bind (run row12133Orientation.signs 15 0xa032a3b1a2b132b1b2a1b381a251ba41ba21b321a2b081b0b490b1805180))).map Grid.toRows)
private def box12133_11_gram191_run32 : Option (Grid 12) := box12133_11_gram191_run32Rows.map Grid.ofRows
private theorem box12133_11_gram191_run32_eq : (box12133_11_gram191_run0.bind (run row12133Orientation.signs 15 0xa032a3b1a2b132b1b2a1b381a251ba41ba21b321a2b081b0b490b1805180)) = box12133_11_gram191_run32 := by decide +kernel

private theorem box12133_11_gram191_run : box12133_11_gram190_left.bind (run row12133Orientation.signs 47 0xa032a3b1a2b132b1b2a1b381a251ba41ba21b321a2b081b0b490b18051802130321021ba90b8ba85a08550b2b052b5a1b2a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b098ba859084b5a1ba81438190814081a8418031) = box12133_11_gram191_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0xa032a3b1a2b132b1b2a1b381a251ba41ba21b321a2b081b0b490b18051802130321021ba90b8ba85a08550b2b052b5a1b2a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b098ba859084b5a1ba81438190814081a8418031 box12133_11_gram191_run0_eq (box12133_11_gram191_run32_eq)

def box12133_11_gram191 : Tree 12 := .close 47 0xa032a3b1a2b132b1b2a1b381a251ba41ba21b321a2b081b0b490b18051802130321021ba90b8ba85a08550b2b052b5a1b2a1a251a890213050a9ba85b5a1ba81a0413240421051b8b198b098ba859084b5a1ba81438190814081a8418031
private theorem box12133_11_gram191_checked : box12133_11_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram190_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram191_run (by decide +kernel)

private def box12133_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram190_right.bind (run row12133Orientation.signs 19 0x90b8b052b5a1b2a150a1ba81a251a04151b8b1985098ba859184b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_11_gram192_run0 : Option (Grid 12) := box12133_11_gram192_run0Rows.map Grid.ofRows
private theorem box12133_11_gram192_run0_eq : (box12133_11_gram190_right.bind (run row12133Orientation.signs 19 0x90b8b052b5a1b2a150a1ba81a251a04151b8b1985098ba859184b5a1ba8190814081a8418031)) = box12133_11_gram192_run0 := by decide +kernel

private theorem box12133_11_gram192_run : box12133_11_gram190_right.bind (run row12133Orientation.signs 19 0x90b8b052b5a1b2a150a1ba81a251a04151b8b1985098ba859184b5a1ba8190814081a8418031) = box12133_11_gram192_run0 :=
  box12133_11_gram192_run0_eq

def box12133_11_gram192 : Tree 12 := .close 19 0x90b8b052b5a1b2a150a1ba81a251a04151b8b1985098ba859184b5a1ba8190814081a8418031
private theorem box12133_11_gram192_checked : box12133_11_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram192_run (by decide +kernel)

def box12133_11_gram190 : Tree 12 := .split 5 0xba8551a942a1a941a841 1 8 (130084915540918) box12133_11_gram191 box12133_11_gram192
private theorem box12133_11_gram190_checked : box12133_11_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram189_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram190_run box12133_11_gram190_left_eq box12133_11_gram190_right_eq box12133_11_gram191_checked box12133_11_gram192_checked

private def box12133_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram189_right.bind (run row12133Orientation.signs 8 0xba85b5a1ba8551a9ba81a941a841a041))).map Grid.toRows)
private def box12133_11_gram193_run0 : Option (Grid 12) := box12133_11_gram193_run0Rows.map Grid.ofRows
private theorem box12133_11_gram193_run0_eq : (box12133_11_gram189_right.bind (run row12133Orientation.signs 8 0xba85b5a1ba8551a9ba81a941a841a041)) = box12133_11_gram193_run0 := by decide +kernel

private theorem box12133_11_gram193_run : box12133_11_gram189_right.bind (run row12133Orientation.signs 8 0xba85b5a1ba8551a9ba81a941a841a041) = box12133_11_gram193_run0 :=
  box12133_11_gram193_run0_eq

private def box12133_11_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram193_run0 0 0 1 8 (130084915540918) false).map Grid.toRows)
private def box12133_11_gram193_left : Option (Grid 12) := box12133_11_gram193_leftRows.map Grid.ofRows
private theorem box12133_11_gram193_left_eq : splitChild? row12133Orientation.signs box12133_11_gram193_run0 0 0 1 8 (130084915540918) false = box12133_11_gram193_left := by decide +kernel

private def box12133_11_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram193_run0 0 0 1 8 (130084915540918) true).map Grid.toRows)
private def box12133_11_gram193_right : Option (Grid 12) := box12133_11_gram193_rightRows.map Grid.ofRows
private theorem box12133_11_gram193_right_eq : splitChild? row12133Orientation.signs box12133_11_gram193_run0 0 0 1 8 (130084915540918) true = box12133_11_gram193_right := by decide +kernel

private def box12133_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram193_left.bind (run row12133Orientation.signs 32 0xb32121b0b2a0b1802130321021baba85a08550b2b052b5a1b2a1ba81a251a041a84050a951b8b398b198b0985098a095ba8593849084b5a150a1ba8193814381a08190814081a8418031))).map Grid.toRows)
private def box12133_11_gram194_run0 : Option (Grid 12) := box12133_11_gram194_run0Rows.map Grid.ofRows
private theorem box12133_11_gram194_run0_eq : (box12133_11_gram193_left.bind (run row12133Orientation.signs 32 0xb32121b0b2a0b1802130321021baba85a08550b2b052b5a1b2a1ba81a251a041a84050a951b8b398b198b0985098a095ba8593849084b5a150a1ba8193814381a08190814081a8418031)) = box12133_11_gram194_run0 := by decide +kernel

private def box12133_11_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram194_run0.bind (run row12133Orientation.signs 5 0xb32121b0b2a0b1802130))).map Grid.toRows)
private def box12133_11_gram194_run32 : Option (Grid 12) := box12133_11_gram194_run32Rows.map Grid.ofRows
private theorem box12133_11_gram194_run32_eq : (box12133_11_gram194_run0.bind (run row12133Orientation.signs 5 0xb32121b0b2a0b1802130)) = box12133_11_gram194_run32 := by decide +kernel

private theorem box12133_11_gram194_run : box12133_11_gram193_left.bind (run row12133Orientation.signs 37 0xb32121b0b2a0b1802130321021baba85a08550b2b052b5a1b2a1ba81a251a041a84050a951b8b398b198b0985098a095ba8593849084b5a150a1ba8193814381a08190814081a8418031) = box12133_11_gram194_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb32121b0b2a0b1802130321021baba85a08550b2b052b5a1b2a1ba81a251a041a84050a951b8b398b198b0985098a095ba8593849084b5a150a1ba8193814381a08190814081a8418031 box12133_11_gram194_run0_eq (box12133_11_gram194_run32_eq)

def box12133_11_gram194 : Tree 12 := .close 37 0xb32121b0b2a0b1802130321021baba85a08550b2b052b5a1b2a1ba81a251a041a84050a951b8b398b198b0985098a095ba8593849084b5a150a1ba8193814381a08190814081a8418031
private theorem box12133_11_gram194_checked : box12133_11_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram193_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram194_run (by decide +kernel)

private def box12133_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram193_right.bind (run row12133Orientation.signs 15 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba8590814081a8418031))).map Grid.toRows)
private def box12133_11_gram195_run0 : Option (Grid 12) := box12133_11_gram195_run0Rows.map Grid.ofRows
private theorem box12133_11_gram195_run0_eq : (box12133_11_gram193_right.bind (run row12133Orientation.signs 15 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba8590814081a8418031)) = box12133_11_gram195_run0 := by decide +kernel

private theorem box12133_11_gram195_run : box12133_11_gram193_right.bind (run row12133Orientation.signs 15 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba8590814081a8418031) = box12133_11_gram195_run0 :=
  box12133_11_gram195_run0_eq

def box12133_11_gram195 : Tree 12 := .close 15 0xb052b5a1b2a150a1ba81a04151b8b198b0985098ba8590814081a8418031
private theorem box12133_11_gram195_checked : box12133_11_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram193_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram195_run (by decide +kernel)

def box12133_11_gram193 : Tree 12 := .split 8 0xba85b5a1ba8551a9ba81a941a841a041 1 8 (130084915540918) box12133_11_gram194 box12133_11_gram195
private theorem box12133_11_gram193_checked : box12133_11_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram189_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram193_run box12133_11_gram193_left_eq box12133_11_gram193_right_eq box12133_11_gram194_checked box12133_11_gram195_checked

def box12133_11_gram189 : Tree 12 := .split 10 0x51a454b8b58051b8b498b198b098918490844081 1 10 (82597577785288) box12133_11_gram190 box12133_11_gram193
private theorem box12133_11_gram189_checked : box12133_11_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram188_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram189_run box12133_11_gram189_left_eq box12133_11_gram189_right_eq box12133_11_gram190_checked box12133_11_gram193_checked

private def box12133_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram188_right.bind (run row12133Orientation.signs 19 0xb052b581508151a4b24354b842a5b58054b8b184b084b5804210b498b198b098509890844081))).map Grid.toRows)
private def box12133_11_gram196_run0 : Option (Grid 12) := box12133_11_gram196_run0Rows.map Grid.ofRows
private theorem box12133_11_gram196_run0_eq : (box12133_11_gram188_right.bind (run row12133Orientation.signs 19 0xb052b581508151a4b24354b842a5b58054b8b184b084b5804210b498b198b098509890844081)) = box12133_11_gram196_run0 := by decide +kernel

private theorem box12133_11_gram196_run : box12133_11_gram188_right.bind (run row12133Orientation.signs 19 0xb052b581508151a4b24354b842a5b58054b8b184b084b5804210b498b198b098509890844081) = box12133_11_gram196_run0 :=
  box12133_11_gram196_run0_eq

def box12133_11_gram196 : Tree 12 := .close 19 0xb052b581508151a4b24354b842a5b58054b8b184b084b5804210b498b198b098509890844081
private theorem box12133_11_gram196_checked : box12133_11_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram188_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram196_run (by decide +kernel)

def box12133_11_gram188 : Tree 12 := .split 7 0x5098908190319384938143818031 4 8 (44501469980220) box12133_11_gram189 box12133_11_gram196
private theorem box12133_11_gram188_checked : box12133_11_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram187_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram188_run box12133_11_gram188_left_eq box12133_11_gram188_right_eq box12133_11_gram189_checked box12133_11_gram196_checked

private def box12133_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram187_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031))).map Grid.toRows)
private def box12133_11_gram197_run0 : Option (Grid 12) := box12133_11_gram197_run0Rows.map Grid.ofRows
private theorem box12133_11_gram197_run0_eq : (box12133_11_gram187_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031)) = box12133_11_gram197_run0 := by decide +kernel

private theorem box12133_11_gram197_run : box12133_11_gram187_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031) = box12133_11_gram197_run0 :=
  box12133_11_gram197_run0_eq

private def box12133_11_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram197_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram197_left : Option (Grid 12) := box12133_11_gram197_leftRows.map Grid.ofRows
private theorem box12133_11_gram197_left_eq : splitChild? row12133Orientation.signs box12133_11_gram197_run0 0 0 4 8 (44501469980220) false = box12133_11_gram197_left := by decide +kernel

private def box12133_11_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram197_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram197_right : Option (Grid 12) := box12133_11_gram197_rightRows.map Grid.ofRows
private theorem box12133_11_gram197_right_eq : splitChild? row12133Orientation.signs box12133_11_gram197_run0 0 0 4 8 (44501469980220) true = box12133_11_gram197_right := by decide +kernel

private def box12133_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram197_left.bind (run row12133Orientation.signs 28 0xba855183a89054b8a095b581a05151a950a9509851a4903154b853989381a941a0414031b58051b8b498b198b0989384918490844081a841))).map Grid.toRows)
private def box12133_11_gram198_run0 : Option (Grid 12) := box12133_11_gram198_run0Rows.map Grid.ofRows
private theorem box12133_11_gram198_run0_eq : (box12133_11_gram197_left.bind (run row12133Orientation.signs 28 0xba855183a89054b8a095b581a05151a950a9509851a4903154b853989381a941a0414031b58051b8b498b198b0989384918490844081a841)) = box12133_11_gram198_run0 := by decide +kernel

private theorem box12133_11_gram198_run : box12133_11_gram197_left.bind (run row12133Orientation.signs 28 0xba855183a89054b8a095b581a05151a950a9509851a4903154b853989381a941a0414031b58051b8b498b198b0989384918490844081a841) = box12133_11_gram198_run0 :=
  box12133_11_gram198_run0_eq

private def box12133_11_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram198_run0 0 0 1 10 (82597577785288) false).map Grid.toRows)
private def box12133_11_gram198_left : Option (Grid 12) := box12133_11_gram198_leftRows.map Grid.ofRows
private theorem box12133_11_gram198_left_eq : splitChild? row12133Orientation.signs box12133_11_gram198_run0 0 0 1 10 (82597577785288) false = box12133_11_gram198_left := by decide +kernel

private def box12133_11_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram198_run0 0 0 1 10 (82597577785288) true).map Grid.toRows)
private def box12133_11_gram198_right : Option (Grid 12) := box12133_11_gram198_rightRows.map Grid.ofRows
private theorem box12133_11_gram198_right_eq : splitChild? row12133Orientation.signs box12133_11_gram198_run0 0 0 1 10 (82597577785288) true = box12133_11_gram198_right := by decide +kernel

private def box12133_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram198_left.bind (run row12133Orientation.signs 17 0xb052b2a1a2512130321021ba51a950a9b098ba85b584b5a154a1ba81a251a941a841))).map Grid.toRows)
private def box12133_11_gram199_run0 : Option (Grid 12) := box12133_11_gram199_run0Rows.map Grid.ofRows
private theorem box12133_11_gram199_run0_eq : (box12133_11_gram198_left.bind (run row12133Orientation.signs 17 0xb052b2a1a2512130321021ba51a950a9b098ba85b584b5a154a1ba81a251a941a841)) = box12133_11_gram199_run0 := by decide +kernel

private theorem box12133_11_gram199_run : box12133_11_gram198_left.bind (run row12133Orientation.signs 17 0xb052b2a1a2512130321021ba51a950a9b098ba85b584b5a154a1ba81a251a941a841) = box12133_11_gram199_run0 :=
  box12133_11_gram199_run0_eq

def box12133_11_gram199 : Tree 12 := .close 17 0xb052b2a1a2512130321021ba51a950a9b098ba85b584b5a154a1ba81a251a941a841
private theorem box12133_11_gram199_checked : box12133_11_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram198_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram199_run (by decide +kernel)

private def box12133_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram198_right.bind (run row12133Orientation.signs 3 0x805151a9a941))).map Grid.toRows)
private def box12133_11_gram200_run0 : Option (Grid 12) := box12133_11_gram200_run0Rows.map Grid.ofRows
private theorem box12133_11_gram200_run0_eq : (box12133_11_gram198_right.bind (run row12133Orientation.signs 3 0x805151a9a941)) = box12133_11_gram200_run0 := by decide +kernel

private theorem box12133_11_gram200_run : box12133_11_gram198_right.bind (run row12133Orientation.signs 3 0x805151a9a941) = box12133_11_gram200_run0 :=
  box12133_11_gram200_run0_eq

def box12133_11_gram200 : Tree 12 := .close 3 0x805151a9a941
private theorem box12133_11_gram200_checked : box12133_11_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram198_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram200_run (by decide +kernel)

def box12133_11_gram198 : Tree 12 := .split 28 0xba855183a89054b8a095b581a05151a950a9509851a4903154b853989381a941a0414031b58051b8b498b198b0989384918490844081a841 1 10 (82597577785288) box12133_11_gram199 box12133_11_gram200
private theorem box12133_11_gram198_checked : box12133_11_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram197_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram198_run box12133_11_gram198_left_eq box12133_11_gram198_right_eq box12133_11_gram199_checked box12133_11_gram200_checked

private def box12133_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram197_right.bind (run row12133Orientation.signs 13 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498ba81a841))).map Grid.toRows)
private def box12133_11_gram201_run0 : Option (Grid 12) := box12133_11_gram201_run0Rows.map Grid.ofRows
private theorem box12133_11_gram201_run0_eq : (box12133_11_gram197_right.bind (run row12133Orientation.signs 13 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498ba81a841)) = box12133_11_gram201_run0 := by decide +kernel

private theorem box12133_11_gram201_run : box12133_11_gram197_right.bind (run row12133Orientation.signs 13 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498ba81a841) = box12133_11_gram201_run0 :=
  box12133_11_gram201_run0_eq

def box12133_11_gram201 : Tree 12 := .close 13 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498ba81a841
private theorem box12133_11_gram201_checked : box12133_11_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram197_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram201_run (by decide +kernel)

def box12133_11_gram197 : Tree 12 := .split 9 0xb5809081b0319031b1989384918443818031 4 8 (44501469980220) box12133_11_gram198 box12133_11_gram201
private theorem box12133_11_gram197_checked : box12133_11_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram187_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram197_run box12133_11_gram197_left_eq box12133_11_gram197_right_eq box12133_11_gram198_checked box12133_11_gram201_checked

def box12133_11_gram187 : Tree 12 := .split 0 0x0 1 8 (141247229609602) box12133_11_gram188 box12133_11_gram197
private theorem box12133_11_gram187_checked : box12133_11_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram186_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram187_run box12133_11_gram187_left_eq box12133_11_gram187_right_eq box12133_11_gram188_checked box12133_11_gram197_checked

private theorem box12133_11_gram202_run : box12133_11_gram186_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram186_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram186_right

private def box12133_11_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram186_right 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram202_left : Option (Grid 12) := box12133_11_gram202_leftRows.map Grid.ofRows
private theorem box12133_11_gram202_left_eq : splitChild? row12133Orientation.signs box12133_11_gram186_right 0 0 1 8 (141247229609602) false = box12133_11_gram202_left := by decide +kernel

private def box12133_11_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram186_right 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram202_right : Option (Grid 12) := box12133_11_gram202_rightRows.map Grid.ofRows
private theorem box12133_11_gram202_right_eq : splitChild? row12133Orientation.signs box12133_11_gram186_right 0 0 1 8 (141247229609602) true = box12133_11_gram202_right := by decide +kernel

private def box12133_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram202_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031))).map Grid.toRows)
private def box12133_11_gram203_run0 : Option (Grid 12) := box12133_11_gram203_run0Rows.map Grid.ofRows
private theorem box12133_11_gram203_run0_eq : (box12133_11_gram202_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031)) = box12133_11_gram203_run0 := by decide +kernel

private theorem box12133_11_gram203_run : box12133_11_gram202_left.bind (run row12133Orientation.signs 7 0x5098908190319384938143818031) = box12133_11_gram203_run0 :=
  box12133_11_gram203_run0_eq

private def box12133_11_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram203_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram203_left : Option (Grid 12) := box12133_11_gram203_leftRows.map Grid.ofRows
private theorem box12133_11_gram203_left_eq : splitChild? row12133Orientation.signs box12133_11_gram203_run0 0 0 4 8 (44501469980220) false = box12133_11_gram203_left := by decide +kernel

private def box12133_11_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram203_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram203_right : Option (Grid 12) := box12133_11_gram203_rightRows.map Grid.ofRows
private theorem box12133_11_gram203_right_eq : splitChild? row12133Orientation.signs box12133_11_gram203_run0 0 0 4 8 (44501469980220) true = box12133_11_gram203_right := by decide +kernel

private def box12133_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram203_left.bind (run row12133Orientation.signs 17 0x51a951a454b8b398ba85a941b58051b8b498b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_11_gram204_run0 : Option (Grid 12) := box12133_11_gram204_run0Rows.map Grid.ofRows
private theorem box12133_11_gram204_run0_eq : (box12133_11_gram203_left.bind (run row12133Orientation.signs 17 0x51a951a454b8b398ba85a941b58051b8b498b198b09893849184908443814081a841)) = box12133_11_gram204_run0 := by decide +kernel

private theorem box12133_11_gram204_run : box12133_11_gram203_left.bind (run row12133Orientation.signs 17 0x51a951a454b8b398ba85a941b58051b8b498b198b09893849184908443814081a841) = box12133_11_gram204_run0 :=
  box12133_11_gram204_run0_eq

private def box12133_11_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram204_run0 0 0 1 10 (105438220737364) false).map Grid.toRows)
private def box12133_11_gram204_left : Option (Grid 12) := box12133_11_gram204_leftRows.map Grid.ofRows
private theorem box12133_11_gram204_left_eq : splitChild? row12133Orientation.signs box12133_11_gram204_run0 0 0 1 10 (105438220737364) false = box12133_11_gram204_left := by decide +kernel

private def box12133_11_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram204_run0 0 0 1 10 (105438220737364) true).map Grid.toRows)
private def box12133_11_gram204_right : Option (Grid 12) := box12133_11_gram204_rightRows.map Grid.ofRows
private theorem box12133_11_gram204_right_eq : splitChild? row12133Orientation.signs box12133_11_gram204_run0 0 0 1 10 (105438220737364) true = box12133_11_gram204_right := by decide +kernel

private def box12133_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram204_left.bind (run row12133Orientation.signs 32 0xb052b231b031b180b1302130321021ba50a990b85098a095b052b2a1a251a0512130321021ba95b8ba85b5845184508454a1b581a251213051a4518454a1324054b842a551a45184b5a154a1425154b851a4b5a151a954b8ba85b5a154a1ba81a941a841a041))).map Grid.toRows)
private def box12133_11_gram205_run0 : Option (Grid 12) := box12133_11_gram205_run0Rows.map Grid.ofRows
private theorem box12133_11_gram205_run0_eq : (box12133_11_gram204_left.bind (run row12133Orientation.signs 32 0xb052b231b031b180b1302130321021ba50a990b85098a095b052b2a1a251a0512130321021ba95b8ba85b5845184508454a1b581a251213051a4518454a1324054b842a551a45184b5a154a1425154b851a4b5a151a954b8ba85b5a154a1ba81a941a841a041)) = box12133_11_gram205_run0 := by decide +kernel

private def box12133_11_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram205_run0.bind (run row12133Orientation.signs 19 0xb052b231b031b180b1302130321021ba50a990b85098a095b052b2a1a251a0512130321021ba))).map Grid.toRows)
private def box12133_11_gram205_run32 : Option (Grid 12) := box12133_11_gram205_run32Rows.map Grid.ofRows
private theorem box12133_11_gram205_run32_eq : (box12133_11_gram205_run0.bind (run row12133Orientation.signs 19 0xb052b231b031b180b1302130321021ba50a990b85098a095b052b2a1a251a0512130321021ba)) = box12133_11_gram205_run32 := by decide +kernel

private theorem box12133_11_gram205_run : box12133_11_gram204_left.bind (run row12133Orientation.signs 51 0xb052b231b031b180b1302130321021ba50a990b85098a095b052b2a1a251a0512130321021ba95b8ba85b5845184508454a1b581a251213051a4518454a1324054b842a551a45184b5a154a1425154b851a4b5a151a954b8ba85b5a154a1ba81a941a841a041) = box12133_11_gram205_run32 :=
  run_from_eq row12133Orientation.signs 32 19 0xb052b231b031b180b1302130321021ba50a990b85098a095b052b2a1a251a0512130321021ba95b8ba85b5845184508454a1b581a251213051a4518454a1324054b842a551a45184b5a154a1425154b851a4b5a151a954b8ba85b5a154a1ba81a941a841a041 box12133_11_gram205_run0_eq (box12133_11_gram205_run32_eq)

def box12133_11_gram205 : Tree 12 := .close 51 0xb052b231b031b180b1302130321021ba50a990b85098a095b052b2a1a251a0512130321021ba95b8ba85b5845184508454a1b581a251213051a4518454a1324054b842a551a45184b5a154a1425154b851a4b5a151a954b8ba85b5a154a1ba81a941a841a041
private theorem box12133_11_gram205_checked : box12133_11_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram204_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram205_run (by decide +kernel)

private def box12133_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram204_right.bind (run row12133Orientation.signs 25 0xb052b2a1a2512130321021ba50a9a095ba85b5845184508454a1ba81b5819081a251a051a94151a9b19891a4a941a841a041))).map Grid.toRows)
private def box12133_11_gram206_run0 : Option (Grid 12) := box12133_11_gram206_run0Rows.map Grid.ofRows
private theorem box12133_11_gram206_run0_eq : (box12133_11_gram204_right.bind (run row12133Orientation.signs 25 0xb052b2a1a2512130321021ba50a9a095ba85b5845184508454a1ba81b5819081a251a051a94151a9b19891a4a941a841a041)) = box12133_11_gram206_run0 := by decide +kernel

private theorem box12133_11_gram206_run : box12133_11_gram204_right.bind (run row12133Orientation.signs 25 0xb052b2a1a2512130321021ba50a9a095ba85b5845184508454a1ba81b5819081a251a051a94151a9b19891a4a941a841a041) = box12133_11_gram206_run0 :=
  box12133_11_gram206_run0_eq

def box12133_11_gram206 : Tree 12 := .close 25 0xb052b2a1a2512130321021ba50a9a095ba85b5845184508454a1ba81b5819081a251a051a94151a9b19891a4a941a841a041
private theorem box12133_11_gram206_checked : box12133_11_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram204_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram206_run (by decide +kernel)

def box12133_11_gram204 : Tree 12 := .split 17 0x51a951a454b8b398ba85a941b58051b8b498b198b09893849184908443814081a841 1 10 (105438220737364) box12133_11_gram205 box12133_11_gram206
private theorem box12133_11_gram204_checked : box12133_11_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram203_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram204_run box12133_11_gram204_left_eq box12133_11_gram204_right_eq box12133_11_gram205_checked box12133_11_gram206_checked

private def box12133_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram203_right.bind (run row12133Orientation.signs 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081))).map Grid.toRows)
private def box12133_11_gram207_run0 : Option (Grid 12) := box12133_11_gram207_run0Rows.map Grid.ofRows
private theorem box12133_11_gram207_run0_eq : (box12133_11_gram203_right.bind (run row12133Orientation.signs 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081)) = box12133_11_gram207_run0 := by decide +kernel

private theorem box12133_11_gram207_run : box12133_11_gram203_right.bind (run row12133Orientation.signs 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081) = box12133_11_gram207_run0 :=
  box12133_11_gram207_run0_eq

def box12133_11_gram207 : Tree 12 := .close 15 0xb052b581508151a4b28054b8b184b084b580b498b198b098509890844081
private theorem box12133_11_gram207_checked : box12133_11_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram203_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram207_run (by decide +kernel)

def box12133_11_gram203 : Tree 12 := .split 7 0x5098908190319384938143818031 4 8 (44501469980220) box12133_11_gram204 box12133_11_gram207
private theorem box12133_11_gram203_checked : box12133_11_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram202_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram203_run box12133_11_gram203_left_eq box12133_11_gram203_right_eq box12133_11_gram204_checked box12133_11_gram207_checked

private def box12133_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram202_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031))).map Grid.toRows)
private def box12133_11_gram208_run0 : Option (Grid 12) := box12133_11_gram208_run0Rows.map Grid.ofRows
private theorem box12133_11_gram208_run0_eq : (box12133_11_gram202_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031)) = box12133_11_gram208_run0 := by decide +kernel

private theorem box12133_11_gram208_run : box12133_11_gram202_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031) = box12133_11_gram208_run0 :=
  box12133_11_gram208_run0_eq

private def box12133_11_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram208_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram208_left : Option (Grid 12) := box12133_11_gram208_leftRows.map Grid.ofRows
private theorem box12133_11_gram208_left_eq : splitChild? row12133Orientation.signs box12133_11_gram208_run0 0 0 4 8 (44501469980220) false = box12133_11_gram208_left := by decide +kernel

private def box12133_11_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram208_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram208_right : Option (Grid 12) := box12133_11_gram208_rightRows.map Grid.ofRows
private theorem box12133_11_gram208_right_eq : splitChild? row12133Orientation.signs box12133_11_gram208_run0 0 0 4 8 (44501469980220) true = box12133_11_gram208_right := by decide +kernel

private def box12133_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram208_left.bind (run row12133Orientation.signs 28 0xb052b2a150a1b581a251a05151a9b0985098ba8551a451839031b58054b85398b4819381a941a041b198b098938491849084ba814081a841))).map Grid.toRows)
private def box12133_11_gram209_run0 : Option (Grid 12) := box12133_11_gram209_run0Rows.map Grid.ofRows
private theorem box12133_11_gram209_run0_eq : (box12133_11_gram208_left.bind (run row12133Orientation.signs 28 0xb052b2a150a1b581a251a05151a9b0985098ba8551a451839031b58054b85398b4819381a941a041b198b098938491849084ba814081a841)) = box12133_11_gram209_run0 := by decide +kernel

private theorem box12133_11_gram209_run : box12133_11_gram208_left.bind (run row12133Orientation.signs 28 0xb052b2a150a1b581a251a05151a9b0985098ba8551a451839031b58054b85398b4819381a941a041b198b098938491849084ba814081a841) = box12133_11_gram209_run0 :=
  box12133_11_gram209_run0_eq

def box12133_11_gram209 : Tree 12 := .close 28 0xb052b2a150a1b581a251a05151a9b0985098ba8551a451839031b58054b85398b4819381a941a041b198b098938491849084ba814081a841
private theorem box12133_11_gram209_checked : box12133_11_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram208_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram209_run (by decide +kernel)

private def box12133_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram208_right.bind (run row12133Orientation.signs 32 0xb0a2b0525081a251a051b2312130321021baba8551a4b584b5a154a1b2a1a251ba4154b8ba8551a4b384b184b0845183a041b58054b8b4985398b098509893849084ba8143814081a841))).map Grid.toRows)
private def box12133_11_gram210_run0 : Option (Grid 12) := box12133_11_gram210_run0Rows.map Grid.ofRows
private theorem box12133_11_gram210_run0_eq : (box12133_11_gram208_right.bind (run row12133Orientation.signs 32 0xb0a2b0525081a251a051b2312130321021baba8551a4b584b5a154a1b2a1a251ba4154b8ba8551a4b384b184b0845183a041b58054b8b4985398b098509893849084ba8143814081a841)) = box12133_11_gram210_run0 := by decide +kernel

private def box12133_11_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram210_run0.bind (run row12133Orientation.signs 5 0xb0a2b0525081a251a051))).map Grid.toRows)
private def box12133_11_gram210_run32 : Option (Grid 12) := box12133_11_gram210_run32Rows.map Grid.ofRows
private theorem box12133_11_gram210_run32_eq : (box12133_11_gram210_run0.bind (run row12133Orientation.signs 5 0xb0a2b0525081a251a051)) = box12133_11_gram210_run32 := by decide +kernel

private theorem box12133_11_gram210_run : box12133_11_gram208_right.bind (run row12133Orientation.signs 37 0xb0a2b0525081a251a051b2312130321021baba8551a4b584b5a154a1b2a1a251ba4154b8ba8551a4b384b184b0845183a041b58054b8b4985398b098509893849084ba8143814081a841) = box12133_11_gram210_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb0a2b0525081a251a051b2312130321021baba8551a4b584b5a154a1b2a1a251ba4154b8ba8551a4b384b184b0845183a041b58054b8b4985398b098509893849084ba8143814081a841 box12133_11_gram210_run0_eq (box12133_11_gram210_run32_eq)

def box12133_11_gram210 : Tree 12 := .close 37 0xb0a2b0525081a251a051b2312130321021baba8551a4b584b5a154a1b2a1a251ba4154b8ba8551a4b384b184b0845183a041b58054b8b4985398b098509893849084ba8143814081a841
private theorem box12133_11_gram210_checked : box12133_11_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram208_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram210_run (by decide +kernel)

def box12133_11_gram208 : Tree 12 := .split 9 0xb580b09890819031b1989384918443818031 4 8 (44501469980220) box12133_11_gram209 box12133_11_gram210
private theorem box12133_11_gram208_checked : box12133_11_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram202_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram208_run box12133_11_gram208_left_eq box12133_11_gram208_right_eq box12133_11_gram209_checked box12133_11_gram210_checked

def box12133_11_gram202 : Tree 12 := .split 0 0x0 1 8 (141247229609602) box12133_11_gram203 box12133_11_gram208
private theorem box12133_11_gram202_checked : box12133_11_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram186_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram202_run box12133_11_gram202_left_eq box12133_11_gram202_right_eq box12133_11_gram203_checked box12133_11_gram208_checked

def box12133_11_gram186 : Tree 12 := .split 1 0x9184 1 10 (94017899261326) box12133_11_gram187 box12133_11_gram202
private theorem box12133_11_gram186_checked : box12133_11_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram185_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram186_run box12133_11_gram186_left_eq box12133_11_gram186_right_eq box12133_11_gram187_checked box12133_11_gram202_checked

private def box12133_11_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram185_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_11_gram211_run0 : Option (Grid 12) := box12133_11_gram211_run0Rows.map Grid.ofRows
private theorem box12133_11_gram211_run0_eq : (box12133_11_gram185_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_11_gram211_run0 := by decide +kernel

private theorem box12133_11_gram211_run : box12133_11_gram185_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_11_gram211_run0 :=
  box12133_11_gram211_run0_eq

private def box12133_11_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram211_run0 0 0 1 10 (94017899261326) false).map Grid.toRows)
private def box12133_11_gram211_left : Option (Grid 12) := box12133_11_gram211_leftRows.map Grid.ofRows
private theorem box12133_11_gram211_left_eq : splitChild? row12133Orientation.signs box12133_11_gram211_run0 0 0 1 10 (94017899261326) false = box12133_11_gram211_left := by decide +kernel

private def box12133_11_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram211_run0 0 0 1 10 (94017899261326) true).map Grid.toRows)
private def box12133_11_gram211_right : Option (Grid 12) := box12133_11_gram211_rightRows.map Grid.ofRows
private theorem box12133_11_gram211_right_eq : splitChild? row12133Orientation.signs box12133_11_gram211_run0 0 0 1 10 (94017899261326) true = box12133_11_gram211_right := by decide +kernel

private theorem box12133_11_gram212_run : box12133_11_gram211_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram211_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram211_left

private def box12133_11_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram211_left 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram212_left : Option (Grid 12) := box12133_11_gram212_leftRows.map Grid.ofRows
private theorem box12133_11_gram212_left_eq : splitChild? row12133Orientation.signs box12133_11_gram211_left 0 0 1 8 (141247229609602) false = box12133_11_gram212_left := by decide +kernel

private def box12133_11_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram211_left 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram212_right : Option (Grid 12) := box12133_11_gram212_rightRows.map Grid.ofRows
private theorem box12133_11_gram212_right_eq : splitChild? row12133Orientation.signs box12133_11_gram211_left 0 0 1 8 (141247229609602) true = box12133_11_gram212_right := by decide +kernel

private def box12133_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram212_left.bind (run row12133Orientation.signs 8 0x51a454b8b58090b4ba84b08440818031))).map Grid.toRows)
private def box12133_11_gram213_run0 : Option (Grid 12) := box12133_11_gram213_run0Rows.map Grid.ofRows
private theorem box12133_11_gram213_run0_eq : (box12133_11_gram212_left.bind (run row12133Orientation.signs 8 0x51a454b8b58090b4ba84b08440818031)) = box12133_11_gram213_run0 := by decide +kernel

private theorem box12133_11_gram213_run : box12133_11_gram212_left.bind (run row12133Orientation.signs 8 0x51a454b8b58090b4ba84b08440818031) = box12133_11_gram213_run0 :=
  box12133_11_gram213_run0_eq

private def box12133_11_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram213_run0 0 0 4 8 (82512469130464) false).map Grid.toRows)
private def box12133_11_gram213_left : Option (Grid 12) := box12133_11_gram213_leftRows.map Grid.ofRows
private theorem box12133_11_gram213_left_eq : splitChild? row12133Orientation.signs box12133_11_gram213_run0 0 0 4 8 (82512469130464) false = box12133_11_gram213_left := by decide +kernel

private def box12133_11_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram213_run0 0 0 4 8 (82512469130464) true).map Grid.toRows)
private def box12133_11_gram213_right : Option (Grid 12) := box12133_11_gram213_rightRows.map Grid.ofRows
private theorem box12133_11_gram213_right_eq : splitChild? row12133Orientation.signs box12133_11_gram213_run0 0 0 4 8 (82512469130464) true = box12133_11_gram213_right := by decide +kernel

private def box12133_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram213_left.bind (run row12133Orientation.signs 18 0x40b8b062b2a1a251ba41ba8551a4b18460b3518354b8b4985398b1989384b0844381a841))).map Grid.toRows)
private def box12133_11_gram214_run0 : Option (Grid 12) := box12133_11_gram214_run0Rows.map Grid.ofRows
private theorem box12133_11_gram214_run0_eq : (box12133_11_gram213_left.bind (run row12133Orientation.signs 18 0x40b8b062b2a1a251ba41ba8551a4b18460b3518354b8b4985398b1989384b0844381a841)) = box12133_11_gram214_run0 := by decide +kernel

private theorem box12133_11_gram214_run : box12133_11_gram213_left.bind (run row12133Orientation.signs 18 0x40b8b062b2a1a251ba41ba8551a4b18460b3518354b8b4985398b1989384b0844381a841) = box12133_11_gram214_run0 :=
  box12133_11_gram214_run0_eq

def box12133_11_gram214 : Tree 12 := .close 18 0x40b8b062b2a1a251ba41ba8551a4b18460b3518354b8b4985398b1989384b0844381a841
private theorem box12133_11_gram214_checked : box12133_11_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram213_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram214_run (by decide +kernel)

private def box12133_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram213_right.bind (run row12133Orientation.signs 27 0xb152b13232b1b2a1a25121303210b598519821a5b384a2b1b2a1a251ba4195805180b498b19851985098ba859184908443814081a841))).map Grid.toRows)
private def box12133_11_gram215_run0 : Option (Grid 12) := box12133_11_gram215_run0Rows.map Grid.ofRows
private theorem box12133_11_gram215_run0_eq : (box12133_11_gram213_right.bind (run row12133Orientation.signs 27 0xb152b13232b1b2a1a25121303210b598519821a5b384a2b1b2a1a251ba4195805180b498b19851985098ba859184908443814081a841)) = box12133_11_gram215_run0 := by decide +kernel

private theorem box12133_11_gram215_run : box12133_11_gram213_right.bind (run row12133Orientation.signs 27 0xb152b13232b1b2a1a25121303210b598519821a5b384a2b1b2a1a251ba4195805180b498b19851985098ba859184908443814081a841) = box12133_11_gram215_run0 :=
  box12133_11_gram215_run0_eq

def box12133_11_gram215 : Tree 12 := .close 27 0xb152b13232b1b2a1a25121303210b598519821a5b384a2b1b2a1a251ba4195805180b498b19851985098ba859184908443814081a841
private theorem box12133_11_gram215_checked : box12133_11_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram213_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram215_run (by decide +kernel)

def box12133_11_gram213 : Tree 12 := .split 8 0x51a454b8b58090b4ba84b08440818031 4 8 (82512469130464) box12133_11_gram214 box12133_11_gram215
private theorem box12133_11_gram213_checked : box12133_11_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram212_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram213_run box12133_11_gram213_left_eq box12133_11_gram213_right_eq box12133_11_gram214_checked box12133_11_gram215_checked

private def box12133_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram212_right.bind (run row12133Orientation.signs 10 0x9031b580ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_11_gram216_run0 : Option (Grid 12) := box12133_11_gram216_run0Rows.map Grid.ofRows
private theorem box12133_11_gram216_run0_eq : (box12133_11_gram212_right.bind (run row12133Orientation.signs 10 0x9031b580ba8493849184b08443814081a8418031)) = box12133_11_gram216_run0 := by decide +kernel

private theorem box12133_11_gram216_run : box12133_11_gram212_right.bind (run row12133Orientation.signs 10 0x9031b580ba8493849184b08443814081a8418031) = box12133_11_gram216_run0 :=
  box12133_11_gram216_run0_eq

private def box12133_11_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram216_run0 0 0 4 8 (82512469130464) false).map Grid.toRows)
private def box12133_11_gram216_left : Option (Grid 12) := box12133_11_gram216_leftRows.map Grid.ofRows
private theorem box12133_11_gram216_left_eq : splitChild? row12133Orientation.signs box12133_11_gram216_run0 0 0 4 8 (82512469130464) false = box12133_11_gram216_left := by decide +kernel

private def box12133_11_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram216_run0 0 0 4 8 (82512469130464) true).map Grid.toRows)
private def box12133_11_gram216_right : Option (Grid 12) := box12133_11_gram216_rightRows.map Grid.ofRows
private theorem box12133_11_gram216_right_eq : splitChild? row12133Orientation.signs box12133_11_gram216_run0 0 0 4 8 (82512469130464) true = box12133_11_gram216_right := by decide +kernel

private def box12133_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram216_left.bind (run row12133Orientation.signs 12 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498b198))).map Grid.toRows)
private def box12133_11_gram217_run0 : Option (Grid 12) := box12133_11_gram217_run0Rows.map Grid.ofRows
private theorem box12133_11_gram217_run0_eq : (box12133_11_gram216_left.bind (run row12133Orientation.signs 12 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498b198)) = box12133_11_gram217_run0 := by decide +kernel

private theorem box12133_11_gram217_run : box12133_11_gram216_left.bind (run row12133Orientation.signs 12 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498b198) = box12133_11_gram217_run0 :=
  box12133_11_gram217_run0_eq

def box12133_11_gram217 : Tree 12 := .close 12 0x108551a454b8b5a1ba41ba8551a4b184518354b8b498b198
private theorem box12133_11_gram217_checked : box12133_11_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram216_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram217_run (by decide +kernel)

private def box12133_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram216_right.bind (run row12133Orientation.signs 27 0xb2a1ba51a2512130321021b5b1a451a4b2a1ba4154b8b5985198ba85a8b49580b54054b8b498b1985098ba8591849084b0434081a841))).map Grid.toRows)
private def box12133_11_gram218_run0 : Option (Grid 12) := box12133_11_gram218_run0Rows.map Grid.ofRows
private theorem box12133_11_gram218_run0_eq : (box12133_11_gram216_right.bind (run row12133Orientation.signs 27 0xb2a1ba51a2512130321021b5b1a451a4b2a1ba4154b8b5985198ba85a8b49580b54054b8b498b1985098ba8591849084b0434081a841)) = box12133_11_gram218_run0 := by decide +kernel

private theorem box12133_11_gram218_run : box12133_11_gram216_right.bind (run row12133Orientation.signs 27 0xb2a1ba51a2512130321021b5b1a451a4b2a1ba4154b8b5985198ba85a8b49580b54054b8b498b1985098ba8591849084b0434081a841) = box12133_11_gram218_run0 :=
  box12133_11_gram218_run0_eq

def box12133_11_gram218 : Tree 12 := .close 27 0xb2a1ba51a2512130321021b5b1a451a4b2a1ba4154b8b5985198ba85a8b49580b54054b8b498b1985098ba8591849084b0434081a841
private theorem box12133_11_gram218_checked : box12133_11_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram216_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram218_run (by decide +kernel)

def box12133_11_gram216 : Tree 12 := .split 10 0x9031b580ba8493849184b08443814081a8418031 4 8 (82512469130464) box12133_11_gram217 box12133_11_gram218
private theorem box12133_11_gram216_checked : box12133_11_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram212_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram216_run box12133_11_gram216_left_eq box12133_11_gram216_right_eq box12133_11_gram217_checked box12133_11_gram218_checked

def box12133_11_gram212 : Tree 12 := .split 0 0x0 1 8 (141247229609602) box12133_11_gram213 box12133_11_gram216
private theorem box12133_11_gram212_checked : box12133_11_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram211_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram212_run box12133_11_gram212_left_eq box12133_11_gram212_right_eq box12133_11_gram213_checked box12133_11_gram216_checked

private theorem box12133_11_gram219_run : box12133_11_gram211_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram211_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram211_right

private def box12133_11_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram211_right 0 0 1 8 (141247229609602) false).map Grid.toRows)
private def box12133_11_gram219_left : Option (Grid 12) := box12133_11_gram219_leftRows.map Grid.ofRows
private theorem box12133_11_gram219_left_eq : splitChild? row12133Orientation.signs box12133_11_gram211_right 0 0 1 8 (141247229609602) false = box12133_11_gram219_left := by decide +kernel

private def box12133_11_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram211_right 0 0 1 8 (141247229609602) true).map Grid.toRows)
private def box12133_11_gram219_right : Option (Grid 12) := box12133_11_gram219_rightRows.map Grid.ofRows
private theorem box12133_11_gram219_right_eq : splitChild? row12133Orientation.signs box12133_11_gram211_right 0 0 1 8 (141247229609602) true = box12133_11_gram219_right := by decide +kernel

private def box12133_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram219_left.bind (run row12133Orientation.signs 32 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b5a1ba41b1a451a45183958054b85098ba859084a041b58042105398b19890b4ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_11_gram220_run0 : Option (Grid 12) := box12133_11_gram220_run0Rows.map Grid.ofRows
private theorem box12133_11_gram220_run0_eq : (box12133_11_gram219_left.bind (run row12133Orientation.signs 32 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b5a1ba41b1a451a45183958054b85098ba859084a041b58042105398b19890b4ba8493849184b08443814081a8418031)) = box12133_11_gram220_run0 := by decide +kernel

private def box12133_11_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram220_run0.bind (run row12133Orientation.signs 32 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b1a451a4b5a1))).map Grid.toRows)
private def box12133_11_gram220_run32 : Option (Grid 12) := box12133_11_gram220_run32Rows.map Grid.ofRows
private theorem box12133_11_gram220_run32_eq : (box12133_11_gram220_run0.bind (run row12133Orientation.signs 32 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b1a451a4b5a1)) = box12133_11_gram220_run32 := by decide +kernel

private def box12133_11_gram220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram220_run32.bind (run row12133Orientation.signs 11 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598))).map Grid.toRows)
private def box12133_11_gram220_run64 : Option (Grid 12) := box12133_11_gram220_run64Rows.map Grid.ofRows
private theorem box12133_11_gram220_run64_eq : (box12133_11_gram220_run32.bind (run row12133Orientation.signs 11 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598)) = box12133_11_gram220_run64 := by decide +kernel

private theorem box12133_11_gram220_run : box12133_11_gram219_left.bind (run row12133Orientation.signs 75 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b5a1ba41b1a451a45183958054b85098ba859084a041b58042105398b19890b4ba8493849184b08443814081a8418031) = box12133_11_gram220_run64 :=
  run_from_eq row12133Orientation.signs 32 43 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b5a1ba41b1a451a45183958054b85098ba859084a041b58042105398b19890b4ba8493849184b08443814081a8418031 box12133_11_gram220_run0_eq (run_from_eq row12133Orientation.signs 32 11 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b1a451a4b5a1 box12133_11_gram220_run32_eq (box12133_11_gram220_run64_eq))

private def box12133_11_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram220_run64 0 0 4 8 (82512469130464) false).map Grid.toRows)
private def box12133_11_gram220_left : Option (Grid 12) := box12133_11_gram220_leftRows.map Grid.ofRows
private theorem box12133_11_gram220_left_eq : splitChild? row12133Orientation.signs box12133_11_gram220_run64 0 0 4 8 (82512469130464) false = box12133_11_gram220_left := by decide +kernel

private def box12133_11_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram220_run64 0 0 4 8 (82512469130464) true).map Grid.toRows)
private def box12133_11_gram220_right : Option (Grid 12) := box12133_11_gram220_rightRows.map Grid.ofRows
private theorem box12133_11_gram220_right_eq : splitChild? row12133Orientation.signs box12133_11_gram220_run64 0 0 4 8 (82512469130464) true = box12133_11_gram220_right := by decide +kernel

private def box12133_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram220_left.bind (run row12133Orientation.signs 17 0xb1a2a2b1b2a1a251ba412130b4985198ba85b1a451a4b1849184b581a841a8403240))).map Grid.toRows)
private def box12133_11_gram221_run0 : Option (Grid 12) := box12133_11_gram221_run0Rows.map Grid.ofRows
private theorem box12133_11_gram221_run0_eq : (box12133_11_gram220_left.bind (run row12133Orientation.signs 17 0xb1a2a2b1b2a1a251ba412130b4985198ba85b1a451a4b1849184b581a841a8403240)) = box12133_11_gram221_run0 := by decide +kernel

private theorem box12133_11_gram221_run : box12133_11_gram220_left.bind (run row12133Orientation.signs 17 0xb1a2a2b1b2a1a251ba412130b4985198ba85b1a451a4b1849184b581a841a8403240) = box12133_11_gram221_run0 :=
  box12133_11_gram221_run0_eq

def box12133_11_gram221 : Tree 12 := .close 17 0xb1a2a2b1b2a1a251ba412130b4985198ba85b1a451a4b1849184b581a841a8403240
private theorem box12133_11_gram221_checked : box12133_11_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram220_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram221_run (by decide +kernel)

private def box12133_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram220_right.bind (run row12133Orientation.signs 20 0xb0a2a052a2b1b2a1a251ba4121502130b498b19851985098ba8551a49184b08490844081a8403240))).map Grid.toRows)
private def box12133_11_gram222_run0 : Option (Grid 12) := box12133_11_gram222_run0Rows.map Grid.ofRows
private theorem box12133_11_gram222_run0_eq : (box12133_11_gram220_right.bind (run row12133Orientation.signs 20 0xb0a2a052a2b1b2a1a251ba4121502130b498b19851985098ba8551a49184b08490844081a8403240)) = box12133_11_gram222_run0 := by decide +kernel

private theorem box12133_11_gram222_run : box12133_11_gram220_right.bind (run row12133Orientation.signs 20 0xb0a2a052a2b1b2a1a251ba4121502130b498b19851985098ba8551a49184b08490844081a8403240) = box12133_11_gram222_run0 :=
  box12133_11_gram222_run0_eq

def box12133_11_gram222 : Tree 12 := .close 20 0xb0a2a052a2b1b2a1a251ba4121502130b498b19851985098ba8551a49184b08490844081a8403240
private theorem box12133_11_gram222_checked : box12133_11_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram220_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram222_run (by decide +kernel)

def box12133_11_gram220 : Tree 12 := .split 75 0x54b842a5ba85a0b4b1a451a4b052b581a05154b8b598ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b1a451a4b5a1ba4154b8ba85b1a451a4b5a154b8ba85b5a1ba41b1a451a45183958054b85098ba859084a041b58042105398b19890b4ba8493849184b08443814081a8418031 4 8 (82512469130464) box12133_11_gram221 box12133_11_gram222
private theorem box12133_11_gram220_checked : box12133_11_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram219_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram220_run box12133_11_gram220_left_eq box12133_11_gram220_right_eq box12133_11_gram221_checked box12133_11_gram222_checked

private def box12133_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram219_right.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031))).map Grid.toRows)
private def box12133_11_gram223_run0 : Option (Grid 12) := box12133_11_gram223_run0Rows.map Grid.ofRows
private theorem box12133_11_gram223_run0_eq : (box12133_11_gram219_right.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031)) = box12133_11_gram223_run0 := by decide +kernel

private theorem box12133_11_gram223_run : box12133_11_gram219_right.bind (run row12133Orientation.signs 5 0xb580ba84b08440818031) = box12133_11_gram223_run0 :=
  box12133_11_gram223_run0_eq

private def box12133_11_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram223_run0 0 0 4 8 (82512469130464) false).map Grid.toRows)
private def box12133_11_gram223_left : Option (Grid 12) := box12133_11_gram223_leftRows.map Grid.ofRows
private theorem box12133_11_gram223_left_eq : splitChild? row12133Orientation.signs box12133_11_gram223_run0 0 0 4 8 (82512469130464) false = box12133_11_gram223_left := by decide +kernel

private def box12133_11_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram223_run0 0 0 4 8 (82512469130464) true).map Grid.toRows)
private def box12133_11_gram223_right : Option (Grid 12) := box12133_11_gram223_rightRows.map Grid.ofRows
private theorem box12133_11_gram223_right_eq : splitChild? row12133Orientation.signs box12133_11_gram223_run0 0 0 4 8 (82512469130464) true = box12133_11_gram223_right := by decide +kernel

private def box12133_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram223_left.bind (run row12133Orientation.signs 18 0x51ba51a991b851b8ba85a1b4b5a4b1a451a4b184ba41a94154b8b498b198ba859184a841))).map Grid.toRows)
private def box12133_11_gram224_run0 : Option (Grid 12) := box12133_11_gram224_run0Rows.map Grid.ofRows
private theorem box12133_11_gram224_run0_eq : (box12133_11_gram223_left.bind (run row12133Orientation.signs 18 0x51ba51a991b851b8ba85a1b4b5a4b1a451a4b184ba41a94154b8b498b198ba859184a841)) = box12133_11_gram224_run0 := by decide +kernel

private theorem box12133_11_gram224_run : box12133_11_gram223_left.bind (run row12133Orientation.signs 18 0x51ba51a991b851b8ba85a1b4b5a4b1a451a4b184ba41a94154b8b498b198ba859184a841) = box12133_11_gram224_run0 :=
  box12133_11_gram224_run0_eq

def box12133_11_gram224 : Tree 12 := .close 18 0x51ba51a991b851b8ba85a1b4b5a4b1a451a4b184ba41a94154b8b498b198ba859184a841
private theorem box12133_11_gram224_checked : box12133_11_gram224.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram223_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram224_run (by decide +kernel)

private def box12133_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram223_right.bind (run row12133Orientation.signs 5 0xb841b1a4b498ba85a841))).map Grid.toRows)
private def box12133_11_gram225_run0 : Option (Grid 12) := box12133_11_gram225_run0Rows.map Grid.ofRows
private theorem box12133_11_gram225_run0_eq : (box12133_11_gram223_right.bind (run row12133Orientation.signs 5 0xb841b1a4b498ba85a841)) = box12133_11_gram225_run0 := by decide +kernel

private theorem box12133_11_gram225_run : box12133_11_gram223_right.bind (run row12133Orientation.signs 5 0xb841b1a4b498ba85a841) = box12133_11_gram225_run0 :=
  box12133_11_gram225_run0_eq

def box12133_11_gram225 : Tree 12 := .close 5 0xb841b1a4b498ba85a841
private theorem box12133_11_gram225_checked : box12133_11_gram225.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram223_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram225_run (by decide +kernel)

def box12133_11_gram223 : Tree 12 := .split 5 0xb580ba84b08440818031 4 8 (82512469130464) box12133_11_gram224 box12133_11_gram225
private theorem box12133_11_gram223_checked : box12133_11_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram219_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram223_run box12133_11_gram223_left_eq box12133_11_gram223_right_eq box12133_11_gram224_checked box12133_11_gram225_checked

def box12133_11_gram219 : Tree 12 := .split 0 0x0 1 8 (141247229609602) box12133_11_gram220 box12133_11_gram223
private theorem box12133_11_gram219_checked : box12133_11_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram211_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram219_run box12133_11_gram219_left_eq box12133_11_gram219_right_eq box12133_11_gram220_checked box12133_11_gram223_checked

def box12133_11_gram211 : Tree 12 := .split 1 0xb498 1 10 (94017899261326) box12133_11_gram212 box12133_11_gram219
private theorem box12133_11_gram211_checked : box12133_11_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram185_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram211_run box12133_11_gram211_left_eq box12133_11_gram211_right_eq box12133_11_gram212_checked box12133_11_gram219_checked

def box12133_11_gram185 : Tree 12 := .split 0 0x0 4 8 (63506969555342) box12133_11_gram186 box12133_11_gram211
theorem box12133_11_gram185_checked : box12133_11_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram184_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram185_run box12133_11_gram185_left_eq box12133_11_gram185_right_eq box12133_11_gram186_checked box12133_11_gram211_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
