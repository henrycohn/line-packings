module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_10_gram179_run : box12133_10_gram178_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram178_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram178_left

private def box12133_10_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram178_left 0 0 4 8 (62565308884137) false).map Grid.toRows)
private def box12133_10_gram179_left : Option (Grid 12) := box12133_10_gram179_leftRows.map Grid.ofRows
private theorem box12133_10_gram179_left_eq : splitChild? row12133Orientation.signs box12133_10_gram178_left 0 0 4 8 (62565308884137) false = box12133_10_gram179_left := by decide +kernel

private def box12133_10_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram178_left 0 0 4 8 (62565308884137) true).map Grid.toRows)
private def box12133_10_gram179_right : Option (Grid 12) := box12133_10_gram179_rightRows.map Grid.ofRows
private theorem box12133_10_gram179_right_eq : splitChild? row12133Orientation.signs box12133_10_gram178_left 0 0 4 8 (62565308884137) true = box12133_10_gram179_right := by decide +kernel

private def box12133_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram179_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_10_gram180_run0 : Option (Grid 12) := box12133_10_gram180_run0Rows.map Grid.ofRows
private theorem box12133_10_gram180_run0_eq : (box12133_10_gram179_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_10_gram180_run0 := by decide +kernel

private theorem box12133_10_gram180_run : box12133_10_gram179_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_10_gram180_run0 :=
  box12133_10_gram180_run0_eq

private def box12133_10_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram180_run0 0 0 1 10 (93197953583196) false).map Grid.toRows)
private def box12133_10_gram180_left : Option (Grid 12) := box12133_10_gram180_leftRows.map Grid.ofRows
private theorem box12133_10_gram180_left_eq : splitChild? row12133Orientation.signs box12133_10_gram180_run0 0 0 1 10 (93197953583196) false = box12133_10_gram180_left := by decide +kernel

private def box12133_10_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram180_run0 0 0 1 10 (93197953583196) true).map Grid.toRows)
private def box12133_10_gram180_right : Option (Grid 12) := box12133_10_gram180_rightRows.map Grid.ofRows
private theorem box12133_10_gram180_right_eq : splitChild? row12133Orientation.signs box12133_10_gram180_run0 0 0 1 10 (93197953583196) true = box12133_10_gram180_right := by decide +kernel

private theorem box12133_10_gram181_run : box12133_10_gram180_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram180_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram180_left

private def box12133_10_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram180_left 0 0 1 8 (140631616471862) false).map Grid.toRows)
private def box12133_10_gram181_left : Option (Grid 12) := box12133_10_gram181_leftRows.map Grid.ofRows
private theorem box12133_10_gram181_left_eq : splitChild? row12133Orientation.signs box12133_10_gram180_left 0 0 1 8 (140631616471862) false = box12133_10_gram181_left := by decide +kernel

private def box12133_10_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram180_left 0 0 1 8 (140631616471862) true).map Grid.toRows)
private def box12133_10_gram181_right : Option (Grid 12) := box12133_10_gram181_rightRows.map Grid.ofRows
private theorem box12133_10_gram181_right_eq : splitChild? row12133Orientation.signs box12133_10_gram180_left 0 0 1 8 (140631616471862) true = box12133_10_gram181_right := by decide +kernel

private def box12133_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram181_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_10_gram182_run0 : Option (Grid 12) := box12133_10_gram182_run0Rows.map Grid.ofRows
private theorem box12133_10_gram182_run0_eq : (box12133_10_gram181_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031)) = box12133_10_gram182_run0 := by decide +kernel

private theorem box12133_10_gram182_run : box12133_10_gram181_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031) = box12133_10_gram182_run0 :=
  box12133_10_gram182_run0_eq

private def box12133_10_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram182_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram182_left : Option (Grid 12) := box12133_10_gram182_leftRows.map Grid.ofRows
private theorem box12133_10_gram182_left_eq : splitChild? row12133Orientation.signs box12133_10_gram182_run0 0 0 4 8 (43485513874193) false = box12133_10_gram182_left := by decide +kernel

private def box12133_10_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram182_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram182_right : Option (Grid 12) := box12133_10_gram182_rightRows.map Grid.ofRows
private theorem box12133_10_gram182_right_eq : splitChild? row12133Orientation.signs box12133_10_gram182_run0 0 0 4 8 (43485513874193) true = box12133_10_gram182_right := by decide +kernel

private def box12133_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram182_left.bind (run row12133Orientation.signs 11 0x51a454b8b58051b8b498b198b0989184908443814081))).map Grid.toRows)
private def box12133_10_gram183_run0 : Option (Grid 12) := box12133_10_gram183_run0Rows.map Grid.ofRows
private theorem box12133_10_gram183_run0_eq : (box12133_10_gram182_left.bind (run row12133Orientation.signs 11 0x51a454b8b58051b8b498b198b0989184908443814081)) = box12133_10_gram183_run0 := by decide +kernel

private theorem box12133_10_gram183_run : box12133_10_gram182_left.bind (run row12133Orientation.signs 11 0x51a454b8b58051b8b498b198b0989184908443814081) = box12133_10_gram183_run0 :=
  box12133_10_gram183_run0_eq

private def box12133_10_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram183_run0 0 0 1 10 (81732581130038) false).map Grid.toRows)
private def box12133_10_gram183_left : Option (Grid 12) := box12133_10_gram183_leftRows.map Grid.ofRows
private theorem box12133_10_gram183_left_eq : splitChild? row12133Orientation.signs box12133_10_gram183_run0 0 0 1 10 (81732581130038) false = box12133_10_gram183_left := by decide +kernel

private def box12133_10_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram183_run0 0 0 1 10 (81732581130038) true).map Grid.toRows)
private def box12133_10_gram183_right : Option (Grid 12) := box12133_10_gram183_rightRows.map Grid.ofRows
private theorem box12133_10_gram183_right_eq : splitChild? row12133Orientation.signs box12133_10_gram183_run0 0 0 1 10 (81732581130038) true = box12133_10_gram183_right := by decide +kernel

private def box12133_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram183_left.bind (run row12133Orientation.signs 5 0x51a9ba8542a1a941a841))).map Grid.toRows)
private def box12133_10_gram184_run0 : Option (Grid 12) := box12133_10_gram184_run0Rows.map Grid.ofRows
private theorem box12133_10_gram184_run0_eq : (box12133_10_gram183_left.bind (run row12133Orientation.signs 5 0x51a9ba8542a1a941a841)) = box12133_10_gram184_run0 := by decide +kernel

private theorem box12133_10_gram184_run : box12133_10_gram183_left.bind (run row12133Orientation.signs 5 0x51a9ba8542a1a941a841) = box12133_10_gram184_run0 :=
  box12133_10_gram184_run0_eq

private def box12133_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram184_run0 0 0 1 8 (129428272864710) false).map Grid.toRows)
private def box12133_10_gram184_left : Option (Grid 12) := box12133_10_gram184_leftRows.map Grid.ofRows
private theorem box12133_10_gram184_left_eq : splitChild? row12133Orientation.signs box12133_10_gram184_run0 0 0 1 8 (129428272864710) false = box12133_10_gram184_left := by decide +kernel

private def box12133_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram184_run0 0 0 1 8 (129428272864710) true).map Grid.toRows)
private def box12133_10_gram184_right : Option (Grid 12) := box12133_10_gram184_rightRows.map Grid.ofRows
private theorem box12133_10_gram184_right_eq : splitChild? row12133Orientation.signs box12133_10_gram184_run0 0 0 1 8 (129428272864710) true = box12133_10_gram184_right := by decide +kernel

private def box12133_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram184_left.bind (run row12133Orientation.signs 22 0x90b8b052b5a1b2a1a251213050a9ba85b5a1ba81a0413240421051b8b198ba85b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_10_gram185_run0 : Option (Grid 12) := box12133_10_gram185_run0Rows.map Grid.ofRows
private theorem box12133_10_gram185_run0_eq : (box12133_10_gram184_left.bind (run row12133Orientation.signs 22 0x90b8b052b5a1b2a1a251213050a9ba85b5a1ba81a0413240421051b8b198ba85b5a1ba8190814081a8418031)) = box12133_10_gram185_run0 := by decide +kernel

private theorem box12133_10_gram185_run : box12133_10_gram184_left.bind (run row12133Orientation.signs 22 0x90b8b052b5a1b2a1a251213050a9ba85b5a1ba81a0413240421051b8b198ba85b5a1ba8190814081a8418031) = box12133_10_gram185_run0 :=
  box12133_10_gram185_run0_eq

def box12133_10_gram185 : Tree 12 := .close 22 0x90b8b052b5a1b2a1a251213050a9ba85b5a1ba81a0413240421051b8b198ba85b5a1ba8190814081a8418031
private theorem box12133_10_gram185_checked : box12133_10_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram184_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram185_run (by decide +kernel)

private def box12133_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram184_right.bind (run row12133Orientation.signs 20 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8591849084b5a1ba8190814081a8418031))).map Grid.toRows)
private def box12133_10_gram186_run0 : Option (Grid 12) := box12133_10_gram186_run0Rows.map Grid.ofRows
private theorem box12133_10_gram186_run0_eq : (box12133_10_gram184_right.bind (run row12133Orientation.signs 20 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8591849084b5a1ba8190814081a8418031)) = box12133_10_gram186_run0 := by decide +kernel

private theorem box12133_10_gram186_run : box12133_10_gram184_right.bind (run row12133Orientation.signs 20 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8591849084b5a1ba8190814081a8418031) = box12133_10_gram186_run0 :=
  box12133_10_gram186_run0_eq

def box12133_10_gram186 : Tree 12 := .close 20 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8591849084b5a1ba8190814081a8418031
private theorem box12133_10_gram186_checked : box12133_10_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram184_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram186_run (by decide +kernel)

def box12133_10_gram184 : Tree 12 := .split 5 0x51a9ba8542a1a941a841 1 8 (129428272864710) box12133_10_gram185 box12133_10_gram186
private theorem box12133_10_gram184_checked : box12133_10_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram183_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram184_run box12133_10_gram184_left_eq box12133_10_gram184_right_eq box12133_10_gram185_checked box12133_10_gram186_checked

private def box12133_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram183_right.bind (run row12133Orientation.signs 17 0x42a554b8b5a1ba85b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041))).map Grid.toRows)
private def box12133_10_gram187_run0 : Option (Grid 12) := box12133_10_gram187_run0Rows.map Grid.ofRows
private theorem box12133_10_gram187_run0_eq : (box12133_10_gram183_right.bind (run row12133Orientation.signs 17 0x42a554b8b5a1ba85b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041)) = box12133_10_gram187_run0 := by decide +kernel

private theorem box12133_10_gram187_run : box12133_10_gram183_right.bind (run row12133Orientation.signs 17 0x42a554b8b5a1ba85b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041) = box12133_10_gram187_run0 :=
  box12133_10_gram187_run0_eq

private def box12133_10_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram187_run0 0 0 1 8 (129428272864710) false).map Grid.toRows)
private def box12133_10_gram187_left : Option (Grid 12) := box12133_10_gram187_leftRows.map Grid.ofRows
private theorem box12133_10_gram187_left_eq : splitChild? row12133Orientation.signs box12133_10_gram187_run0 0 0 1 8 (129428272864710) false = box12133_10_gram187_left := by decide +kernel

private def box12133_10_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram187_run0 0 0 1 8 (129428272864710) true).map Grid.toRows)
private def box12133_10_gram187_right : Option (Grid 12) := box12133_10_gram187_rightRows.map Grid.ofRows
private theorem box12133_10_gram187_right_eq : splitChild? row12133Orientation.signs box12133_10_gram187_run0 0 0 1 8 (129428272864710) true = box12133_10_gram187_right := by decide +kernel

private def box12133_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram187_left.bind (run row12133Orientation.signs 26 0xb09890a550b2b052b5a1b2a1ba81a251a041213050a951b8b198b0985098a095ba85b5a150a1ba81a08190814081a84180313240))).map Grid.toRows)
private def box12133_10_gram188_run0 : Option (Grid 12) := box12133_10_gram188_run0Rows.map Grid.ofRows
private theorem box12133_10_gram188_run0_eq : (box12133_10_gram187_left.bind (run row12133Orientation.signs 26 0xb09890a550b2b052b5a1b2a1ba81a251a041213050a951b8b198b0985098a095ba85b5a150a1ba81a08190814081a84180313240)) = box12133_10_gram188_run0 := by decide +kernel

private theorem box12133_10_gram188_run : box12133_10_gram187_left.bind (run row12133Orientation.signs 26 0xb09890a550b2b052b5a1b2a1ba81a251a041213050a951b8b198b0985098a095ba85b5a150a1ba81a08190814081a84180313240) = box12133_10_gram188_run0 :=
  box12133_10_gram188_run0_eq

def box12133_10_gram188 : Tree 12 := .close 26 0xb09890a550b2b052b5a1b2a1ba81a251a041213050a951b8b198b0985098a095ba85b5a150a1ba81a08190814081a84180313240
private theorem box12133_10_gram188_checked : box12133_10_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram187_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram188_run (by decide +kernel)

private def box12133_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram187_right.bind (run row12133Orientation.signs 13 0xb052b5a1b2a1ba8150a951b8b198b0985098a0819081a8418031))).map Grid.toRows)
private def box12133_10_gram189_run0 : Option (Grid 12) := box12133_10_gram189_run0Rows.map Grid.ofRows
private theorem box12133_10_gram189_run0_eq : (box12133_10_gram187_right.bind (run row12133Orientation.signs 13 0xb052b5a1b2a1ba8150a951b8b198b0985098a0819081a8418031)) = box12133_10_gram189_run0 := by decide +kernel

private theorem box12133_10_gram189_run : box12133_10_gram187_right.bind (run row12133Orientation.signs 13 0xb052b5a1b2a1ba8150a951b8b198b0985098a0819081a8418031) = box12133_10_gram189_run0 :=
  box12133_10_gram189_run0_eq

def box12133_10_gram189 : Tree 12 := .close 13 0xb052b5a1b2a1ba8150a951b8b198b0985098a0819081a8418031
private theorem box12133_10_gram189_checked : box12133_10_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram187_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram189_run (by decide +kernel)

def box12133_10_gram187 : Tree 12 := .split 17 0x42a554b8b5a1ba85b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041 1 8 (129428272864710) box12133_10_gram188 box12133_10_gram189
private theorem box12133_10_gram187_checked : box12133_10_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram183_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram187_run box12133_10_gram187_left_eq box12133_10_gram187_right_eq box12133_10_gram188_checked box12133_10_gram189_checked

def box12133_10_gram183 : Tree 12 := .split 11 0x51a454b8b58051b8b498b198b0989184908443814081 1 10 (81732581130038) box12133_10_gram184 box12133_10_gram187
private theorem box12133_10_gram183_checked : box12133_10_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram182_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram183_run box12133_10_gram183_left_eq box12133_10_gram183_right_eq box12133_10_gram184_checked box12133_10_gram187_checked

private def box12133_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram182_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1a251ba41b180b130213081a5ba8551a4b062b5a1b2a1a251324054b842a5ba8551a460b3b5a154b8ba8551a4b384b184b0845183ba41b580421054b8b4985398b198b098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_10_gram190_run0 : Option (Grid 12) := box12133_10_gram190_run0Rows.map Grid.ofRows
private theorem box12133_10_gram190_run0_eq : (box12133_10_gram182_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1a251ba41b180b130213081a5ba8551a4b062b5a1b2a1a251324054b842a5ba8551a460b3b5a154b8ba8551a4b384b184b0845183ba41b580421054b8b4985398b198b098938491849084ba8143814081a841)) = box12133_10_gram190_run0 := by decide +kernel

private def box12133_10_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram190_run0.bind (run row12133Orientation.signs 12 0xba32a3b1a2b1a251ba41b180b130213081a5ba8551a4b062))).map Grid.toRows)
private def box12133_10_gram190_run32 : Option (Grid 12) := box12133_10_gram190_run32Rows.map Grid.ofRows
private theorem box12133_10_gram190_run32_eq : (box12133_10_gram190_run0.bind (run row12133Orientation.signs 12 0xba32a3b1a2b1a251ba41b180b130213081a5ba8551a4b062)) = box12133_10_gram190_run32 := by decide +kernel

private theorem box12133_10_gram190_run : box12133_10_gram182_right.bind (run row12133Orientation.signs 44 0xba32a3b1a2b1a251ba41b180b130213081a5ba8551a4b062b5a1b2a1a251324054b842a5ba8551a460b3b5a154b8ba8551a4b384b184b0845183ba41b580421054b8b4985398b198b098938491849084ba8143814081a841) = box12133_10_gram190_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xba32a3b1a2b1a251ba41b180b130213081a5ba8551a4b062b5a1b2a1a251324054b842a5ba8551a460b3b5a154b8ba8551a4b384b184b0845183ba41b580421054b8b4985398b198b098938491849084ba8143814081a841 box12133_10_gram190_run0_eq (box12133_10_gram190_run32_eq)

def box12133_10_gram190 : Tree 12 := .close 44 0xba32a3b1a2b1a251ba41b180b130213081a5ba8551a4b062b5a1b2a1a251324054b842a5ba8551a460b3b5a154b8ba8551a4b384b184b0845183ba41b580421054b8b4985398b198b098938491849084ba8143814081a841
private theorem box12133_10_gram190_checked : box12133_10_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram182_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram190_run (by decide +kernel)

def box12133_10_gram182 : Tree 12 := .split 10 0xb580b098509890819031b1989384938143818031 4 8 (43485513874193) box12133_10_gram183 box12133_10_gram190
private theorem box12133_10_gram182_checked : box12133_10_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram181_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram182_run box12133_10_gram182_left_eq box12133_10_gram182_right_eq box12133_10_gram183_checked box12133_10_gram190_checked

private def box12133_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram181_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031))).map Grid.toRows)
private def box12133_10_gram191_run0 : Option (Grid 12) := box12133_10_gram191_run0Rows.map Grid.ofRows
private theorem box12133_10_gram191_run0_eq : (box12133_10_gram181_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031)) = box12133_10_gram191_run0 := by decide +kernel

private theorem box12133_10_gram191_run : box12133_10_gram181_right.bind (run row12133Orientation.signs 9 0xb5809081b0319031b1989384918443818031) = box12133_10_gram191_run0 :=
  box12133_10_gram191_run0_eq

private def box12133_10_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram191_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram191_left : Option (Grid 12) := box12133_10_gram191_leftRows.map Grid.ofRows
private theorem box12133_10_gram191_left_eq : splitChild? row12133Orientation.signs box12133_10_gram191_run0 0 0 4 8 (43485513874193) false = box12133_10_gram191_left := by decide +kernel

private def box12133_10_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram191_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram191_right : Option (Grid 12) := box12133_10_gram191_rightRows.map Grid.ofRows
private theorem box12133_10_gram191_right_eq : splitChild? row12133Orientation.signs box12133_10_gram191_run0 0 0 4 8 (43485513874193) true = box12133_10_gram191_right := by decide +kernel

private def box12133_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram191_left.bind (run row12133Orientation.signs 32 0x80b990b8b052b2a1a251ba85b584b54354a15183538454a151835384a890531050a954b8a09554a1a051b58051a950a9b098509851a45183903154b8b3985398b4819381a941a0414031b580b198b09893849184908443814081))).map Grid.toRows)
private def box12133_10_gram192_run0 : Option (Grid 12) := box12133_10_gram192_run0Rows.map Grid.ofRows
private theorem box12133_10_gram192_run0_eq : (box12133_10_gram191_left.bind (run row12133Orientation.signs 32 0x80b990b8b052b2a1a251ba85b584b54354a15183538454a151835384a890531050a954b8a09554a1a051b58051a950a9b098509851a45183903154b8b3985398b4819381a941a0414031b580b198b09893849184908443814081)) = box12133_10_gram192_run0 := by decide +kernel

private def box12133_10_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram192_run0.bind (run row12133Orientation.signs 13 0x80b990b8b052b2a1a251ba85b584b54354a15183538454a15183))).map Grid.toRows)
private def box12133_10_gram192_run32 : Option (Grid 12) := box12133_10_gram192_run32Rows.map Grid.ofRows
private theorem box12133_10_gram192_run32_eq : (box12133_10_gram192_run0.bind (run row12133Orientation.signs 13 0x80b990b8b052b2a1a251ba85b584b54354a15183538454a15183)) = box12133_10_gram192_run32 := by decide +kernel

private theorem box12133_10_gram192_run : box12133_10_gram191_left.bind (run row12133Orientation.signs 45 0x80b990b8b052b2a1a251ba85b584b54354a15183538454a151835384a890531050a954b8a09554a1a051b58051a950a9b098509851a45183903154b8b3985398b4819381a941a0414031b580b198b09893849184908443814081) = box12133_10_gram192_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0x80b990b8b052b2a1a251ba85b584b54354a15183538454a151835384a890531050a954b8a09554a1a051b58051a950a9b098509851a45183903154b8b3985398b4819381a941a0414031b580b198b09893849184908443814081 box12133_10_gram192_run0_eq (box12133_10_gram192_run32_eq)

def box12133_10_gram192 : Tree 12 := .close 45 0x80b990b8b052b2a1a251ba85b584b54354a15183538454a151835384a890531050a954b8a09554a1a051b58051a950a9b098509851a45183903154b8b3985398b4819381a941a0414031b580b198b09893849184908443814081
private theorem box12133_10_gram192_checked : box12133_10_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram191_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram192_run (by decide +kernel)

private def box12133_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram191_right.bind (run row12133Orientation.signs 13 0x108551a454b8b5a1ba8551a4b1845183ba4154b8b498ba81a841))).map Grid.toRows)
private def box12133_10_gram193_run0 : Option (Grid 12) := box12133_10_gram193_run0Rows.map Grid.ofRows
private theorem box12133_10_gram193_run0_eq : (box12133_10_gram191_right.bind (run row12133Orientation.signs 13 0x108551a454b8b5a1ba8551a4b1845183ba4154b8b498ba81a841)) = box12133_10_gram193_run0 := by decide +kernel

private theorem box12133_10_gram193_run : box12133_10_gram191_right.bind (run row12133Orientation.signs 13 0x108551a454b8b5a1ba8551a4b1845183ba4154b8b498ba81a841) = box12133_10_gram193_run0 :=
  box12133_10_gram193_run0_eq

def box12133_10_gram193 : Tree 12 := .close 13 0x108551a454b8b5a1ba8551a4b1845183ba4154b8b498ba81a841
private theorem box12133_10_gram193_checked : box12133_10_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram191_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram193_run (by decide +kernel)

def box12133_10_gram191 : Tree 12 := .split 9 0xb5809081b0319031b1989384918443818031 4 8 (43485513874193) box12133_10_gram192 box12133_10_gram193
private theorem box12133_10_gram191_checked : box12133_10_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram181_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram191_run box12133_10_gram191_left_eq box12133_10_gram191_right_eq box12133_10_gram192_checked box12133_10_gram193_checked

def box12133_10_gram181 : Tree 12 := .split 0 0x0 1 8 (140631616471862) box12133_10_gram182 box12133_10_gram191
private theorem box12133_10_gram181_checked : box12133_10_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram180_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram181_run box12133_10_gram181_left_eq box12133_10_gram181_right_eq box12133_10_gram182_checked box12133_10_gram191_checked

private theorem box12133_10_gram194_run : box12133_10_gram180_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram180_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram180_right

private def box12133_10_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram180_right 0 0 1 8 (140631616471862) false).map Grid.toRows)
private def box12133_10_gram194_left : Option (Grid 12) := box12133_10_gram194_leftRows.map Grid.ofRows
private theorem box12133_10_gram194_left_eq : splitChild? row12133Orientation.signs box12133_10_gram180_right 0 0 1 8 (140631616471862) false = box12133_10_gram194_left := by decide +kernel

private def box12133_10_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram180_right 0 0 1 8 (140631616471862) true).map Grid.toRows)
private def box12133_10_gram194_right : Option (Grid 12) := box12133_10_gram194_rightRows.map Grid.ofRows
private theorem box12133_10_gram194_right_eq : splitChild? row12133Orientation.signs box12133_10_gram180_right 0 0 1 8 (140631616471862) true = box12133_10_gram194_right := by decide +kernel

private def box12133_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram194_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_10_gram195_run0 : Option (Grid 12) := box12133_10_gram195_run0Rows.map Grid.ofRows
private theorem box12133_10_gram195_run0_eq : (box12133_10_gram194_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031)) = box12133_10_gram195_run0 := by decide +kernel

private theorem box12133_10_gram195_run : box12133_10_gram194_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031) = box12133_10_gram195_run0 :=
  box12133_10_gram195_run0_eq

private def box12133_10_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram195_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram195_left : Option (Grid 12) := box12133_10_gram195_leftRows.map Grid.ofRows
private theorem box12133_10_gram195_left_eq : splitChild? row12133Orientation.signs box12133_10_gram195_run0 0 0 4 8 (43485513874193) false = box12133_10_gram195_left := by decide +kernel

private def box12133_10_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram195_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram195_right : Option (Grid 12) := box12133_10_gram195_rightRows.map Grid.ofRows
private theorem box12133_10_gram195_right_eq : splitChild? row12133Orientation.signs box12133_10_gram195_run0 0 0 4 8 (43485513874193) true = box12133_10_gram195_right := by decide +kernel

private def box12133_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram195_left.bind (run row12133Orientation.signs 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841))).map Grid.toRows)
private def box12133_10_gram196_run0 : Option (Grid 12) := box12133_10_gram196_run0Rows.map Grid.ofRows
private theorem box12133_10_gram196_run0_eq : (box12133_10_gram195_left.bind (run row12133Orientation.signs 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841)) = box12133_10_gram196_run0 := by decide +kernel

private theorem box12133_10_gram196_run : box12133_10_gram195_left.bind (run row12133Orientation.signs 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841) = box12133_10_gram196_run0 :=
  box12133_10_gram196_run0_eq

private def box12133_10_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram196_run0 0 0 1 10 (104663326036354) false).map Grid.toRows)
private def box12133_10_gram196_left : Option (Grid 12) := box12133_10_gram196_leftRows.map Grid.ofRows
private theorem box12133_10_gram196_left_eq : splitChild? row12133Orientation.signs box12133_10_gram196_run0 0 0 1 10 (104663326036354) false = box12133_10_gram196_left := by decide +kernel

private def box12133_10_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram196_run0 0 0 1 10 (104663326036354) true).map Grid.toRows)
private def box12133_10_gram196_right : Option (Grid 12) := box12133_10_gram196_rightRows.map Grid.ofRows
private theorem box12133_10_gram196_right_eq : splitChild? row12133Orientation.signs box12133_10_gram196_run0 0 0 1 10 (104663326036354) true = box12133_10_gram196_right := by decide +kernel

private def box12133_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram196_left.bind (run row12133Orientation.signs 32 0x80b990b8b052b2a1a2512130321021ba50a9a095ba85b5845184508454a1b581a251a05151a4518454a154b851a4b5a151a954b8ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_10_gram197_run0 : Option (Grid 12) := box12133_10_gram197_run0Rows.map Grid.ofRows
private theorem box12133_10_gram197_run0_eq : (box12133_10_gram196_left.bind (run row12133Orientation.signs 32 0x80b990b8b052b2a1a2512130321021ba50a9a095ba85b5845184508454a1b581a251a05151a4518454a154b851a4b5a151a954b8ba85b5a1ba81a941a841a041)) = box12133_10_gram197_run0 := by decide +kernel

private theorem box12133_10_gram197_run : box12133_10_gram196_left.bind (run row12133Orientation.signs 32 0x80b990b8b052b2a1a2512130321021ba50a9a095ba85b5845184508454a1b581a251a05151a4518454a154b851a4b5a151a954b8ba85b5a1ba81a941a841a041) = box12133_10_gram197_run0 :=
  box12133_10_gram197_run0_eq

def box12133_10_gram197 : Tree 12 := .close 32 0x80b990b8b052b2a1a2512130321021ba50a9a095ba85b5845184508454a1b581a251a05151a4518454a154b851a4b5a151a954b8ba85b5a1ba81a941a841a041
private theorem box12133_10_gram197_checked : box12133_10_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram196_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram197_run (by decide +kernel)

private def box12133_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram196_right.bind (run row12133Orientation.signs 32 0xa2b1ba81a251a841a2b02130321021bab198b09881a5a095ba8551a4b5845184b05254a1b2a1ba81b5819081a251a051a94151a950a954b8b19891a4b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_10_gram198_run0 : Option (Grid 12) := box12133_10_gram198_run0Rows.map Grid.ofRows
private theorem box12133_10_gram198_run0_eq : (box12133_10_gram196_right.bind (run row12133Orientation.signs 32 0xa2b1ba81a251a841a2b02130321021bab198b09881a5a095ba8551a4b5845184b05254a1b2a1ba81b5819081a251a051a94151a950a954b8b19891a4b5a1ba81a941a841a041)) = box12133_10_gram198_run0 := by decide +kernel

private def box12133_10_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram198_run0.bind (run row12133Orientation.signs 3 0xa2b1ba81a251))).map Grid.toRows)
private def box12133_10_gram198_run32 : Option (Grid 12) := box12133_10_gram198_run32Rows.map Grid.ofRows
private theorem box12133_10_gram198_run32_eq : (box12133_10_gram198_run0.bind (run row12133Orientation.signs 3 0xa2b1ba81a251)) = box12133_10_gram198_run32 := by decide +kernel

private theorem box12133_10_gram198_run : box12133_10_gram196_right.bind (run row12133Orientation.signs 35 0xa2b1ba81a251a841a2b02130321021bab198b09881a5a095ba8551a4b5845184b05254a1b2a1ba81b5819081a251a051a94151a950a954b8b19891a4b5a1ba81a941a841a041) = box12133_10_gram198_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xa2b1ba81a251a841a2b02130321021bab198b09881a5a095ba8551a4b5845184b05254a1b2a1ba81b5819081a251a051a94151a950a954b8b19891a4b5a1ba81a941a841a041 box12133_10_gram198_run0_eq (box12133_10_gram198_run32_eq)

def box12133_10_gram198 : Tree 12 := .close 35 0xa2b1ba81a251a841a2b02130321021bab198b09881a5a095ba8551a4b5845184b05254a1b2a1ba81b5819081a251a051a94151a950a954b8b19891a4b5a1ba81a941a841a041
private theorem box12133_10_gram198_checked : box12133_10_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram196_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram198_run (by decide +kernel)

def box12133_10_gram196 : Tree 12 := .split 12 0x51a454b8ba85b58051b8b498b198b098918490844081a841 1 10 (104663326036354) box12133_10_gram197 box12133_10_gram198
private theorem box12133_10_gram196_checked : box12133_10_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram195_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram196_run box12133_10_gram196_left_eq box12133_10_gram196_right_eq box12133_10_gram197_checked box12133_10_gram198_checked

private def box12133_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram195_right.bind (run row12133Orientation.signs 32 0xb43242a1a25142512130321021ba42a5ba8551a4b5a154a1b2a1a251ba4154b8ba8551a4b384b1845183b58054b8b4985398b09893849084ba8143814081a841))).map Grid.toRows)
private def box12133_10_gram199_run0 : Option (Grid 12) := box12133_10_gram199_run0Rows.map Grid.ofRows
private theorem box12133_10_gram199_run0_eq : (box12133_10_gram195_right.bind (run row12133Orientation.signs 32 0xb43242a1a25142512130321021ba42a5ba8551a4b5a154a1b2a1a251ba4154b8ba8551a4b384b1845183b58054b8b4985398b09893849084ba8143814081a841)) = box12133_10_gram199_run0 := by decide +kernel

private theorem box12133_10_gram199_run : box12133_10_gram195_right.bind (run row12133Orientation.signs 32 0xb43242a1a25142512130321021ba42a5ba8551a4b5a154a1b2a1a251ba4154b8ba8551a4b384b1845183b58054b8b4985398b09893849084ba8143814081a841) = box12133_10_gram199_run0 :=
  box12133_10_gram199_run0_eq

def box12133_10_gram199 : Tree 12 := .close 32 0xb43242a1a25142512130321021ba42a5ba8551a4b5a154a1b2a1a251ba4154b8ba8551a4b384b1845183b58054b8b4985398b09893849084ba8143814081a841
private theorem box12133_10_gram199_checked : box12133_10_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram195_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram199_run (by decide +kernel)

def box12133_10_gram195 : Tree 12 := .split 12 0xb580b098509890819031b198938490849381438140818031 4 8 (43485513874193) box12133_10_gram196 box12133_10_gram199
private theorem box12133_10_gram195_checked : box12133_10_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram194_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram195_run box12133_10_gram195_left_eq box12133_10_gram195_right_eq box12133_10_gram196_checked box12133_10_gram199_checked

private def box12133_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram194_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031))).map Grid.toRows)
private def box12133_10_gram200_run0 : Option (Grid 12) := box12133_10_gram200_run0Rows.map Grid.ofRows
private theorem box12133_10_gram200_run0_eq : (box12133_10_gram194_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031)) = box12133_10_gram200_run0 := by decide +kernel

private theorem box12133_10_gram200_run : box12133_10_gram194_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031) = box12133_10_gram200_run0 :=
  box12133_10_gram200_run0_eq

private def box12133_10_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram200_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram200_left : Option (Grid 12) := box12133_10_gram200_leftRows.map Grid.ofRows
private theorem box12133_10_gram200_left_eq : splitChild? row12133Orientation.signs box12133_10_gram200_run0 0 0 4 8 (43485513874193) false = box12133_10_gram200_left := by decide +kernel

private def box12133_10_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram200_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram200_right : Option (Grid 12) := box12133_10_gram200_rightRows.map Grid.ofRows
private theorem box12133_10_gram200_right_eq : splitChild? row12133Orientation.signs box12133_10_gram200_run0 0 0 4 8 (43485513874193) true = box12133_10_gram200_right := by decide +kernel

private def box12133_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram200_left.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a9b0985098ba8551a45183903154b8b4819381a941b19893849184ba81a841))).map Grid.toRows)
private def box12133_10_gram201_run0 : Option (Grid 12) := box12133_10_gram201_run0Rows.map Grid.ofRows
private theorem box12133_10_gram201_run0_eq : (box12133_10_gram200_left.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a9b0985098ba8551a45183903154b8b4819381a941b19893849184ba81a841)) = box12133_10_gram201_run0 := by decide +kernel

private theorem box12133_10_gram201_run : box12133_10_gram200_left.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a25151a9b0985098ba8551a45183903154b8b4819381a941b19893849184ba81a841) = box12133_10_gram201_run0 :=
  box12133_10_gram201_run0_eq

def box12133_10_gram201 : Tree 12 := .close 21 0xb052b2a1b5815081a25151a9b0985098ba8551a45183903154b8b4819381a941b19893849184ba81a841
private theorem box12133_10_gram201_checked : box12133_10_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram200_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram201_run (by decide +kernel)

private def box12133_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram200_right.bind (run row12133Orientation.signs 28 0xb43242a1a25142512130321021ba54b8b198ba85b5849154b5a154a1b2a1a251ba41ba8551a4b384518354b8b49853989384ba814381a841))).map Grid.toRows)
private def box12133_10_gram202_run0 : Option (Grid 12) := box12133_10_gram202_run0Rows.map Grid.ofRows
private theorem box12133_10_gram202_run0_eq : (box12133_10_gram200_right.bind (run row12133Orientation.signs 28 0xb43242a1a25142512130321021ba54b8b198ba85b5849154b5a154a1b2a1a251ba41ba8551a4b384518354b8b49853989384ba814381a841)) = box12133_10_gram202_run0 := by decide +kernel

private theorem box12133_10_gram202_run : box12133_10_gram200_right.bind (run row12133Orientation.signs 28 0xb43242a1a25142512130321021ba54b8b198ba85b5849154b5a154a1b2a1a251ba41ba8551a4b384518354b8b49853989384ba814381a841) = box12133_10_gram202_run0 :=
  box12133_10_gram202_run0_eq

def box12133_10_gram202 : Tree 12 := .close 28 0xb43242a1a25142512130321021ba54b8b198ba85b5849154b5a154a1b2a1a251ba41ba8551a4b384518354b8b49853989384ba814381a841
private theorem box12133_10_gram202_checked : box12133_10_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram200_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram202_run (by decide +kernel)

def box12133_10_gram200 : Tree 12 := .split 9 0xb580b09890819031b1989384918443818031 4 8 (43485513874193) box12133_10_gram201 box12133_10_gram202
private theorem box12133_10_gram200_checked : box12133_10_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram194_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram200_run box12133_10_gram200_left_eq box12133_10_gram200_right_eq box12133_10_gram201_checked box12133_10_gram202_checked

def box12133_10_gram194 : Tree 12 := .split 0 0x0 1 8 (140631616471862) box12133_10_gram195 box12133_10_gram200
private theorem box12133_10_gram194_checked : box12133_10_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram180_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram194_run box12133_10_gram194_left_eq box12133_10_gram194_right_eq box12133_10_gram195_checked box12133_10_gram200_checked

def box12133_10_gram180 : Tree 12 := .split 1 0x9184 1 10 (93197953583196) box12133_10_gram181 box12133_10_gram194
private theorem box12133_10_gram180_checked : box12133_10_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram179_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram180_run box12133_10_gram180_left_eq box12133_10_gram180_right_eq box12133_10_gram181_checked box12133_10_gram194_checked

private def box12133_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram179_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_10_gram203_run0 : Option (Grid 12) := box12133_10_gram203_run0Rows.map Grid.ofRows
private theorem box12133_10_gram203_run0_eq : (box12133_10_gram179_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_10_gram203_run0 := by decide +kernel

private theorem box12133_10_gram203_run : box12133_10_gram179_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_10_gram203_run0 :=
  box12133_10_gram203_run0_eq

private def box12133_10_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram203_run0 0 0 1 10 (93197953583196) false).map Grid.toRows)
private def box12133_10_gram203_left : Option (Grid 12) := box12133_10_gram203_leftRows.map Grid.ofRows
private theorem box12133_10_gram203_left_eq : splitChild? row12133Orientation.signs box12133_10_gram203_run0 0 0 1 10 (93197953583196) false = box12133_10_gram203_left := by decide +kernel

private def box12133_10_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram203_run0 0 0 1 10 (93197953583196) true).map Grid.toRows)
private def box12133_10_gram203_right : Option (Grid 12) := box12133_10_gram203_rightRows.map Grid.ofRows
private theorem box12133_10_gram203_right_eq : splitChild? row12133Orientation.signs box12133_10_gram203_run0 0 0 1 10 (93197953583196) true = box12133_10_gram203_right := by decide +kernel

private theorem box12133_10_gram204_run : box12133_10_gram203_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram203_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram203_left

private def box12133_10_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram203_left 0 0 1 8 (140631616471862) false).map Grid.toRows)
private def box12133_10_gram204_left : Option (Grid 12) := box12133_10_gram204_leftRows.map Grid.ofRows
private theorem box12133_10_gram204_left_eq : splitChild? row12133Orientation.signs box12133_10_gram203_left 0 0 1 8 (140631616471862) false = box12133_10_gram204_left := by decide +kernel

private def box12133_10_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram203_left 0 0 1 8 (140631616471862) true).map Grid.toRows)
private def box12133_10_gram204_right : Option (Grid 12) := box12133_10_gram204_rightRows.map Grid.ofRows
private theorem box12133_10_gram204_right_eq : splitChild? row12133Orientation.signs box12133_10_gram203_left 0 0 1 8 (140631616471862) true = box12133_10_gram204_right := by decide +kernel

private def box12133_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram204_left.bind (run row12133Orientation.signs 11 0x51a4958054b89084b58090b4ba84b0844081a8418031))).map Grid.toRows)
private def box12133_10_gram205_run0 : Option (Grid 12) := box12133_10_gram205_run0Rows.map Grid.ofRows
private theorem box12133_10_gram205_run0_eq : (box12133_10_gram204_left.bind (run row12133Orientation.signs 11 0x51a4958054b89084b58090b4ba84b0844081a8418031)) = box12133_10_gram205_run0 := by decide +kernel

private theorem box12133_10_gram205_run : box12133_10_gram204_left.bind (run row12133Orientation.signs 11 0x51a4958054b89084b58090b4ba84b0844081a8418031) = box12133_10_gram205_run0 :=
  box12133_10_gram205_run0_eq

private def box12133_10_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram205_run0 0 0 4 8 (81645103894080) false).map Grid.toRows)
private def box12133_10_gram205_left : Option (Grid 12) := box12133_10_gram205_leftRows.map Grid.ofRows
private theorem box12133_10_gram205_left_eq : splitChild? row12133Orientation.signs box12133_10_gram205_run0 0 0 4 8 (81645103894080) false = box12133_10_gram205_left := by decide +kernel

private def box12133_10_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram205_run0 0 0 4 8 (81645103894080) true).map Grid.toRows)
private def box12133_10_gram205_right : Option (Grid 12) := box12133_10_gram205_rightRows.map Grid.ofRows
private theorem box12133_10_gram205_right_eq : splitChild? row12133Orientation.signs box12133_10_gram205_run0 0 0 4 8 (81645103894080) true = box12133_10_gram205_right := by decide +kernel

private def box12133_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram205_left.bind (run row12133Orientation.signs 26 0x80b440b3b062b2a1a251ba41ba8551a4b384b18460b35183b5a1ba4154b8b4985398b1985198ba859384b1849184b0844381a841))).map Grid.toRows)
private def box12133_10_gram206_run0 : Option (Grid 12) := box12133_10_gram206_run0Rows.map Grid.ofRows
private theorem box12133_10_gram206_run0_eq : (box12133_10_gram205_left.bind (run row12133Orientation.signs 26 0x80b440b3b062b2a1a251ba41ba8551a4b384b18460b35183b5a1ba4154b8b4985398b1985198ba859384b1849184b0844381a841)) = box12133_10_gram206_run0 := by decide +kernel

private theorem box12133_10_gram206_run : box12133_10_gram205_left.bind (run row12133Orientation.signs 26 0x80b440b3b062b2a1a251ba41ba8551a4b384b18460b35183b5a1ba4154b8b4985398b1985198ba859384b1849184b0844381a841) = box12133_10_gram206_run0 :=
  box12133_10_gram206_run0_eq

def box12133_10_gram206 : Tree 12 := .close 26 0x80b440b3b062b2a1a251ba41ba8551a4b384b18460b35183b5a1ba4154b8b4985398b1985198ba859384b1849184b0844381a841
private theorem box12133_10_gram206_checked : box12133_10_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram205_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram206_run (by decide +kernel)

private def box12133_10_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram205_right.bind (run row12133Orientation.signs 31 0x402142b04280218021308210321021b772b682a542a571b3b052a2b1b7a1b5a1b2a1a251ba41b7315180b498b19851985098ba859184b08490844081a841))).map Grid.toRows)
private def box12133_10_gram207_run0 : Option (Grid 12) := box12133_10_gram207_run0Rows.map Grid.ofRows
private theorem box12133_10_gram207_run0_eq : (box12133_10_gram205_right.bind (run row12133Orientation.signs 31 0x402142b04280218021308210321021b772b682a542a571b3b052a2b1b7a1b5a1b2a1a251ba41b7315180b498b19851985098ba859184b08490844081a841)) = box12133_10_gram207_run0 := by decide +kernel

private theorem box12133_10_gram207_run : box12133_10_gram205_right.bind (run row12133Orientation.signs 31 0x402142b04280218021308210321021b772b682a542a571b3b052a2b1b7a1b5a1b2a1a251ba41b7315180b498b19851985098ba859184b08490844081a841) = box12133_10_gram207_run0 :=
  box12133_10_gram207_run0_eq

def box12133_10_gram207 : Tree 12 := .close 31 0x402142b04280218021308210321021b772b682a542a571b3b052a2b1b7a1b5a1b2a1a251ba41b7315180b498b19851985098ba859184b08490844081a841
private theorem box12133_10_gram207_checked : box12133_10_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram205_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram207_run (by decide +kernel)

def box12133_10_gram205 : Tree 12 := .split 11 0x51a4958054b89084b58090b4ba84b0844081a8418031 4 8 (81645103894080) box12133_10_gram206 box12133_10_gram207
private theorem box12133_10_gram205_checked : box12133_10_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram204_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram205_run box12133_10_gram205_left_eq box12133_10_gram205_right_eq box12133_10_gram206_checked box12133_10_gram207_checked

private def box12133_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram204_right.bind (run row12133Orientation.signs 7 0xb58090b4ba84b0844081a8418031))).map Grid.toRows)
private def box12133_10_gram208_run0 : Option (Grid 12) := box12133_10_gram208_run0Rows.map Grid.ofRows
private theorem box12133_10_gram208_run0_eq : (box12133_10_gram204_right.bind (run row12133Orientation.signs 7 0xb58090b4ba84b0844081a8418031)) = box12133_10_gram208_run0 := by decide +kernel

private theorem box12133_10_gram208_run : box12133_10_gram204_right.bind (run row12133Orientation.signs 7 0xb58090b4ba84b0844081a8418031) = box12133_10_gram208_run0 :=
  box12133_10_gram208_run0_eq

private def box12133_10_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram208_run0 0 0 4 8 (81645103894080) false).map Grid.toRows)
private def box12133_10_gram208_left : Option (Grid 12) := box12133_10_gram208_leftRows.map Grid.ofRows
private theorem box12133_10_gram208_left_eq : splitChild? row12133Orientation.signs box12133_10_gram208_run0 0 0 4 8 (81645103894080) false = box12133_10_gram208_left := by decide +kernel

private def box12133_10_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram208_run0 0 0 4 8 (81645103894080) true).map Grid.toRows)
private def box12133_10_gram208_right : Option (Grid 12) := box12133_10_gram208_rightRows.map Grid.ofRows
private theorem box12133_10_gram208_right_eq : splitChild? row12133Orientation.signs box12133_10_gram208_run0 0 0 4 8 (81645103894080) true = box12133_10_gram208_right := by decide +kernel

private def box12133_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram208_left.bind (run row12133Orientation.signs 12 0x108551a454b8b5a151a45183ba4154b8b498b198ba859184))).map Grid.toRows)
private def box12133_10_gram209_run0 : Option (Grid 12) := box12133_10_gram209_run0Rows.map Grid.ofRows
private theorem box12133_10_gram209_run0_eq : (box12133_10_gram208_left.bind (run row12133Orientation.signs 12 0x108551a454b8b5a151a45183ba4154b8b498b198ba859184)) = box12133_10_gram209_run0 := by decide +kernel

private theorem box12133_10_gram209_run : box12133_10_gram208_left.bind (run row12133Orientation.signs 12 0x108551a454b8b5a151a45183ba4154b8b498b198ba859184) = box12133_10_gram209_run0 :=
  box12133_10_gram209_run0_eq

def box12133_10_gram209 : Tree 12 := .close 12 0x108551a454b8b5a151a45183ba4154b8b498b198ba859184
private theorem box12133_10_gram209_checked : box12133_10_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram208_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram209_run (by decide +kernel)

private def box12133_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram208_right.bind (run row12133Orientation.signs 22 0x312021a551a4a2b1ba4154b8b598ba85a8b4b1a49580b54054b8b4985098ba85b1849084b04343814081a841))).map Grid.toRows)
private def box12133_10_gram210_run0 : Option (Grid 12) := box12133_10_gram210_run0Rows.map Grid.ofRows
private theorem box12133_10_gram210_run0_eq : (box12133_10_gram208_right.bind (run row12133Orientation.signs 22 0x312021a551a4a2b1ba4154b8b598ba85a8b4b1a49580b54054b8b4985098ba85b1849084b04343814081a841)) = box12133_10_gram210_run0 := by decide +kernel

private theorem box12133_10_gram210_run : box12133_10_gram208_right.bind (run row12133Orientation.signs 22 0x312021a551a4a2b1ba4154b8b598ba85a8b4b1a49580b54054b8b4985098ba85b1849084b04343814081a841) = box12133_10_gram210_run0 :=
  box12133_10_gram210_run0_eq

def box12133_10_gram210 : Tree 12 := .close 22 0x312021a551a4a2b1ba4154b8b598ba85a8b4b1a49580b54054b8b4985098ba85b1849084b04343814081a841
private theorem box12133_10_gram210_checked : box12133_10_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram208_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram210_run (by decide +kernel)

def box12133_10_gram208 : Tree 12 := .split 7 0xb58090b4ba84b0844081a8418031 4 8 (81645103894080) box12133_10_gram209 box12133_10_gram210
private theorem box12133_10_gram208_checked : box12133_10_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram204_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram208_run box12133_10_gram208_left_eq box12133_10_gram208_right_eq box12133_10_gram209_checked box12133_10_gram210_checked

def box12133_10_gram204 : Tree 12 := .split 0 0x0 1 8 (140631616471862) box12133_10_gram205 box12133_10_gram208
private theorem box12133_10_gram204_checked : box12133_10_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram203_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram204_run box12133_10_gram204_left_eq box12133_10_gram204_right_eq box12133_10_gram205_checked box12133_10_gram208_checked

private theorem box12133_10_gram211_run : box12133_10_gram203_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram203_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram203_right

private def box12133_10_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram203_right 0 0 1 8 (140631616471862) false).map Grid.toRows)
private def box12133_10_gram211_left : Option (Grid 12) := box12133_10_gram211_leftRows.map Grid.ofRows
private theorem box12133_10_gram211_left_eq : splitChild? row12133Orientation.signs box12133_10_gram203_right 0 0 1 8 (140631616471862) false = box12133_10_gram211_left := by decide +kernel

private def box12133_10_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram203_right 0 0 1 8 (140631616471862) true).map Grid.toRows)
private def box12133_10_gram211_right : Option (Grid 12) := box12133_10_gram211_rightRows.map Grid.ofRows
private theorem box12133_10_gram211_right_eq : splitChild? row12133Orientation.signs box12133_10_gram203_right 0 0 1 8 (140631616471862) true = box12133_10_gram211_right := by decide +kernel

private def box12133_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram211_left.bind (run row12133Orientation.signs 32 0xb1a2a2b1b2a1a251ba412130b19851989185b1a451a4324095b854b8ba85b581425142a5b1a451a454b8b598ba85b5a154a151a454b8ba85b5a1ba415198b1a451a4958054b85098ba859084b580b19890b4ba849184b08443814081a8418031))).map Grid.toRows)
private def box12133_10_gram212_run0 : Option (Grid 12) := box12133_10_gram212_run0Rows.map Grid.ofRows
private theorem box12133_10_gram212_run0_eq : (box12133_10_gram211_left.bind (run row12133Orientation.signs 32 0xb1a2a2b1b2a1a251ba412130b19851989185b1a451a4324095b854b8ba85b581425142a5b1a451a454b8b598ba85b5a154a151a454b8ba85b5a1ba415198b1a451a4958054b85098ba859084b580b19890b4ba849184b08443814081a8418031)) = box12133_10_gram212_run0 := by decide +kernel

private def box12133_10_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram212_run0.bind (run row12133Orientation.signs 16 0xb1a2a2b1b2a1a251ba412130b19851989185b1a451a4324095b854b8ba85b581))).map Grid.toRows)
private def box12133_10_gram212_run32 : Option (Grid 12) := box12133_10_gram212_run32Rows.map Grid.ofRows
private theorem box12133_10_gram212_run32_eq : (box12133_10_gram212_run0.bind (run row12133Orientation.signs 16 0xb1a2a2b1b2a1a251ba412130b19851989185b1a451a4324095b854b8ba85b581)) = box12133_10_gram212_run32 := by decide +kernel

private theorem box12133_10_gram212_run : box12133_10_gram211_left.bind (run row12133Orientation.signs 48 0xb1a2a2b1b2a1a251ba412130b19851989185b1a451a4324095b854b8ba85b581425142a5b1a451a454b8b598ba85b5a154a151a454b8ba85b5a1ba415198b1a451a4958054b85098ba859084b580b19890b4ba849184b08443814081a8418031) = box12133_10_gram212_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0xb1a2a2b1b2a1a251ba412130b19851989185b1a451a4324095b854b8ba85b581425142a5b1a451a454b8b598ba85b5a154a151a454b8ba85b5a1ba415198b1a451a4958054b85098ba859084b580b19890b4ba849184b08443814081a8418031 box12133_10_gram212_run0_eq (box12133_10_gram212_run32_eq)

def box12133_10_gram212 : Tree 12 := .close 48 0xb1a2a2b1b2a1a251ba412130b19851989185b1a451a4324095b854b8ba85b581425142a5b1a451a454b8b598ba85b5a154a151a454b8ba85b5a1ba415198b1a451a4958054b85098ba859084b580b19890b4ba849184b08443814081a8418031
private theorem box12133_10_gram212_checked : box12133_10_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram211_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram212_run (by decide +kernel)

private def box12133_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram211_right.bind (run row12133Orientation.signs 6 0xb58090b4ba84b08440818031))).map Grid.toRows)
private def box12133_10_gram213_run0 : Option (Grid 12) := box12133_10_gram213_run0Rows.map Grid.ofRows
private theorem box12133_10_gram213_run0_eq : (box12133_10_gram211_right.bind (run row12133Orientation.signs 6 0xb58090b4ba84b08440818031)) = box12133_10_gram213_run0 := by decide +kernel

private theorem box12133_10_gram213_run : box12133_10_gram211_right.bind (run row12133Orientation.signs 6 0xb58090b4ba84b08440818031) = box12133_10_gram213_run0 :=
  box12133_10_gram213_run0_eq

private def box12133_10_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram213_run0 0 0 4 8 (81645103894080) false).map Grid.toRows)
private def box12133_10_gram213_left : Option (Grid 12) := box12133_10_gram213_leftRows.map Grid.ofRows
private theorem box12133_10_gram213_left_eq : splitChild? row12133Orientation.signs box12133_10_gram213_run0 0 0 4 8 (81645103894080) false = box12133_10_gram213_left := by decide +kernel

private def box12133_10_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram213_run0 0 0 4 8 (81645103894080) true).map Grid.toRows)
private def box12133_10_gram213_right : Option (Grid 12) := box12133_10_gram213_rightRows.map Grid.ofRows
private theorem box12133_10_gram213_right_eq : splitChild? row12133Orientation.signs box12133_10_gram213_run0 0 0 4 8 (81645103894080) true = box12133_10_gram213_right := by decide +kernel

private def box12133_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram213_left.bind (run row12133Orientation.signs 18 0x51a991b851b8b1a5ba85a1b4b5a4b1a451a45183ba41a94154b8b498b198ba859184a841))).map Grid.toRows)
private def box12133_10_gram214_run0 : Option (Grid 12) := box12133_10_gram214_run0Rows.map Grid.ofRows
private theorem box12133_10_gram214_run0_eq : (box12133_10_gram213_left.bind (run row12133Orientation.signs 18 0x51a991b851b8b1a5ba85a1b4b5a4b1a451a45183ba41a94154b8b498b198ba859184a841)) = box12133_10_gram214_run0 := by decide +kernel

private theorem box12133_10_gram214_run : box12133_10_gram213_left.bind (run row12133Orientation.signs 18 0x51a991b851b8b1a5ba85a1b4b5a4b1a451a45183ba41a94154b8b498b198ba859184a841) = box12133_10_gram214_run0 :=
  box12133_10_gram214_run0_eq

def box12133_10_gram214 : Tree 12 := .close 18 0x51a991b851b8b1a5ba85a1b4b5a4b1a451a45183ba41a94154b8b498b198ba859184a841
private theorem box12133_10_gram214_checked : box12133_10_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram213_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram214_run (by decide +kernel)

private def box12133_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram213_right.bind (run row12133Orientation.signs 17 0xa1b8ba85a8b4b1a4ba41b54054b8b498b1985098ba8591849084b04343814081a841))).map Grid.toRows)
private def box12133_10_gram215_run0 : Option (Grid 12) := box12133_10_gram215_run0Rows.map Grid.ofRows
private theorem box12133_10_gram215_run0_eq : (box12133_10_gram213_right.bind (run row12133Orientation.signs 17 0xa1b8ba85a8b4b1a4ba41b54054b8b498b1985098ba8591849084b04343814081a841)) = box12133_10_gram215_run0 := by decide +kernel

private theorem box12133_10_gram215_run : box12133_10_gram213_right.bind (run row12133Orientation.signs 17 0xa1b8ba85a8b4b1a4ba41b54054b8b498b1985098ba8591849084b04343814081a841) = box12133_10_gram215_run0 :=
  box12133_10_gram215_run0_eq

def box12133_10_gram215 : Tree 12 := .close 17 0xa1b8ba85a8b4b1a4ba41b54054b8b498b1985098ba8591849084b04343814081a841
private theorem box12133_10_gram215_checked : box12133_10_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram213_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram215_run (by decide +kernel)

def box12133_10_gram213 : Tree 12 := .split 6 0xb58090b4ba84b08440818031 4 8 (81645103894080) box12133_10_gram214 box12133_10_gram215
private theorem box12133_10_gram213_checked : box12133_10_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram211_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram213_run box12133_10_gram213_left_eq box12133_10_gram213_right_eq box12133_10_gram214_checked box12133_10_gram215_checked

def box12133_10_gram211 : Tree 12 := .split 0 0x0 1 8 (140631616471862) box12133_10_gram212 box12133_10_gram213
private theorem box12133_10_gram211_checked : box12133_10_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram203_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram211_run box12133_10_gram211_left_eq box12133_10_gram211_right_eq box12133_10_gram212_checked box12133_10_gram213_checked

def box12133_10_gram203 : Tree 12 := .split 1 0xb498 1 10 (93197953583196) box12133_10_gram204 box12133_10_gram211
private theorem box12133_10_gram203_checked : box12133_10_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram179_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram203_run box12133_10_gram203_left_eq box12133_10_gram203_right_eq box12133_10_gram204_checked box12133_10_gram211_checked

def box12133_10_gram179 : Tree 12 := .split 0 0x0 4 8 (62565308884137) box12133_10_gram180 box12133_10_gram203
theorem box12133_10_gram179_checked : box12133_10_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram178_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram179_run box12133_10_gram179_left_eq box12133_10_gram179_right_eq box12133_10_gram180_checked box12133_10_gram203_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
