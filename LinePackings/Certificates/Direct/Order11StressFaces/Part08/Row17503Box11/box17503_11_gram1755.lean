module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1754_left.bind (run row17503Orientation.signs 2 0x53a8a371))).map Grid.toRows)
private def box17503_11_gram1755_run0 : Option (Grid 11) := box17503_11_gram1755_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1755_run0_eq : (box17503_11_gram1754_left.bind (run row17503Orientation.signs 2 0x53a8a371)) = box17503_11_gram1755_run0 := by decide +kernel

private theorem box17503_11_gram1755_run : box17503_11_gram1754_left.bind (run row17503Orientation.signs 2 0x53a8a371) = box17503_11_gram1755_run0 :=
  box17503_11_gram1755_run0_eq

private def box17503_11_gram1755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1755_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1755_left : Option (Grid 11) := box17503_11_gram1755_leftRows.map Grid.ofRows
private theorem box17503_11_gram1755_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1755_run0 0 0 1 8 (126722505192529) false = box17503_11_gram1755_left := by decide +kernel

private def box17503_11_gram1755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1755_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1755_right : Option (Grid 11) := box17503_11_gram1755_rightRows.map Grid.ofRows
private theorem box17503_11_gram1755_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1755_run0 0 0 1 8 (126722505192529) true = box17503_11_gram1755_right := by decide +kernel

private def box17503_11_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1755_left.bind (run row17503Orientation.signs 4 0x91a4a98191a48031))).map Grid.toRows)
private def box17503_11_gram1756_run0 : Option (Grid 11) := box17503_11_gram1756_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1756_run0_eq : (box17503_11_gram1755_left.bind (run row17503Orientation.signs 4 0x91a4a98191a48031)) = box17503_11_gram1756_run0 := by decide +kernel

private theorem box17503_11_gram1756_run : box17503_11_gram1755_left.bind (run row17503Orientation.signs 4 0x91a4a98191a48031) = box17503_11_gram1756_run0 :=
  box17503_11_gram1756_run0_eq

private def box17503_11_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1756_run0 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1756_left : Option (Grid 11) := box17503_11_gram1756_leftRows.map Grid.ofRows
private theorem box17503_11_gram1756_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1756_run0 0 0 1 10 (186899799350856) false = box17503_11_gram1756_left := by decide +kernel

private def box17503_11_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1756_run0 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1756_right : Option (Grid 11) := box17503_11_gram1756_rightRows.map Grid.ofRows
private theorem box17503_11_gram1756_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1756_run0 0 0 1 10 (186899799350856) true = box17503_11_gram1756_right := by decide +kernel

private def box17503_11_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1756_left.bind (run row17503Orientation.signs 8 0x504354a1938151a454a1438151a851a484a140a1a031))).map Grid.toRows)
private def box17503_11_gram1757_run0 : Option (Grid 11) := box17503_11_gram1757_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1757_run0_eq : (box17503_11_gram1756_left.bind (run row17503Orientation.signs 8 0x504354a1938151a454a1438151a851a484a140a1a031)) = box17503_11_gram1757_run0 := by decide +kernel

private def box17503_11_gram1757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1757_run0.bind (run row17503Orientation.signs 3 0x504354a19381))).map Grid.toRows)
private def box17503_11_gram1757_run8 : Option (Grid 11) := box17503_11_gram1757_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1757_run8_eq : (box17503_11_gram1757_run0.bind (run row17503Orientation.signs 3 0x504354a19381)) = box17503_11_gram1757_run8 := by decide +kernel

private theorem box17503_11_gram1757_run : box17503_11_gram1756_left.bind (run row17503Orientation.signs 11 0x504354a1938151a454a1438151a851a484a140a1a031) = box17503_11_gram1757_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x504354a1938151a454a1438151a851a484a140a1a031 box17503_11_gram1757_run0_eq (box17503_11_gram1757_run8_eq)

private def box17503_11_gram1757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1757_run8 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1757_left : Option (Grid 11) := box17503_11_gram1757_leftRows.map Grid.ofRows
private theorem box17503_11_gram1757_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1757_run8 0 0 8 10 (-87089276379344) false = box17503_11_gram1757_left := by decide +kernel

private def box17503_11_gram1757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1757_run8 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1757_right : Option (Grid 11) := box17503_11_gram1757_rightRows.map Grid.ofRows
private theorem box17503_11_gram1757_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1757_run8 0 0 8 10 (-87089276379344) true = box17503_11_gram1757_right := by decide +kernel

private def box17503_11_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1757_left.bind (run row17503Orientation.signs 8 0x6052903153a891a850a891a4718387a184a1a981a381))).map Grid.toRows)
private def box17503_11_gram1758_run0 : Option (Grid 11) := box17503_11_gram1758_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1758_run0_eq : (box17503_11_gram1757_left.bind (run row17503Orientation.signs 8 0x6052903153a891a850a891a4718387a184a1a981a381)) = box17503_11_gram1758_run0 := by decide +kernel

private def box17503_11_gram1758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1758_run0.bind (run row17503Orientation.signs 3 0x6052903153a8))).map Grid.toRows)
private def box17503_11_gram1758_run8 : Option (Grid 11) := box17503_11_gram1758_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1758_run8_eq : (box17503_11_gram1758_run0.bind (run row17503Orientation.signs 3 0x6052903153a8)) = box17503_11_gram1758_run8 := by decide +kernel

private theorem box17503_11_gram1758_run : box17503_11_gram1757_left.bind (run row17503Orientation.signs 11 0x6052903153a891a850a891a4718387a184a1a981a381) = box17503_11_gram1758_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x6052903153a891a850a891a4718387a184a1a981a381 box17503_11_gram1758_run0_eq (box17503_11_gram1758_run8_eq)

private def box17503_11_gram1758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1758_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1758_left : Option (Grid 11) := box17503_11_gram1758_leftRows.map Grid.ofRows
private theorem box17503_11_gram1758_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1758_run8 0 0 1 8 (114613570270901) false = box17503_11_gram1758_left := by decide +kernel

private def box17503_11_gram1758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1758_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1758_right : Option (Grid 11) := box17503_11_gram1758_rightRows.map Grid.ofRows
private theorem box17503_11_gram1758_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1758_run8 0 0 1 8 (114613570270901) true = box17503_11_gram1758_right := by decide +kernel

private def box17503_11_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1758_left.bind (run row17503Orientation.signs 8 0x50424296928554a382a042a06480a25095a850a886a795a3a94340a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1759_run0 : Option (Grid 11) := box17503_11_gram1759_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1759_run0_eq : (box17503_11_gram1758_left.bind (run row17503Orientation.signs 8 0x50424296928554a382a042a06480a25095a850a886a795a3a94340a1a38193814381a0818031)) = box17503_11_gram1759_run0 := by decide +kernel

private def box17503_11_gram1759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1759_run0.bind (run row17503Orientation.signs 8 0x50424296928554a382a042a06480a25095a850a886a7))).map Grid.toRows)
private def box17503_11_gram1759_run8 : Option (Grid 11) := box17503_11_gram1759_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1759_run8_eq : (box17503_11_gram1759_run0.bind (run row17503Orientation.signs 8 0x50424296928554a382a042a06480a25095a850a886a7)) = box17503_11_gram1759_run8 := by decide +kernel

private def box17503_11_gram1759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1759_run8.bind (run row17503Orientation.signs 3 0x504242969285))).map Grid.toRows)
private def box17503_11_gram1759_run16 : Option (Grid 11) := box17503_11_gram1759_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1759_run16_eq : (box17503_11_gram1759_run8.bind (run row17503Orientation.signs 3 0x504242969285)) = box17503_11_gram1759_run16 := by decide +kernel

private theorem box17503_11_gram1759_run : box17503_11_gram1758_left.bind (run row17503Orientation.signs 19 0x50424296928554a382a042a06480a25095a850a886a795a3a94340a1a38193814381a0818031) = box17503_11_gram1759_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x50424296928554a382a042a06480a25095a850a886a795a3a94340a1a38193814381a0818031 box17503_11_gram1759_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x50424296928554a382a042a06480a25095a850a886a7 box17503_11_gram1759_run8_eq (box17503_11_gram1759_run16_eq))

def box17503_11_gram1759 : Tree 11 := .close 19 0x50424296928554a382a042a06480a25095a850a886a795a3a94340a1a38193814381a0818031
private theorem box17503_11_gram1759_checked : box17503_11_gram1759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1758_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1759_run (by decide +kernel)

private def box17503_11_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1758_right.bind (run row17503Orientation.signs 8 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a886a791a451a495a354a37183a94387a184a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1760_run0 : Option (Grid 11) := box17503_11_gram1760_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1760_run0_eq : (box17503_11_gram1758_right.bind (run row17503Orientation.signs 8 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a886a791a451a495a354a37183a94387a184a140a19781a38193814381a0818031)) = box17503_11_gram1760_run0 := by decide +kernel

private def box17503_11_gram1760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1760_run0.bind (run row17503Orientation.signs 8 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a886a791a451a495a354a37183a94387a1))).map Grid.toRows)
private def box17503_11_gram1760_run8 : Option (Grid 11) := box17503_11_gram1760_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1760_run8_eq : (box17503_11_gram1760_run0.bind (run row17503Orientation.signs 8 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a886a791a451a495a354a37183a94387a1)) = box17503_11_gram1760_run8 := by decide +kernel

private def box17503_11_gram1760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1760_run8.bind (run row17503Orientation.signs 8 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1760_run16 : Option (Grid 11) := box17503_11_gram1760_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1760_run16_eq : (box17503_11_gram1760_run8.bind (run row17503Orientation.signs 8 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a8)) = box17503_11_gram1760_run16 := by decide +kernel

private def box17503_11_gram1760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1760_run16.bind (run row17503Orientation.signs 8 0x9052504295a84296a9439381438190819271))).map Grid.toRows)
private def box17503_11_gram1760_run24 : Option (Grid 11) := box17503_11_gram1760_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1760_run24_eq : (box17503_11_gram1760_run16.bind (run row17503Orientation.signs 8 0x9052504295a84296a9439381438190819271)) = box17503_11_gram1760_run24 := by decide +kernel

private def box17503_11_gram1760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1760_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_11_gram1760_run32 : Option (Grid 11) := box17503_11_gram1760_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1760_run32_eq : (box17503_11_gram1760_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_11_gram1760_run32 := by decide +kernel

private theorem box17503_11_gram1760_run : box17503_11_gram1758_right.bind (run row17503Orientation.signs 33 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a886a791a451a495a354a37183a94387a184a140a19781a38193814381a0818031) = box17503_11_gram1760_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a886a791a451a495a354a37183a94387a184a140a19781a38193814381a0818031 box17503_11_gram1760_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a886a791a451a495a354a37183a94387a1 box17503_11_gram1760_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a8 box17503_11_gram1760_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9052504295a84296a9439381438190819271 box17503_11_gram1760_run24_eq (box17503_11_gram1760_run32_eq))))

def box17503_11_gram1760 : Tree 11 := .close 33 0x9052504295a84296a9439381438190819271425192316480215093a891a851a850a886a791a451a495a354a37183a94387a184a140a19781a38193814381a0818031
private theorem box17503_11_gram1760_checked : box17503_11_gram1760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1758_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1760_run (by decide +kernel)

def box17503_11_gram1758 : Tree 11 := .split 11 0x6052903153a891a850a891a4718387a184a1a981a381 1 8 (114613570270901) box17503_11_gram1759 box17503_11_gram1760
private theorem box17503_11_gram1758_checked : box17503_11_gram1758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1757_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1758_run box17503_11_gram1758_left_eq box17503_11_gram1758_right_eq box17503_11_gram1759_checked box17503_11_gram1760_checked

private def box17503_11_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1757_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081))).map Grid.toRows)
private def box17503_11_gram1761_run0 : Option (Grid 11) := box17503_11_gram1761_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1761_run0_eq : (box17503_11_gram1757_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081)) = box17503_11_gram1761_run0 := by decide +kernel

private theorem box17503_11_gram1761_run : box17503_11_gram1757_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081) = box17503_11_gram1761_run0 :=
  box17503_11_gram1761_run0_eq

private def box17503_11_gram1761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1761_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1761_left : Option (Grid 11) := box17503_11_gram1761_leftRows.map Grid.ofRows
private theorem box17503_11_gram1761_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1761_run0 0 0 1 8 (114613570270901) false = box17503_11_gram1761_left := by decide +kernel

private def box17503_11_gram1761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1761_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1761_right : Option (Grid 11) := box17503_11_gram1761_rightRows.map Grid.ofRows
private theorem box17503_11_gram1761_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1761_run0 0 0 1 8 (114613570270901) true = box17503_11_gram1761_right := by decide +kernel

private def box17503_11_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1761_left.bind (run row17503Orientation.signs 8 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a193814381408182a0a25053a851a850a886a7918487a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1762_run0 : Option (Grid 11) := box17503_11_gram1762_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1762_run0_eq : (box17503_11_gram1761_left.bind (run row17503Orientation.signs 8 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a193814381408182a0a25053a851a850a886a7918487a184a1a981a381a0818031)) = box17503_11_gram1762_run0 := by decide +kernel

private def box17503_11_gram1762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1762_run0.bind (run row17503Orientation.signs 8 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a193814381408182a0a25053a851a850a8))).map Grid.toRows)
private def box17503_11_gram1762_run8 : Option (Grid 11) := box17503_11_gram1762_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1762_run8_eq : (box17503_11_gram1762_run0.bind (run row17503Orientation.signs 8 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a193814381408182a0a25053a851a850a8)) = box17503_11_gram1762_run8 := by decide +kernel

private def box17503_11_gram1762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1762_run8.bind (run row17503Orientation.signs 8 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a1))).map Grid.toRows)
private def box17503_11_gram1762_run16 : Option (Grid 11) := box17503_11_gram1762_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1762_run16_eq : (box17503_11_gram1762_run8.bind (run row17503Orientation.signs 8 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a1)) = box17503_11_gram1762_run16 := by decide +kernel

private def box17503_11_gram1762_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1762_run16.bind (run row17503Orientation.signs 8 0x54323240432032a94296a28592a3a943))).map Grid.toRows)
private def box17503_11_gram1762_run24 : Option (Grid 11) := box17503_11_gram1762_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1762_run24_eq : (box17503_11_gram1762_run16.bind (run row17503Orientation.signs 8 0x54323240432032a94296a28592a3a943)) = box17503_11_gram1762_run24 := by decide +kernel

private theorem box17503_11_gram1762_run : box17503_11_gram1761_left.bind (run row17503Orientation.signs 32 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a193814381408182a0a25053a851a850a886a7918487a184a1a981a381a0818031) = box17503_11_gram1762_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a193814381408182a0a25053a851a850a886a7918487a184a1a981a381a0818031 box17503_11_gram1762_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a193814381408182a0a25053a851a850a8 box17503_11_gram1762_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a1 box17503_11_gram1762_run16_eq (box17503_11_gram1762_run24_eq)))

def box17503_11_gram1762 : Tree 11 := .close 32 0x54323240432032a94296a28592a3a94382a042a0648093a8a285a943605254a193814381408182a0a25053a851a850a886a7918487a184a1a981a381a0818031
private theorem box17503_11_gram1762_checked : box17503_11_gram1762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1761_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1762_run (by decide +kernel)

private def box17503_11_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1761_right.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_11_gram1763_run0 : Option (Grid 11) := box17503_11_gram1763_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1763_run0_eq : (box17503_11_gram1761_right.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031)) = box17503_11_gram1763_run0 := by decide +kernel

private def box17503_11_gram1763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1763_run0.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a891a851a850a886a791a454a3a94387a1))).map Grid.toRows)
private def box17503_11_gram1763_run8 : Option (Grid 11) := box17503_11_gram1763_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1763_run8_eq : (box17503_11_gram1763_run0.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a891a851a850a886a791a454a3a94387a1)) = box17503_11_gram1763_run8 := by decide +kernel

private def box17503_11_gram1763_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1763_run8.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a8))).map Grid.toRows)
private def box17503_11_gram1763_run16 : Option (Grid 11) := box17503_11_gram1763_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1763_run16_eq : (box17503_11_gram1763_run8.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a8)) = box17503_11_gram1763_run16 := by decide +kernel

private def box17503_11_gram1763_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1763_run16.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381))).map Grid.toRows)
private def box17503_11_gram1763_run24 : Option (Grid 11) := box17503_11_gram1763_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1763_run24_eq : (box17503_11_gram1763_run16.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381)) = box17503_11_gram1763_run24 := by decide +kernel

private def box17503_11_gram1763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1763_run24.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a8))).map Grid.toRows)
private def box17503_11_gram1763_run32 : Option (Grid 11) := box17503_11_gram1763_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1763_run32_eq : (box17503_11_gram1763_run24.bind (run row17503Orientation.signs 8 0x209492a342a34293a25392439052405250429081324095a8)) = box17503_11_gram1763_run32 := by decide +kernel

private def box17503_11_gram1763_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1763_run32.bind (run row17503Orientation.signs 4 0x209492a342a34293))).map Grid.toRows)
private def box17503_11_gram1763_run40 : Option (Grid 11) := box17503_11_gram1763_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1763_run40_eq : (box17503_11_gram1763_run32.bind (run row17503Orientation.signs 4 0x209492a342a34293)) = box17503_11_gram1763_run40 := by decide +kernel

private theorem box17503_11_gram1763_run : box17503_11_gram1761_right.bind (run row17503Orientation.signs 44 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031) = box17503_11_gram1763_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031 box17503_11_gram1763_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a891a851a850a886a791a454a3a94387a1 box17503_11_gram1763_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a8 box17503_11_gram1763_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381 box17503_11_gram1763_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x209492a342a34293a25392439052405250429081324095a8 box17503_11_gram1763_run32_eq (box17503_11_gram1763_run40_eq)))))

def box17503_11_gram1763 : Tree 11 := .close 44 0x209492a342a34293a25392439052405250429081324095a893a84296928591a495a354a3a9439381438140814251903182a06480a25053a891a851a850a886a791a454a3a94387a184a1a981a38193814381a08140818031
private theorem box17503_11_gram1763_checked : box17503_11_gram1763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1761_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1763_run (by decide +kernel)

def box17503_11_gram1761 : Tree 11 := .split 4 0x605250a884a1a081 1 8 (114613570270901) box17503_11_gram1762 box17503_11_gram1763
private theorem box17503_11_gram1761_checked : box17503_11_gram1761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1757_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1761_run box17503_11_gram1761_left_eq box17503_11_gram1761_right_eq box17503_11_gram1762_checked box17503_11_gram1763_checked

def box17503_11_gram1757 : Tree 11 := .split 11 0x504354a1938151a454a1438151a851a484a140a1a031 8 10 (-87089276379344) box17503_11_gram1758 box17503_11_gram1761
private theorem box17503_11_gram1757_checked : box17503_11_gram1757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1756_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1757_run box17503_11_gram1757_left_eq box17503_11_gram1757_right_eq box17503_11_gram1758_checked box17503_11_gram1761_checked

private def box17503_11_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1756_right.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381a37184a0648091a850a886a791a451a490a4718387a184a140a1a981a041a031))).map Grid.toRows)
private def box17503_11_gram1764_run0 : Option (Grid 11) := box17503_11_gram1764_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1764_run0_eq : (box17503_11_gram1756_right.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381a37184a0648091a850a886a791a451a490a4718387a184a140a1a981a041a031)) = box17503_11_gram1764_run0 := by decide +kernel

private def box17503_11_gram1764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1764_run0.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381a37184a0648091a850a886a791a451a4))).map Grid.toRows)
private def box17503_11_gram1764_run8 : Option (Grid 11) := box17503_11_gram1764_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1764_run8_eq : (box17503_11_gram1764_run0.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381a37184a0648091a850a886a791a451a4)) = box17503_11_gram1764_run8 := by decide +kernel

private def box17503_11_gram1764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1764_run8.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381))).map Grid.toRows)
private def box17503_11_gram1764_run16 : Option (Grid 11) := box17503_11_gram1764_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1764_run16_eq : (box17503_11_gram1764_run8.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381)) = box17503_11_gram1764_run16 := by decide +kernel

private def box17503_11_gram1764_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1764_run16.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a46084))).map Grid.toRows)
private def box17503_11_gram1764_run24 : Option (Grid 11) := box17503_11_gram1764_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1764_run24_eq : (box17503_11_gram1764_run16.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a46084)) = box17503_11_gram1764_run24 := by decide +kernel

private def box17503_11_gram1764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1764_run24.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a94191803240429690629081))).map Grid.toRows)
private def box17503_11_gram1764_run32 : Option (Grid 11) := box17503_11_gram1764_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1764_run32_eq : (box17503_11_gram1764_run24.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a2539381a94191803240429690629081)) = box17503_11_gram1764_run32 := by decide +kernel

private def box17503_11_gram1764_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1764_run32.bind (run row17503Orientation.signs 7 0xa421213032a94296a28592a382a3))).map Grid.toRows)
private def box17503_11_gram1764_run40 : Option (Grid 11) := box17503_11_gram1764_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1764_run40_eq : (box17503_11_gram1764_run32.bind (run row17503Orientation.signs 7 0xa421213032a94296a28592a382a3)) = box17503_11_gram1764_run40 := by decide +kernel

private theorem box17503_11_gram1764_run : box17503_11_gram1756_right.bind (run row17503Orientation.signs 47 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381a37184a0648091a850a886a791a451a490a4718387a184a140a1a981a041a031) = box17503_11_gram1764_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381a37184a0648091a850a886a791a451a490a4718387a184a140a1a981a041a031 box17503_11_gram1764_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381a37184a0648091a850a886a791a451a4 box17503_11_gram1764_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381 box17503_11_gram1764_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a46084 box17503_11_gram1764_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa421213032a94296a28592a382a3a2539381a94191803240429690629081 box17503_11_gram1764_run32_eq (box17503_11_gram1764_run40_eq)))))

def box17503_11_gram1764 : Tree 11 := .close 47 0xa421213032a94296a28592a382a3a2539381a9419180324042969062908192714251648053a8519891a451a4608495a354a3a943605254a1978193814381a37184a0648091a850a886a791a451a490a4718387a184a140a1a981a041a031
private theorem box17503_11_gram1764_checked : box17503_11_gram1764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1756_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1764_run (by decide +kernel)

def box17503_11_gram1756 : Tree 11 := .split 4 0x91a4a98191a48031 1 10 (186899799350856) box17503_11_gram1757 box17503_11_gram1764
private theorem box17503_11_gram1756_checked : box17503_11_gram1756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1755_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1756_run box17503_11_gram1756_left_eq box17503_11_gram1756_right_eq box17503_11_gram1757_checked box17503_11_gram1764_checked

private def box17503_11_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1755_right.bind (run row17503Orientation.signs 8 0x91a4a941503153a8519891a451a495a3a94393814381a371a94191a886a791a490a4718387a184a140a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram1765_run0 : Option (Grid 11) := box17503_11_gram1765_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1765_run0_eq : (box17503_11_gram1755_right.bind (run row17503Orientation.signs 8 0x91a4a941503153a8519891a451a495a3a94393814381a371a94191a886a791a490a4718387a184a140a1a981a0818031)) = box17503_11_gram1765_run0 := by decide +kernel

private def box17503_11_gram1765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1765_run0.bind (run row17503Orientation.signs 8 0x91a4a941503153a8519891a451a495a3a94393814381a371a94191a886a791a4))).map Grid.toRows)
private def box17503_11_gram1765_run8 : Option (Grid 11) := box17503_11_gram1765_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1765_run8_eq : (box17503_11_gram1765_run0.bind (run row17503Orientation.signs 8 0x91a4a941503153a8519891a451a495a3a94393814381a371a94191a886a791a4)) = box17503_11_gram1765_run8 := by decide +kernel

private def box17503_11_gram1765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1765_run8.bind (run row17503Orientation.signs 8 0x91a4a941503153a8519891a451a495a3))).map Grid.toRows)
private def box17503_11_gram1765_run16 : Option (Grid 11) := box17503_11_gram1765_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1765_run16_eq : (box17503_11_gram1765_run8.bind (run row17503Orientation.signs 8 0x91a4a941503153a8519891a451a495a3)) = box17503_11_gram1765_run16 := by decide +kernel

private theorem box17503_11_gram1765_run : box17503_11_gram1755_right.bind (run row17503Orientation.signs 24 0x91a4a941503153a8519891a451a495a3a94393814381a371a94191a886a791a490a4718387a184a140a1a981a0818031) = box17503_11_gram1765_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x91a4a941503153a8519891a451a495a3a94393814381a371a94191a886a791a490a4718387a184a140a1a981a0818031 box17503_11_gram1765_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x91a4a941503153a8519891a451a495a3a94393814381a371a94191a886a791a4 box17503_11_gram1765_run8_eq (box17503_11_gram1765_run16_eq))

private def box17503_11_gram1765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1765_run16 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1765_left : Option (Grid 11) := box17503_11_gram1765_leftRows.map Grid.ofRows
private theorem box17503_11_gram1765_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1765_run16 0 0 1 10 (186899799350856) false = box17503_11_gram1765_left := by decide +kernel

private def box17503_11_gram1765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1765_run16 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1765_right : Option (Grid 11) := box17503_11_gram1765_rightRows.map Grid.ofRows
private theorem box17503_11_gram1765_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1765_run16 0 0 1 10 (186899799350856) true = box17503_11_gram1765_right := by decide +kernel

private def box17503_11_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1765_left.bind (run row17503Orientation.signs 8 0x8491867161946480605250a891a495a384a140a1a371a941a031))).map Grid.toRows)
private def box17503_11_gram1766_run0 : Option (Grid 11) := box17503_11_gram1766_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1766_run0_eq : (box17503_11_gram1765_left.bind (run row17503Orientation.signs 8 0x8491867161946480605250a891a495a384a140a1a371a941a031)) = box17503_11_gram1766_run0 := by decide +kernel

private def box17503_11_gram1766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1766_run0.bind (run row17503Orientation.signs 5 0x84918671619464806052))).map Grid.toRows)
private def box17503_11_gram1766_run8 : Option (Grid 11) := box17503_11_gram1766_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1766_run8_eq : (box17503_11_gram1766_run0.bind (run row17503Orientation.signs 5 0x84918671619464806052)) = box17503_11_gram1766_run8 := by decide +kernel

private theorem box17503_11_gram1766_run : box17503_11_gram1765_left.bind (run row17503Orientation.signs 13 0x8491867161946480605250a891a495a384a140a1a371a941a031) = box17503_11_gram1766_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8491867161946480605250a891a495a384a140a1a371a941a031 box17503_11_gram1766_run0_eq (box17503_11_gram1766_run8_eq)

private def box17503_11_gram1766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1766_run8 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1766_left : Option (Grid 11) := box17503_11_gram1766_leftRows.map Grid.ofRows
private theorem box17503_11_gram1766_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1766_run8 0 0 8 10 (-87089276379344) false = box17503_11_gram1766_left := by decide +kernel

private def box17503_11_gram1766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1766_run8 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1766_right : Option (Grid 11) := box17503_11_gram1766_rightRows.map Grid.ofRows
private theorem box17503_11_gram1766_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1766_run8 0 0 8 10 (-87089276379344) true = box17503_11_gram1766_right := by decide +kernel

private def box17503_11_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1766_left.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a890a850a891a451a4608454a387a184a140a1a9814381a081))).map Grid.toRows)
private def box17503_11_gram1767_run0 : Option (Grid 11) := box17503_11_gram1767_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1767_run0_eq : (box17503_11_gram1766_left.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a890a850a891a451a4608454a387a184a140a1a9814381a081)) = box17503_11_gram1767_run0 := by decide +kernel

private def box17503_11_gram1767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1767_run0.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a890a850a891a451a4))).map Grid.toRows)
private def box17503_11_gram1767_run8 : Option (Grid 11) := box17503_11_gram1767_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1767_run8_eq : (box17503_11_gram1767_run0.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a890a850a891a451a4)) = box17503_11_gram1767_run8 := by decide +kernel

private def box17503_11_gram1767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1767_run8.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a94121506520))).map Grid.toRows)
private def box17503_11_gram1767_run16 : Option (Grid 11) := box17503_11_gram1767_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1767_run16_eq : (box17503_11_gram1767_run8.bind (run row17503Orientation.signs 8 0x3190931091a4906260529381908192717251a94121506520)) = box17503_11_gram1767_run16 := by decide +kernel

private def box17503_11_gram1767_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1767_run16.bind (run row17503Orientation.signs 4 0x3190931091a49062))).map Grid.toRows)
private def box17503_11_gram1767_run24 : Option (Grid 11) := box17503_11_gram1767_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1767_run24_eq : (box17503_11_gram1767_run16.bind (run row17503Orientation.signs 4 0x3190931091a49062)) = box17503_11_gram1767_run24 := by decide +kernel

private theorem box17503_11_gram1767_run : box17503_11_gram1766_left.bind (run row17503Orientation.signs 28 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a890a850a891a451a4608454a387a184a140a1a9814381a081) = box17503_11_gram1767_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a890a850a891a451a4608454a387a184a140a1a9814381a081 box17503_11_gram1767_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a890a850a891a451a4 box17503_11_gram1767_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x3190931091a4906260529381908192717251a94121506520 box17503_11_gram1767_run16_eq (box17503_11_gram1767_run24_eq)))

def box17503_11_gram1767 : Tree 11 := .close 28 0x3190931091a4906260529381908192717251a9412150652097a875a891a851a890a850a891a451a4608454a387a184a140a1a9814381a081
private theorem box17503_11_gram1767_checked : box17503_11_gram1767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1766_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1767_run (by decide +kernel)

private def box17503_11_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1766_right.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a853a891a851a890a850a891a451a4619484a354a3a94393814381867164806120))).map Grid.toRows)
private def box17503_11_gram1768_run0 : Option (Grid 11) := box17503_11_gram1768_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1768_run0_eq : (box17503_11_gram1766_right.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a853a891a851a890a850a891a451a4619484a354a3a94393814381867164806120)) = box17503_11_gram1768_run0 := by decide +kernel

private def box17503_11_gram1768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1768_run0.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a853a891a851a890a850a891a451a46194))).map Grid.toRows)
private def box17503_11_gram1768_run8 : Option (Grid 11) := box17503_11_gram1768_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1768_run8_eq : (box17503_11_gram1768_run0.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a853a891a851a890a850a891a451a46194)) = box17503_11_gram1768_run8 := by decide +kernel

private def box17503_11_gram1768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1768_run8.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a8))).map Grid.toRows)
private def box17503_11_gram1768_run16 : Option (Grid 11) := box17503_11_gram1768_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1768_run16_eq : (box17503_11_gram1768_run8.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a8)) = box17503_11_gram1768_run16 := by decide +kernel

private def box17503_11_gram1768_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1768_run16.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a46194))).map Grid.toRows)
private def box17503_11_gram1768_run24 : Option (Grid 11) := box17503_11_gram1768_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1768_run24_eq : (box17503_11_gram1768_run16.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a46194)) = box17503_11_gram1768_run24 := by decide +kernel

private def box17503_11_gram1768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1768_run24.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a943))).map Grid.toRows)
private def box17503_11_gram1768_run32 : Option (Grid 11) := box17503_11_gram1768_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1768_run32_eq : (box17503_11_gram1768_run24.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a943)) = box17503_11_gram1768_run32 := by decide +kernel

private def box17503_11_gram1768_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1768_run32.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a943906243819081927142519231648021503210))).map Grid.toRows)
private def box17503_11_gram1768_run40 : Option (Grid 11) := box17503_11_gram1768_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1768_run40_eq : (box17503_11_gram1768_run32.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a943906243819081927142519231648021503210)) = box17503_11_gram1768_run40 := by decide +kernel

private def box17503_11_gram1768_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1768_run40.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a9439062))).map Grid.toRows)
private def box17503_11_gram1768_run48 : Option (Grid 11) := box17503_11_gram1768_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1768_run48_eq : (box17503_11_gram1768_run40.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a9439062)) = box17503_11_gram1768_run48 := by decide +kernel

private def box17503_11_gram1768_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1768_run48.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180))).map Grid.toRows)
private def box17503_11_gram1768_run56 : Option (Grid 11) := box17503_11_gram1768_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1768_run56_eq : (box17503_11_gram1768_run48.bind (run row17503Orientation.signs 8 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180)) = box17503_11_gram1768_run56 := by decide +kernel

private def box17503_11_gram1768_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1768_run56.bind (run row17503Orientation.signs 4 0x20a8a29882a5a285))).map Grid.toRows)
private def box17503_11_gram1768_run64 : Option (Grid 11) := box17503_11_gram1768_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1768_run64_eq : (box17503_11_gram1768_run56.bind (run row17503Orientation.signs 4 0x20a8a29882a5a285)) = box17503_11_gram1768_run64 := by decide +kernel

private theorem box17503_11_gram1768_run : box17503_11_gram1766_right.bind (run row17503Orientation.signs 68 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a853a891a851a890a850a891a451a4619484a354a3a94393814381867164806120) = box17503_11_gram1768_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a853a891a851a890a850a891a451a4619484a354a3a94393814381867164806120 box17503_11_gram1768_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a853a891a851a890a850a891a451a46194 box17503_11_gram1768_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a8 box17503_11_gram1768_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a46194 box17503_11_gram1768_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a943 box17503_11_gram1768_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a943906243819081927142519231648021503210 box17503_11_gram1768_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a9439062 box17503_11_gram1768_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180 box17503_11_gram1768_run56_eq (box17503_11_gram1768_run64_eq))))))))

def box17503_11_gram1768 : Tree 11 := .close 68 0x20a8a29882a5a285a08592a382a3a293a2535042a9419180324093a84296829591a454a3a94390624381908192714251923164802150321095a893a891a451a4608484a354a3a9439781438186716480612093a891a4619484a3a9436052438186716480215093a853a891a851a890a850a891a451a4619484a354a3a94393814381867164806120
private theorem box17503_11_gram1768_checked : box17503_11_gram1768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1766_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1768_run (by decide +kernel)

def box17503_11_gram1766 : Tree 11 := .split 13 0x8491867161946480605250a891a495a384a140a1a371a941a031 8 10 (-87089276379344) box17503_11_gram1767 box17503_11_gram1768
private theorem box17503_11_gram1766_checked : box17503_11_gram1766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1765_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1766_run box17503_11_gram1766_left_eq box17503_11_gram1766_right_eq box17503_11_gram1767_checked box17503_11_gram1768_checked

private def box17503_11_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1765_right.bind (run row17503Orientation.signs 8 0x209660949062605290819271725164802150652097a875a891a890a850a886a791a451a4608454a3867387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_11_gram1769_run0 : Option (Grid 11) := box17503_11_gram1769_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1769_run0_eq : (box17503_11_gram1765_right.bind (run row17503Orientation.signs 8 0x209660949062605290819271725164802150652097a875a891a890a850a886a791a451a4608454a3867387a184a140a1a981a081a371a031)) = box17503_11_gram1769_run0 := by decide +kernel

private def box17503_11_gram1769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1769_run0.bind (run row17503Orientation.signs 8 0x209660949062605290819271725164802150652097a875a891a890a850a886a791a451a4608454a3))).map Grid.toRows)
private def box17503_11_gram1769_run8 : Option (Grid 11) := box17503_11_gram1769_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1769_run8_eq : (box17503_11_gram1769_run0.bind (run row17503Orientation.signs 8 0x209660949062605290819271725164802150652097a875a891a890a850a886a791a451a4608454a3)) = box17503_11_gram1769_run8 := by decide +kernel

private def box17503_11_gram1769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1769_run8.bind (run row17503Orientation.signs 8 0x209660949062605290819271725164802150652097a875a8))).map Grid.toRows)
private def box17503_11_gram1769_run16 : Option (Grid 11) := box17503_11_gram1769_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1769_run16_eq : (box17503_11_gram1769_run8.bind (run row17503Orientation.signs 8 0x209660949062605290819271725164802150652097a875a8)) = box17503_11_gram1769_run16 := by decide +kernel

private def box17503_11_gram1769_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1769_run16.bind (run row17503Orientation.signs 4 0x2096609490626052))).map Grid.toRows)
private def box17503_11_gram1769_run24 : Option (Grid 11) := box17503_11_gram1769_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1769_run24_eq : (box17503_11_gram1769_run16.bind (run row17503Orientation.signs 4 0x2096609490626052)) = box17503_11_gram1769_run24 := by decide +kernel

private theorem box17503_11_gram1769_run : box17503_11_gram1765_right.bind (run row17503Orientation.signs 28 0x209660949062605290819271725164802150652097a875a891a890a850a886a791a451a4608454a3867387a184a140a1a981a081a371a031) = box17503_11_gram1769_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x209660949062605290819271725164802150652097a875a891a890a850a886a791a451a4608454a3867387a184a140a1a981a081a371a031 box17503_11_gram1769_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x209660949062605290819271725164802150652097a875a891a890a850a886a791a451a4608454a3 box17503_11_gram1769_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x209660949062605290819271725164802150652097a875a8 box17503_11_gram1769_run16_eq (box17503_11_gram1769_run24_eq)))

def box17503_11_gram1769 : Tree 11 := .close 28 0x209660949062605290819271725164802150652097a875a891a890a850a886a791a451a4608454a3867387a184a140a1a981a081a371a031
private theorem box17503_11_gram1769_checked : box17503_11_gram1769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1765_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1769_run (by decide +kernel)

def box17503_11_gram1765 : Tree 11 := .split 24 0x91a4a941503153a8519891a451a495a3a94393814381a371a94191a886a791a490a4718387a184a140a1a981a0818031 1 10 (186899799350856) box17503_11_gram1766 box17503_11_gram1769
private theorem box17503_11_gram1765_checked : box17503_11_gram1765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1755_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1765_run box17503_11_gram1765_left_eq box17503_11_gram1765_right_eq box17503_11_gram1766_checked box17503_11_gram1769_checked

def box17503_11_gram1755 : Tree 11 := .split 2 0x53a8a371 1 8 (126722505192529) box17503_11_gram1756 box17503_11_gram1765
theorem box17503_11_gram1755_checked : box17503_11_gram1755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1754_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1755_run box17503_11_gram1755_left_eq box17503_11_gram1755_right_eq box17503_11_gram1756_checked box17503_11_gram1765_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
