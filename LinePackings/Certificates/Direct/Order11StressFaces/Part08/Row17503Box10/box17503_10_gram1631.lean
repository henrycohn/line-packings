module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram1631_run : box17503_10_gram1630_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1630_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1630_left

private def box17503_10_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1630_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1631_left : Option (Grid 11) := box17503_10_gram1631_leftRows.map Grid.ofRows
private theorem box17503_10_gram1631_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1630_left 0 0 1 8 (126034387028458) false = box17503_10_gram1631_left := by decide +kernel

private def box17503_10_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1630_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1631_right : Option (Grid 11) := box17503_10_gram1631_rightRows.map Grid.ofRows
private theorem box17503_10_gram1631_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1630_left 0 0 1 8 (126034387028458) true = box17503_10_gram1631_right := by decide +kernel

private def box17503_10_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1631_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1632_run0 : Option (Grid 11) := box17503_10_gram1632_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1632_run0_eq : (box17503_10_gram1631_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1632_run0 := by decide +kernel

private theorem box17503_10_gram1632_run : box17503_10_gram1631_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1632_run0 :=
  box17503_10_gram1632_run0_eq

private def box17503_10_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1632_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1632_left : Option (Grid 11) := box17503_10_gram1632_leftRows.map Grid.ofRows
private theorem box17503_10_gram1632_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1632_run0 0 0 1 10 (186420925855643) false = box17503_10_gram1632_left := by decide +kernel

private def box17503_10_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1632_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1632_right : Option (Grid 11) := box17503_10_gram1632_rightRows.map Grid.ofRows
private theorem box17503_10_gram1632_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1632_run0 0 0 1 10 (186420925855643) true = box17503_10_gram1632_right := by decide +kernel

private def box17503_10_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1632_left.bind (run row17503Orientation.signs 8 0x504354a191a451a454a19381438153a851a851a484a140a1a981a371a031))).map Grid.toRows)
private def box17503_10_gram1633_run0 : Option (Grid 11) := box17503_10_gram1633_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1633_run0_eq : (box17503_10_gram1632_left.bind (run row17503Orientation.signs 8 0x504354a191a451a454a19381438153a851a851a484a140a1a981a371a031)) = box17503_10_gram1633_run0 := by decide +kernel

private def box17503_10_gram1633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1633_run0.bind (run row17503Orientation.signs 7 0x504354a191a451a454a193814381))).map Grid.toRows)
private def box17503_10_gram1633_run8 : Option (Grid 11) := box17503_10_gram1633_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1633_run8_eq : (box17503_10_gram1633_run0.bind (run row17503Orientation.signs 7 0x504354a191a451a454a193814381)) = box17503_10_gram1633_run8 := by decide +kernel

private theorem box17503_10_gram1633_run : box17503_10_gram1632_left.bind (run row17503Orientation.signs 15 0x504354a191a451a454a19381438153a851a851a484a140a1a981a371a031) = box17503_10_gram1633_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x504354a191a451a454a19381438153a851a851a484a140a1a981a371a031 box17503_10_gram1633_run0_eq (box17503_10_gram1633_run8_eq)

private def box17503_10_gram1633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1633_run8 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1633_left : Option (Grid 11) := box17503_10_gram1633_leftRows.map Grid.ofRows
private theorem box17503_10_gram1633_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1633_run8 0 0 8 10 (-86218335450391) false = box17503_10_gram1633_left := by decide +kernel

private def box17503_10_gram1633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1633_run8 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1633_right : Option (Grid 11) := box17503_10_gram1633_rightRows.map Grid.ofRows
private theorem box17503_10_gram1633_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1633_run8 0 0 8 10 (-86218335450391) true = box17503_10_gram1633_right := by decide +kernel

private def box17503_10_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1633_left.bind (run row17503Orientation.signs 8 0x53a891a46052a981903191a850a891a484a1a981a381))).map Grid.toRows)
private def box17503_10_gram1634_run0 : Option (Grid 11) := box17503_10_gram1634_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1634_run0_eq : (box17503_10_gram1633_left.bind (run row17503Orientation.signs 8 0x53a891a46052a981903191a850a891a484a1a981a381)) = box17503_10_gram1634_run0 := by decide +kernel

private def box17503_10_gram1634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1634_run0.bind (run row17503Orientation.signs 3 0x53a891a46052))).map Grid.toRows)
private def box17503_10_gram1634_run8 : Option (Grid 11) := box17503_10_gram1634_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1634_run8_eq : (box17503_10_gram1634_run0.bind (run row17503Orientation.signs 3 0x53a891a46052)) = box17503_10_gram1634_run8 := by decide +kernel

private theorem box17503_10_gram1634_run : box17503_10_gram1633_left.bind (run row17503Orientation.signs 11 0x53a891a46052a981903191a850a891a484a1a981a381) = box17503_10_gram1634_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a891a46052a981903191a850a891a484a1a981a381 box17503_10_gram1634_run0_eq (box17503_10_gram1634_run8_eq)

private def box17503_10_gram1634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1634_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1634_left : Option (Grid 11) := box17503_10_gram1634_leftRows.map Grid.ofRows
private theorem box17503_10_gram1634_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1634_run8 0 0 1 8 (113882409923818) false = box17503_10_gram1634_left := by decide +kernel

private def box17503_10_gram1634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1634_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1634_right : Option (Grid 11) := box17503_10_gram1634_rightRows.map Grid.ofRows
private theorem box17503_10_gram1634_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1634_run8 0 0 1 8 (113882409923818) true = box17503_10_gram1634_right := by decide +kernel

private def box17503_10_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1634_left.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a893a853a851a850a886a795a354a3a94387a184a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_10_gram1635_run0 : Option (Grid 11) := box17503_10_gram1635_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1635_run0_eq : (box17503_10_gram1634_left.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a893a853a851a850a886a795a354a3a94387a184a1a38193814381a08140818031)) = box17503_10_gram1635_run0 := by decide +kernel

private def box17503_10_gram1635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1635_run0.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a893a853a851a850a886a795a354a3a943))).map Grid.toRows)
private def box17503_10_gram1635_run8 : Option (Grid 11) := box17503_10_gram1635_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1635_run8_eq : (box17503_10_gram1635_run0.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a893a853a851a850a886a795a354a3a943)) = box17503_10_gram1635_run8 := by decide +kernel

private def box17503_10_gram1635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1635_run8.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a8))).map Grid.toRows)
private def box17503_10_gram1635_run16 : Option (Grid 11) := box17503_10_gram1635_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1635_run16_eq : (box17503_10_gram1635_run8.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a8)) = box17503_10_gram1635_run16 := by decide +kernel

private def box17503_10_gram1635_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1635_run16.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a943))).map Grid.toRows)
private def box17503_10_gram1635_run24 : Option (Grid 11) := box17503_10_gram1635_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1635_run24_eq : (box17503_10_gram1635_run16.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285928554a3a943)) = box17503_10_gram1635_run24 := by decide +kernel

private def box17503_10_gram1635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1635_run24.bind (run row17503Orientation.signs 1 0x5432))).map Grid.toRows)
private def box17503_10_gram1635_run32 : Option (Grid 11) := box17503_10_gram1635_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1635_run32_eq : (box17503_10_gram1635_run24.bind (run row17503Orientation.signs 1 0x5432)) = box17503_10_gram1635_run32 := by decide +kernel

private theorem box17503_10_gram1635_run : box17503_10_gram1634_left.bind (run row17503Orientation.signs 33 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a893a853a851a850a886a795a354a3a94387a184a1a38193814381a08140818031) = box17503_10_gram1635_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a893a853a851a850a886a795a354a3a94387a184a1a38193814381a08140818031 box17503_10_gram1635_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a893a853a851a850a886a795a354a3a943 box17503_10_gram1635_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a8 box17503_10_gram1635_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x54323240432032a94296a285928554a3a943 box17503_10_gram1635_run24_eq (box17503_10_gram1635_run32_eq))))

def box17503_10_gram1635 : Tree 11 := .close 33 0x54323240432032a94296a285928554a3a94343814081425182a06480a250215095a893a853a851a850a886a795a354a3a94387a184a1a38193814381a08140818031
private theorem box17503_10_gram1635_checked : box17503_10_gram1635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1634_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1635_run (by decide +kernel)

private def box17503_10_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1634_right.bind (run row17503Orientation.signs 8 0x209660949062605290819271648021506520519891a46084a943978193814381408195a891a851a890a850a886a795a37183a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1636_run0 : Option (Grid 11) := box17503_10_gram1636_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1636_run0_eq : (box17503_10_gram1634_right.bind (run row17503Orientation.signs 8 0x209660949062605290819271648021506520519891a46084a943978193814381408195a891a851a890a850a886a795a37183a94387a184a1a38193814381a0818031)) = box17503_10_gram1636_run0 := by decide +kernel

private def box17503_10_gram1636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1636_run0.bind (run row17503Orientation.signs 8 0x209660949062605290819271648021506520519891a46084a943978193814381408195a891a851a890a850a886a795a37183))).map Grid.toRows)
private def box17503_10_gram1636_run8 : Option (Grid 11) := box17503_10_gram1636_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1636_run8_eq : (box17503_10_gram1636_run0.bind (run row17503Orientation.signs 8 0x209660949062605290819271648021506520519891a46084a943978193814381408195a891a851a890a850a886a795a37183)) = box17503_10_gram1636_run8 := by decide +kernel

private def box17503_10_gram1636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1636_run8.bind (run row17503Orientation.signs 8 0x209660949062605290819271648021506520519891a46084a9439781938143814081))).map Grid.toRows)
private def box17503_10_gram1636_run16 : Option (Grid 11) := box17503_10_gram1636_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1636_run16_eq : (box17503_10_gram1636_run8.bind (run row17503Orientation.signs 8 0x209660949062605290819271648021506520519891a46084a9439781938143814081)) = box17503_10_gram1636_run16 := by decide +kernel

private def box17503_10_gram1636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1636_run16.bind (run row17503Orientation.signs 8 0x209660949062605290819271648021506520))).map Grid.toRows)
private def box17503_10_gram1636_run24 : Option (Grid 11) := box17503_10_gram1636_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1636_run24_eq : (box17503_10_gram1636_run16.bind (run row17503Orientation.signs 8 0x209660949062605290819271648021506520)) = box17503_10_gram1636_run24 := by decide +kernel

private def box17503_10_gram1636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1636_run24.bind (run row17503Orientation.signs 1 0x2096))).map Grid.toRows)
private def box17503_10_gram1636_run32 : Option (Grid 11) := box17503_10_gram1636_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1636_run32_eq : (box17503_10_gram1636_run24.bind (run row17503Orientation.signs 1 0x2096)) = box17503_10_gram1636_run32 := by decide +kernel

private theorem box17503_10_gram1636_run : box17503_10_gram1634_right.bind (run row17503Orientation.signs 33 0x209660949062605290819271648021506520519891a46084a943978193814381408195a891a851a890a850a886a795a37183a94387a184a1a38193814381a0818031) = box17503_10_gram1636_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x209660949062605290819271648021506520519891a46084a943978193814381408195a891a851a890a850a886a795a37183a94387a184a1a38193814381a0818031 box17503_10_gram1636_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x209660949062605290819271648021506520519891a46084a943978193814381408195a891a851a890a850a886a795a37183 box17503_10_gram1636_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x209660949062605290819271648021506520519891a46084a9439781938143814081 box17503_10_gram1636_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x209660949062605290819271648021506520 box17503_10_gram1636_run24_eq (box17503_10_gram1636_run32_eq))))

def box17503_10_gram1636 : Tree 11 := .close 33 0x209660949062605290819271648021506520519891a46084a943978193814381408195a891a851a890a850a886a795a37183a94387a184a1a38193814381a0818031
private theorem box17503_10_gram1636_checked : box17503_10_gram1636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1634_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1636_run (by decide +kernel)

def box17503_10_gram1634 : Tree 11 := .split 11 0x53a891a46052a981903191a850a891a484a1a981a381 1 8 (113882409923818) box17503_10_gram1635 box17503_10_gram1636
private theorem box17503_10_gram1634_checked : box17503_10_gram1634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1633_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1634_run box17503_10_gram1634_left_eq box17503_10_gram1634_right_eq box17503_10_gram1635_checked box17503_10_gram1636_checked

private def box17503_10_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1633_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081))).map Grid.toRows)
private def box17503_10_gram1637_run0 : Option (Grid 11) := box17503_10_gram1637_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1637_run0_eq : (box17503_10_gram1633_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081)) = box17503_10_gram1637_run0 := by decide +kernel

private theorem box17503_10_gram1637_run : box17503_10_gram1633_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081) = box17503_10_gram1637_run0 :=
  box17503_10_gram1637_run0_eq

private def box17503_10_gram1637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1637_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1637_left : Option (Grid 11) := box17503_10_gram1637_leftRows.map Grid.ofRows
private theorem box17503_10_gram1637_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1637_run0 0 0 1 8 (113882409923818) false = box17503_10_gram1637_left := by decide +kernel

private def box17503_10_gram1637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1637_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1637_right : Option (Grid 11) := box17503_10_gram1637_rightRows.map Grid.ofRows
private theorem box17503_10_gram1637_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1637_run0 0 0 1 8 (113882409923818) true = box17503_10_gram1637_right := by decide +kernel

private def box17503_10_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1637_left.bind (run row17503Orientation.signs 8 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381908182a0a25053a851a850a891849084908384a1a981a3819381a08140818031))).map Grid.toRows)
private def box17503_10_gram1638_run0 : Option (Grid 11) := box17503_10_gram1638_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1638_run0_eq : (box17503_10_gram1637_left.bind (run row17503Orientation.signs 8 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381908182a0a25053a851a850a891849084908384a1a981a3819381a08140818031)) = box17503_10_gram1638_run0 := by decide +kernel

private def box17503_10_gram1638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1638_run0.bind (run row17503Orientation.signs 8 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381908182a0a25053a851a850a891849084))).map Grid.toRows)
private def box17503_10_gram1638_run8 : Option (Grid 11) := box17503_10_gram1638_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1638_run8_eq : (box17503_10_gram1638_run0.bind (run row17503Orientation.signs 8 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381908182a0a25053a851a850a891849084)) = box17503_10_gram1638_run8 := by decide +kernel

private def box17503_10_gram1638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1638_run8.bind (run row17503Orientation.signs 8 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381))).map Grid.toRows)
private def box17503_10_gram1638_run16 : Option (Grid 11) := box17503_10_gram1638_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1638_run16_eq : (box17503_10_gram1638_run8.bind (run row17503Orientation.signs 8 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381)) = box17503_10_gram1638_run16 := by decide +kernel

private def box17503_10_gram1638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1638_run16.bind (run row17503Orientation.signs 8 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a285))).map Grid.toRows)
private def box17503_10_gram1638_run24 : Option (Grid 11) := box17503_10_gram1638_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1638_run24_eq : (box17503_10_gram1638_run16.bind (run row17503Orientation.signs 8 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a285)) = box17503_10_gram1638_run24 := by decide +kernel

private def box17503_10_gram1638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1638_run24.bind (run row17503Orientation.signs 6 0x932191802130321032a921a9))).map Grid.toRows)
private def box17503_10_gram1638_run32 : Option (Grid 11) := box17503_10_gram1638_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1638_run32_eq : (box17503_10_gram1638_run24.bind (run row17503Orientation.signs 6 0x932191802130321032a921a9)) = box17503_10_gram1638_run32 := by decide +kernel

private theorem box17503_10_gram1638_run : box17503_10_gram1637_left.bind (run row17503Orientation.signs 38 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381908182a0a25053a851a850a891849084908384a1a981a3819381a08140818031) = box17503_10_gram1638_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381908182a0a25053a851a850a891849084908384a1a981a3819381a08140818031 box17503_10_gram1638_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381908182a0a25053a851a850a891849084 box17503_10_gram1638_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381 box17503_10_gram1638_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a285 box17503_10_gram1638_run24_eq (box17503_10_gram1638_run32_eq))))

def box17503_10_gram1638 : Tree 11 := .close 38 0x932191802130321032a921a9a28591a4905282a021a0a92093a8a2859285a94395439062605254a193814381908182a0a25053a851a850a891849084908384a1a981a3819381a08140818031
private theorem box17503_10_gram1638_checked : box17503_10_gram1638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1637_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1638_run (by decide +kernel)

private def box17503_10_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1637_right.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938143814081425182a06480a25053a891a851a850a886a791a487a184a1a981a381a08140818031))).map Grid.toRows)
private def box17503_10_gram1639_run0 : Option (Grid 11) := box17503_10_gram1639_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1639_run0_eq : (box17503_10_gram1637_right.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938143814081425182a06480a25053a891a851a850a886a791a487a184a1a981a381a08140818031)) = box17503_10_gram1639_run0 := by decide +kernel

private def box17503_10_gram1639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1639_run0.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938143814081425182a06480a25053a891a851a850a886a7))).map Grid.toRows)
private def box17503_10_gram1639_run8 : Option (Grid 11) := box17503_10_gram1639_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1639_run8_eq : (box17503_10_gram1639_run0.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a943938143814081425182a06480a25053a891a851a850a886a7)) = box17503_10_gram1639_run8 := by decide +kernel

private def box17503_10_gram1639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1639_run8.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a9439381438140814251))).map Grid.toRows)
private def box17503_10_gram1639_run16 : Option (Grid 11) := box17503_10_gram1639_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1639_run16_eq : (box17503_10_gram1639_run8.bind (run row17503Orientation.signs 8 0x50424296928595a354a3a9439381438140814251)) = box17503_10_gram1639_run16 := by decide +kernel

private def box17503_10_gram1639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1639_run16.bind (run row17503Orientation.signs 2 0x50424296))).map Grid.toRows)
private def box17503_10_gram1639_run24 : Option (Grid 11) := box17503_10_gram1639_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1639_run24_eq : (box17503_10_gram1639_run16.bind (run row17503Orientation.signs 2 0x50424296)) = box17503_10_gram1639_run24 := by decide +kernel

private theorem box17503_10_gram1639_run : box17503_10_gram1637_right.bind (run row17503Orientation.signs 26 0x50424296928595a354a3a943938143814081425182a06480a25053a891a851a850a886a791a487a184a1a981a381a08140818031) = box17503_10_gram1639_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x50424296928595a354a3a943938143814081425182a06480a25053a891a851a850a886a791a487a184a1a981a381a08140818031 box17503_10_gram1639_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x50424296928595a354a3a943938143814081425182a06480a25053a891a851a850a886a7 box17503_10_gram1639_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x50424296928595a354a3a9439381438140814251 box17503_10_gram1639_run16_eq (box17503_10_gram1639_run24_eq)))

def box17503_10_gram1639 : Tree 11 := .close 26 0x50424296928595a354a3a943938143814081425182a06480a25053a891a851a850a886a791a487a184a1a981a381a08140818031
private theorem box17503_10_gram1639_checked : box17503_10_gram1639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1637_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1639_run (by decide +kernel)

def box17503_10_gram1637 : Tree 11 := .split 4 0x605250a884a1a081 1 8 (113882409923818) box17503_10_gram1638 box17503_10_gram1639
private theorem box17503_10_gram1637_checked : box17503_10_gram1637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1633_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1637_run box17503_10_gram1637_left_eq box17503_10_gram1637_right_eq box17503_10_gram1638_checked box17503_10_gram1639_checked

def box17503_10_gram1633 : Tree 11 := .split 15 0x504354a191a451a454a19381438153a851a851a484a140a1a981a371a031 8 10 (-86218335450391) box17503_10_gram1634 box17503_10_gram1637
private theorem box17503_10_gram1633_checked : box17503_10_gram1633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1632_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1633_run box17503_10_gram1633_left_eq box17503_10_gram1633_right_eq box17503_10_gram1634_checked box17503_10_gram1637_checked

private def box17503_10_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1632_right.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a98193814381a371a27191a850a886a791a451a450a4718387a184a140a1a981a041a031))).map Grid.toRows)
private def box17503_10_gram1640_run0 : Option (Grid 11) := box17503_10_gram1640_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1640_run0_eq : (box17503_10_gram1632_right.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a98193814381a371a27191a850a886a791a451a450a4718387a184a140a1a981a041a031)) = box17503_10_gram1640_run0 := by decide +kernel

private def box17503_10_gram1640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1640_run0.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a98193814381a371a27191a850a886a791a451a4))).map Grid.toRows)
private def box17503_10_gram1640_run8 : Option (Grid 11) := box17503_10_gram1640_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1640_run8_eq : (box17503_10_gram1640_run0.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a98193814381a371a27191a850a886a791a451a4)) = box17503_10_gram1640_run8 := by decide +kernel

private def box17503_10_gram1640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1640_run8.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a9819381))).map Grid.toRows)
private def box17503_10_gram1640_run16 : Option (Grid 11) := box17503_10_gram1640_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1640_run16_eq : (box17503_10_gram1640_run8.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a9819381)) = box17503_10_gram1640_run16 := by decide +kernel

private def box17503_10_gram1640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1640_run16.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3))).map Grid.toRows)
private def box17503_10_gram1640_run24 : Option (Grid 11) := box17503_10_gram1640_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1640_run24_eq : (box17503_10_gram1640_run16.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3)) = box17503_10_gram1640_run24 := by decide +kernel

private def box17503_10_gram1640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1640_run24.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381))).map Grid.toRows)
private def box17503_10_gram1640_run32 : Option (Grid 11) := box17503_10_gram1640_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1640_run32_eq : (box17503_10_gram1640_run24.bind (run row17503Orientation.signs 8 0x813080a5a085504242a0429692a3a9439381)) = box17503_10_gram1640_run32 := by decide +kernel

private def box17503_10_gram1640_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1640_run32.bind (run row17503Orientation.signs 1 0x8130))).map Grid.toRows)
private def box17503_10_gram1640_run40 : Option (Grid 11) := box17503_10_gram1640_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1640_run40_eq : (box17503_10_gram1640_run32.bind (run row17503Orientation.signs 1 0x8130)) = box17503_10_gram1640_run40 := by decide +kernel

private theorem box17503_10_gram1640_run : box17503_10_gram1632_right.bind (run row17503Orientation.signs 41 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a98193814381a371a27191a850a886a791a451a450a4718387a184a140a1a981a041a031) = box17503_10_gram1640_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a98193814381a371a27191a850a886a791a451a450a4718387a184a140a1a981a041a031 box17503_10_gram1640_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a98193814381a371a27191a850a886a791a451a4 box17503_10_gram1640_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a9819381 box17503_10_gram1640_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3 box17503_10_gram1640_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x813080a5a085504242a0429692a3a9439381 box17503_10_gram1640_run32_eq (box17503_10_gram1640_run40_eq)))))

def box17503_10_gram1640 : Tree 11 := .close 41 0x813080a5a085504242a0429692a3a9439381a28591a4a943938182a0a28591a454a3a94382a0648053a8605254a1a98193814381a371a27191a850a886a791a451a450a4718387a184a140a1a981a041a031
private theorem box17503_10_gram1640_checked : box17503_10_gram1640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1632_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1640_run (by decide +kernel)

def box17503_10_gram1632 : Tree 11 := .split 1 0x8031 1 10 (186420925855643) box17503_10_gram1633 box17503_10_gram1640
private theorem box17503_10_gram1632_checked : box17503_10_gram1632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1631_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1632_run box17503_10_gram1632_left_eq box17503_10_gram1632_right_eq box17503_10_gram1633_checked box17503_10_gram1640_checked

private def box17503_10_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1631_right.bind (run row17503Orientation.signs 8 0x504354a354a14381a37153a891a851a851a490a4718387a184a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1641_run0 : Option (Grid 11) := box17503_10_gram1641_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1641_run0_eq : (box17503_10_gram1631_right.bind (run row17503Orientation.signs 8 0x504354a354a14381a37153a891a851a851a490a4718387a184a140a1a981a381a0818031)) = box17503_10_gram1641_run0 := by decide +kernel

private def box17503_10_gram1641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1641_run0.bind (run row17503Orientation.signs 8 0x504354a354a14381a37153a891a851a851a490a4))).map Grid.toRows)
private def box17503_10_gram1641_run8 : Option (Grid 11) := box17503_10_gram1641_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1641_run8_eq : (box17503_10_gram1641_run0.bind (run row17503Orientation.signs 8 0x504354a354a14381a37153a891a851a851a490a4)) = box17503_10_gram1641_run8 := by decide +kernel

private def box17503_10_gram1641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1641_run8.bind (run row17503Orientation.signs 2 0x504354a3))).map Grid.toRows)
private def box17503_10_gram1641_run16 : Option (Grid 11) := box17503_10_gram1641_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1641_run16_eq : (box17503_10_gram1641_run8.bind (run row17503Orientation.signs 2 0x504354a3)) = box17503_10_gram1641_run16 := by decide +kernel

private theorem box17503_10_gram1641_run : box17503_10_gram1631_right.bind (run row17503Orientation.signs 18 0x504354a354a14381a37153a891a851a851a490a4718387a184a140a1a981a381a0818031) = box17503_10_gram1641_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x504354a354a14381a37153a891a851a851a490a4718387a184a140a1a981a381a0818031 box17503_10_gram1641_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x504354a354a14381a37153a891a851a851a490a4 box17503_10_gram1641_run8_eq (box17503_10_gram1641_run16_eq))

private def box17503_10_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1641_run16 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1641_left : Option (Grid 11) := box17503_10_gram1641_leftRows.map Grid.ofRows
private theorem box17503_10_gram1641_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1641_run16 0 0 1 10 (186420925855643) false = box17503_10_gram1641_left := by decide +kernel

private def box17503_10_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1641_run16 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1641_right : Option (Grid 11) := box17503_10_gram1641_rightRows.map Grid.ofRows
private theorem box17503_10_gram1641_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1641_run16 0 0 1 10 (186420925855643) true = box17503_10_gram1641_right := by decide +kernel

private def box17503_10_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1641_left.bind (run row17503Orientation.signs 8 0x91a4a94393814381867191a46194a94384919381648091a495a384a3a94360529381438150a886a791a484a140a1a371a941a031))).map Grid.toRows)
private def box17503_10_gram1642_run0 : Option (Grid 11) := box17503_10_gram1642_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1642_run0_eq : (box17503_10_gram1641_left.bind (run row17503Orientation.signs 8 0x91a4a94393814381867191a46194a94384919381648091a495a384a3a94360529381438150a886a791a484a140a1a371a941a031)) = box17503_10_gram1642_run0 := by decide +kernel

private def box17503_10_gram1642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1642_run0.bind (run row17503Orientation.signs 8 0x91a4a94393814381867191a46194a94384919381648091a495a384a3a943605293814381))).map Grid.toRows)
private def box17503_10_gram1642_run8 : Option (Grid 11) := box17503_10_gram1642_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1642_run8_eq : (box17503_10_gram1642_run0.bind (run row17503Orientation.signs 8 0x91a4a94393814381867191a46194a94384919381648091a495a384a3a943605293814381)) = box17503_10_gram1642_run8 := by decide +kernel

private def box17503_10_gram1642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1642_run8.bind (run row17503Orientation.signs 8 0x91a4a94393814381867191a46194a94384919381))).map Grid.toRows)
private def box17503_10_gram1642_run16 : Option (Grid 11) := box17503_10_gram1642_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1642_run16_eq : (box17503_10_gram1642_run8.bind (run row17503Orientation.signs 8 0x91a4a94393814381867191a46194a94384919381)) = box17503_10_gram1642_run16 := by decide +kernel

private def box17503_10_gram1642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1642_run16.bind (run row17503Orientation.signs 2 0x91a4a943))).map Grid.toRows)
private def box17503_10_gram1642_run24 : Option (Grid 11) := box17503_10_gram1642_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1642_run24_eq : (box17503_10_gram1642_run16.bind (run row17503Orientation.signs 2 0x91a4a943)) = box17503_10_gram1642_run24 := by decide +kernel

private theorem box17503_10_gram1642_run : box17503_10_gram1641_left.bind (run row17503Orientation.signs 26 0x91a4a94393814381867191a46194a94384919381648091a495a384a3a94360529381438150a886a791a484a140a1a371a941a031) = box17503_10_gram1642_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91a4a94393814381867191a46194a94384919381648091a495a384a3a94360529381438150a886a791a484a140a1a371a941a031 box17503_10_gram1642_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91a4a94393814381867191a46194a94384919381648091a495a384a3a943605293814381 box17503_10_gram1642_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91a4a94393814381867191a46194a94384919381 box17503_10_gram1642_run16_eq (box17503_10_gram1642_run24_eq)))

private def box17503_10_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1642_run24 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1642_left : Option (Grid 11) := box17503_10_gram1642_leftRows.map Grid.ofRows
private theorem box17503_10_gram1642_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1642_run24 0 0 8 10 (-86218335450391) false = box17503_10_gram1642_left := by decide +kernel

private def box17503_10_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1642_run24 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1642_right : Option (Grid 11) := box17503_10_gram1642_rightRows.map Grid.ofRows
private theorem box17503_10_gram1642_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1642_run24 0 0 8 10 (-86218335450391) true = box17503_10_gram1642_right := by decide +kernel

private def box17503_10_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1642_left.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a886a791a451a46194608454a3718387a184a140a18491a981a081867164806120))).map Grid.toRows)
private def box17503_10_gram1643_run0 : Option (Grid 11) := box17503_10_gram1643_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1643_run0_eq : (box17503_10_gram1642_left.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a886a791a451a46194608454a3718387a184a140a18491a981a081867164806120)) = box17503_10_gram1643_run0 := by decide +kernel

private def box17503_10_gram1643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1643_run0.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a886a791a451a46194608454a3718387a1))).map Grid.toRows)
private def box17503_10_gram1643_run8 : Option (Grid 11) := box17503_10_gram1643_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1643_run8_eq : (box17503_10_gram1643_run0.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a886a791a451a46194608454a3718387a1)) = box17503_10_gram1643_run8 := by decide +kernel

private def box17503_10_gram1643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1643_run8.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a8))).map Grid.toRows)
private def box17503_10_gram1643_run16 : Option (Grid 11) := box17503_10_gram1643_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1643_run16_eq : (box17503_10_gram1643_run8.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a8)) = box17503_10_gram1643_run16 := by decide +kernel

private def box17503_10_gram1643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1643_run16.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a84296619460949062605290818671927142516480))).map Grid.toRows)
private def box17503_10_gram1643_run24 : Option (Grid 11) := box17503_10_gram1643_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1643_run24_eq : (box17503_10_gram1643_run16.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a84296619460949062605290818671927142516480)) = box17503_10_gram1643_run24 := by decide +kernel

private def box17503_10_gram1643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1643_run24.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a842966194))).map Grid.toRows)
private def box17503_10_gram1643_run32 : Option (Grid 11) := box17503_10_gram1643_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1643_run32_eq : (box17503_10_gram1643_run24.bind (run row17503Orientation.signs 8 0x905250429271976172616180613095a842966194)) = box17503_10_gram1643_run32 := by decide +kernel

private def box17503_10_gram1643_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1643_run32.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_10_gram1643_run40 : Option (Grid 11) := box17503_10_gram1643_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1643_run40_eq : (box17503_10_gram1643_run32.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_10_gram1643_run40 := by decide +kernel

private theorem box17503_10_gram1643_run : box17503_10_gram1642_left.bind (run row17503Orientation.signs 42 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a886a791a451a46194608454a3718387a184a140a18491a981a081867164806120) = box17503_10_gram1643_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a886a791a451a46194608454a3718387a184a140a18491a981a081867164806120 box17503_10_gram1643_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a886a791a451a46194608454a3718387a1 box17503_10_gram1643_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a8 box17503_10_gram1643_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x905250429271976172616180613095a84296619460949062605290818671927142516480 box17503_10_gram1643_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x905250429271976172616180613095a842966194 box17503_10_gram1643_run32_eq (box17503_10_gram1643_run40_eq)))))

def box17503_10_gram1643 : Tree 11 := .close 42 0x905250429271976172616180613095a842966194609490626052908186719271425164802150652097a891a861a851a890a850a886a791a451a46194608454a3718387a184a140a18491a981a081867164806120
private theorem box17503_10_gram1643_checked : box17503_10_gram1643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1642_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1643_run (by decide +kernel)

private def box17503_10_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1642_right.bind (run row17503Orientation.signs 8 0x91a4619484a3a9436052438186716480612053a891a850a884a3))).map Grid.toRows)
private def box17503_10_gram1644_run0 : Option (Grid 11) := box17503_10_gram1644_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1644_run0_eq : (box17503_10_gram1642_right.bind (run row17503Orientation.signs 8 0x91a4619484a3a9436052438186716480612053a891a850a884a3)) = box17503_10_gram1644_run0 := by decide +kernel

private def box17503_10_gram1644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1644_run0.bind (run row17503Orientation.signs 5 0x91a4619484a3a9436052))).map Grid.toRows)
private def box17503_10_gram1644_run8 : Option (Grid 11) := box17503_10_gram1644_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1644_run8_eq : (box17503_10_gram1644_run0.bind (run row17503Orientation.signs 5 0x91a4619484a3a9436052)) = box17503_10_gram1644_run8 := by decide +kernel

private theorem box17503_10_gram1644_run : box17503_10_gram1642_right.bind (run row17503Orientation.signs 13 0x91a4619484a3a9436052438186716480612053a891a850a884a3) = box17503_10_gram1644_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a4619484a3a9436052438186716480612053a891a850a884a3 box17503_10_gram1644_run0_eq (box17503_10_gram1644_run8_eq)

private def box17503_10_gram1644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1644_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1644_left : Option (Grid 11) := box17503_10_gram1644_leftRows.map Grid.ofRows
private theorem box17503_10_gram1644_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1644_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1644_left := by decide +kernel

private def box17503_10_gram1644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1644_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1644_right : Option (Grid 11) := box17503_10_gram1644_rightRows.map Grid.ofRows
private theorem box17503_10_gram1644_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1644_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1644_right := by decide +kernel

private def box17503_10_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1644_left.bind (run row17503Orientation.signs 8 0x5420509842964096609454a39062605243819081927164802150652095a851a890a850a891a451a4608454a3a94384a140a1978193814381a081867180316480))).map Grid.toRows)
private def box17503_10_gram1645_run0 : Option (Grid 11) := box17503_10_gram1645_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1645_run0_eq : (box17503_10_gram1644_left.bind (run row17503Orientation.signs 8 0x5420509842964096609454a39062605243819081927164802150652095a851a890a850a891a451a4608454a3a94384a140a1978193814381a081867180316480)) = box17503_10_gram1645_run0 := by decide +kernel

private def box17503_10_gram1645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1645_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609454a39062605243819081927164802150652095a851a890a850a891a451a4608454a3a94384a1))).map Grid.toRows)
private def box17503_10_gram1645_run8 : Option (Grid 11) := box17503_10_gram1645_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1645_run8_eq : (box17503_10_gram1645_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609454a39062605243819081927164802150652095a851a890a850a891a451a4608454a3a94384a1)) = box17503_10_gram1645_run8 := by decide +kernel

private def box17503_10_gram1645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1645_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609454a39062605243819081927164802150652095a851a8))).map Grid.toRows)
private def box17503_10_gram1645_run16 : Option (Grid 11) := box17503_10_gram1645_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1645_run16_eq : (box17503_10_gram1645_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609454a39062605243819081927164802150652095a851a8)) = box17503_10_gram1645_run16 := by decide +kernel

private def box17503_10_gram1645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1645_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609454a390626052))).map Grid.toRows)
private def box17503_10_gram1645_run24 : Option (Grid 11) := box17503_10_gram1645_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1645_run24_eq : (box17503_10_gram1645_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609454a390626052)) = box17503_10_gram1645_run24 := by decide +kernel

private theorem box17503_10_gram1645_run : box17503_10_gram1644_left.bind (run row17503Orientation.signs 32 0x5420509842964096609454a39062605243819081927164802150652095a851a890a850a891a451a4608454a3a94384a140a1978193814381a081867180316480) = box17503_10_gram1645_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x5420509842964096609454a39062605243819081927164802150652095a851a890a850a891a451a4608454a3a94384a140a1978193814381a081867180316480 box17503_10_gram1645_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x5420509842964096609454a39062605243819081927164802150652095a851a890a850a891a451a4608454a3a94384a1 box17503_10_gram1645_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x5420509842964096609454a39062605243819081927164802150652095a851a8 box17503_10_gram1645_run16_eq (box17503_10_gram1645_run24_eq)))

def box17503_10_gram1645 : Tree 11 := .close 32 0x5420509842964096609454a39062605243819081927164802150652095a851a890a850a891a451a4608454a3a94384a140a1978193814381a081867180316480
private theorem box17503_10_gram1645_checked : box17503_10_gram1645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1644_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1645_run (by decide +kernel)

private def box17503_10_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1644_right.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a890a850a851a4608487a184a140a1a08186718031))).map Grid.toRows)
private def box17503_10_gram1646_run0 : Option (Grid 11) := box17503_10_gram1646_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1646_run0_eq : (box17503_10_gram1644_right.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a890a850a851a4608487a184a140a1a08186718031)) = box17503_10_gram1646_run0 := by decide +kernel

private def box17503_10_gram1646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1646_run0.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a890a850a8))).map Grid.toRows)
private def box17503_10_gram1646_run8 : Option (Grid 11) := box17503_10_gram1646_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1646_run8_eq : (box17503_10_gram1646_run0.bind (run row17503Orientation.signs 8 0x906260529081927172512150652097a875a891a851a890a850a8)) = box17503_10_gram1646_run8 := by decide +kernel

private def box17503_10_gram1646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1646_run8.bind (run row17503Orientation.signs 5 0x90626052908192717251))).map Grid.toRows)
private def box17503_10_gram1646_run16 : Option (Grid 11) := box17503_10_gram1646_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1646_run16_eq : (box17503_10_gram1646_run8.bind (run row17503Orientation.signs 5 0x90626052908192717251)) = box17503_10_gram1646_run16 := by decide +kernel

private theorem box17503_10_gram1646_run : box17503_10_gram1644_right.bind (run row17503Orientation.signs 21 0x906260529081927172512150652097a875a891a851a890a850a851a4608487a184a140a1a08186718031) = box17503_10_gram1646_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x906260529081927172512150652097a875a891a851a890a850a851a4608487a184a140a1a08186718031 box17503_10_gram1646_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x906260529081927172512150652097a875a891a851a890a850a8 box17503_10_gram1646_run8_eq (box17503_10_gram1646_run16_eq))

def box17503_10_gram1646 : Tree 11 := .close 21 0x906260529081927172512150652097a875a891a851a890a850a851a4608487a184a140a1a08186718031
private theorem box17503_10_gram1646_checked : box17503_10_gram1646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1644_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1646_run (by decide +kernel)

def box17503_10_gram1644 : Tree 11 := .split 13 0x91a4619484a3a9436052438186716480612053a891a850a884a3 1 8 (138186364133098) box17503_10_gram1645 box17503_10_gram1646
private theorem box17503_10_gram1644_checked : box17503_10_gram1644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1642_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1644_run box17503_10_gram1644_left_eq box17503_10_gram1644_right_eq box17503_10_gram1645_checked box17503_10_gram1646_checked

def box17503_10_gram1642 : Tree 11 := .split 26 0x91a4a94393814381867191a46194a94384919381648091a495a384a3a94360529381438150a886a791a484a140a1a371a941a031 8 10 (-86218335450391) box17503_10_gram1643 box17503_10_gram1644
private theorem box17503_10_gram1642_checked : box17503_10_gram1642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1641_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1642_run box17503_10_gram1642_left_eq box17503_10_gram1642_right_eq box17503_10_gram1643_checked box17503_10_gram1644_checked

private def box17503_10_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1641_right.bind (run row17503Orientation.signs 8 0x54204296928595a354a3a9439381438184a082a06480a250a31053a891a850a886a791a487a184a140a1a0814251a941a031))).map Grid.toRows)
private def box17503_10_gram1647_run0 : Option (Grid 11) := box17503_10_gram1647_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1647_run0_eq : (box17503_10_gram1641_right.bind (run row17503Orientation.signs 8 0x54204296928595a354a3a9439381438184a082a06480a250a31053a891a850a886a791a487a184a140a1a0814251a941a031)) = box17503_10_gram1647_run0 := by decide +kernel

private def box17503_10_gram1647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1647_run0.bind (run row17503Orientation.signs 8 0x54204296928595a354a3a9439381438184a082a06480a250a31053a891a850a886a7))).map Grid.toRows)
private def box17503_10_gram1647_run8 : Option (Grid 11) := box17503_10_gram1647_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1647_run8_eq : (box17503_10_gram1647_run0.bind (run row17503Orientation.signs 8 0x54204296928595a354a3a9439381438184a082a06480a250a31053a891a850a886a7)) = box17503_10_gram1647_run8 := by decide +kernel

private def box17503_10_gram1647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1647_run8.bind (run row17503Orientation.signs 8 0x54204296928595a354a3a9439381438184a0))).map Grid.toRows)
private def box17503_10_gram1647_run16 : Option (Grid 11) := box17503_10_gram1647_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1647_run16_eq : (box17503_10_gram1647_run8.bind (run row17503Orientation.signs 8 0x54204296928595a354a3a9439381438184a0)) = box17503_10_gram1647_run16 := by decide +kernel

private def box17503_10_gram1647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1647_run16.bind (run row17503Orientation.signs 1 0x5420))).map Grid.toRows)
private def box17503_10_gram1647_run24 : Option (Grid 11) := box17503_10_gram1647_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1647_run24_eq : (box17503_10_gram1647_run16.bind (run row17503Orientation.signs 1 0x5420)) = box17503_10_gram1647_run24 := by decide +kernel

private theorem box17503_10_gram1647_run : box17503_10_gram1641_right.bind (run row17503Orientation.signs 25 0x54204296928595a354a3a9439381438184a082a06480a250a31053a891a850a886a791a487a184a140a1a0814251a941a031) = box17503_10_gram1647_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x54204296928595a354a3a9439381438184a082a06480a250a31053a891a850a886a791a487a184a140a1a0814251a941a031 box17503_10_gram1647_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x54204296928595a354a3a9439381438184a082a06480a250a31053a891a850a886a7 box17503_10_gram1647_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x54204296928595a354a3a9439381438184a0 box17503_10_gram1647_run16_eq (box17503_10_gram1647_run24_eq)))

def box17503_10_gram1647 : Tree 11 := .close 25 0x54204296928595a354a3a9439381438184a082a06480a250a31053a891a850a886a791a487a184a140a1a0814251a941a031
private theorem box17503_10_gram1647_checked : box17503_10_gram1647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1641_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1647_run (by decide +kernel)

def box17503_10_gram1641 : Tree 11 := .split 18 0x504354a354a14381a37153a891a851a851a490a4718387a184a140a1a981a381a0818031 1 10 (186420925855643) box17503_10_gram1642 box17503_10_gram1647
private theorem box17503_10_gram1641_checked : box17503_10_gram1641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1631_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1641_run box17503_10_gram1641_left_eq box17503_10_gram1641_right_eq box17503_10_gram1642_checked box17503_10_gram1647_checked

def box17503_10_gram1631 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1632 box17503_10_gram1641
theorem box17503_10_gram1631_checked : box17503_10_gram1631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1630_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1631_run box17503_10_gram1631_left_eq box17503_10_gram1631_right_eq box17503_10_gram1632_checked box17503_10_gram1641_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
