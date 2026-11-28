module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram1680_run : box17503_15_gram1679_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1679_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1679_left

private def box17503_15_gram1680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1679_left 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1680_left : Option (Grid 11) := box17503_15_gram1680_leftRows.map Grid.ofRows
private theorem box17503_15_gram1680_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1679_left 0 0 1 10 (115145091884018) false = box17503_15_gram1680_left := by decide +kernel

private def box17503_15_gram1680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1679_left 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1680_right : Option (Grid 11) := box17503_15_gram1680_rightRows.map Grid.ofRows
private theorem box17503_15_gram1680_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1679_left 0 0 1 10 (115145091884018) true = box17503_15_gram1680_right := by decide +kernel

private def box17503_15_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1680_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_15_gram1681_run0 : Option (Grid 11) := box17503_15_gram1681_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1681_run0_eq : (box17503_15_gram1680_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_15_gram1681_run0 := by decide +kernel

private theorem box17503_15_gram1681_run : box17503_15_gram1680_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_15_gram1681_run0 :=
  box17503_15_gram1681_run0_eq

private def box17503_15_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1681_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1681_left : Option (Grid 11) := box17503_15_gram1681_leftRows.map Grid.ofRows
private theorem box17503_15_gram1681_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1681_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram1681_left := by decide +kernel

private def box17503_15_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1681_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1681_right : Option (Grid 11) := box17503_15_gram1681_rightRows.map Grid.ofRows
private theorem box17503_15_gram1681_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1681_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram1681_right := by decide +kernel

private def box17503_15_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1681_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8))).map Grid.toRows)
private def box17503_15_gram1682_run0 : Option (Grid 11) := box17503_15_gram1682_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1682_run0_eq : (box17503_15_gram1681_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8)) = box17503_15_gram1682_run0 := by decide +kernel

private theorem box17503_15_gram1682_run : box17503_15_gram1681_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8) = box17503_15_gram1682_run0 :=
  box17503_15_gram1682_run0_eq

private def box17503_15_gram1682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1682_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1682_left : Option (Grid 11) := box17503_15_gram1682_leftRows.map Grid.ofRows
private theorem box17503_15_gram1682_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1682_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1682_left := by decide +kernel

private def box17503_15_gram1682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1682_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1682_right : Option (Grid 11) := box17503_15_gram1682_rightRows.map Grid.ofRows
private theorem box17503_15_gram1682_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1682_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1682_right := by decide +kernel

private def box17503_15_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1682_left.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a285918354a193814081903182a053a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram1683_run0 : Option (Grid 11) := box17503_15_gram1683_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1683_run0_eq : (box17503_15_gram1682_left.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a285918354a193814081903182a053a851a850a89184918387a184a1a3819381a0818031)) = box17503_15_gram1683_run0 := by decide +kernel

private def box17503_15_gram1683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1683_run0.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a285918354a193814081903182a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram1683_run8 : Option (Grid 11) := box17503_15_gram1683_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1683_run8_eq : (box17503_15_gram1683_run0.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a285918354a193814081903182a053a851a850a8)) = box17503_15_gram1683_run8 := by decide +kernel

private def box17503_15_gram1683_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1683_run8.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a2859183))).map Grid.toRows)
private def box17503_15_gram1683_run16 : Option (Grid 11) := box17503_15_gram1683_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1683_run16_eq : (box17503_15_gram1683_run8.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a2859183)) = box17503_15_gram1683_run16 := by decide +kernel

private def box17503_15_gram1683_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1683_run16.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381))).map Grid.toRows)
private def box17503_15_gram1683_run24 : Option (Grid 11) := box17503_15_gram1683_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1683_run24_eq : (box17503_15_gram1683_run16.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381)) = box17503_15_gram1683_run24 := by decide +kernel

private def box17503_15_gram1683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1683_run24.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a0))).map Grid.toRows)
private def box17503_15_gram1683_run32 : Option (Grid 11) := box17503_15_gram1683_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1683_run32_eq : (box17503_15_gram1683_run24.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a0)) = box17503_15_gram1683_run32 := by decide +kernel

private def box17503_15_gram1683_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1683_run32.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a2859084))).map Grid.toRows)
private def box17503_15_gram1683_run40 : Option (Grid 11) := box17503_15_gram1683_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1683_run40_eq : (box17503_15_gram1683_run32.bind (run row17503Orientation.signs 8 0x927697a192a19781a940a9209276a2859084)) = box17503_15_gram1683_run40 := by decide +kernel

private def box17503_15_gram1683_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1683_run40.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_15_gram1683_run48 : Option (Grid 11) := box17503_15_gram1683_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1683_run48_eq : (box17503_15_gram1683_run40.bind (run row17503Orientation.signs 1 0x9276)) = box17503_15_gram1683_run48 := by decide +kernel

private theorem box17503_15_gram1683_run : box17503_15_gram1682_left.bind (run row17503Orientation.signs 49 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a285918354a193814081903182a053a851a850a89184918387a184a1a3819381a0818031) = box17503_15_gram1683_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a285918354a193814081903182a053a851a850a89184918387a184a1a3819381a0818031 box17503_15_gram1683_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a285918354a193814081903182a053a851a850a8 box17503_15_gram1683_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a2859183 box17503_15_gram1683_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381 box17503_15_gram1683_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a0 box17503_15_gram1683_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a19781a940a9209276a2859084 box17503_15_gram1683_run40_eq (box17503_15_gram1683_run48_eq))))))

def box17503_15_gram1683 : Tree 11 := .close 49 0x927697a192a19781a940a9209276a285908491729762905292a172a1a981978182a021a07296a28592859183954397819381438182a0a285918484a082a0a285918354a193814081903182a053a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_15_gram1683_checked : box17503_15_gram1683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1682_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1683_run (by decide +kernel)

private def box17503_15_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1682_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093814381a2519031215053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram1684_run0 : Option (Grid 11) := box17503_15_gram1684_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1684_run0_eq : (box17503_15_gram1682_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093814381a2519031215053a891a851a850a8918484a1a3819381a0818031)) = box17503_15_gram1684_run0 := by decide +kernel

private def box17503_15_gram1684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1684_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093814381a2519031215053a891a8))).map Grid.toRows)
private def box17503_15_gram1684_run8 : Option (Grid 11) := box17503_15_gram1684_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1684_run8_eq : (box17503_15_gram1684_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093814381a2519031215053a891a8)) = box17503_15_gram1684_run8 := by decide +kernel

private def box17503_15_gram1684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1684_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_15_gram1684_run16 : Option (Grid 11) := box17503_15_gram1684_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1684_run16_eq : (box17503_15_gram1684_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_15_gram1684_run16 := by decide +kernel

private theorem box17503_15_gram1684_run : box17503_15_gram1682_right.bind (run row17503Orientation.signs 19 0xa28582a0a28582a093814381a2519031215053a891a851a850a8918484a1a3819381a0818031) = box17503_15_gram1684_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a093814381a2519031215053a891a851a850a8918484a1a3819381a0818031 box17503_15_gram1684_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a093814381a2519031215053a891a8 box17503_15_gram1684_run8_eq (box17503_15_gram1684_run16_eq))

private def box17503_15_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1684_run16 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1684_left : Option (Grid 11) := box17503_15_gram1684_leftRows.map Grid.ofRows
private theorem box17503_15_gram1684_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1684_run16 0 0 1 10 (109005771662428) false = box17503_15_gram1684_left := by decide +kernel

private def box17503_15_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1684_run16 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1684_right : Option (Grid 11) := box17503_15_gram1684_rightRows.map Grid.ofRows
private theorem box17503_15_gram1684_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1684_run16 0 0 1 10 (109005771662428) true = box17503_15_gram1684_right := by decide +kernel

private def box17503_15_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1684_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a051a8918475a184a1a081))).map Grid.toRows)
private def box17503_15_gram1685_run0 : Option (Grid 11) := box17503_15_gram1685_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1685_run0_eq : (box17503_15_gram1684_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a051a8918475a184a1a081)) = box17503_15_gram1685_run0 := by decide +kernel

private def box17503_15_gram1685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1685_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_15_gram1685_run8 : Option (Grid 11) := box17503_15_gram1685_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1685_run8_eq : (box17503_15_gram1685_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_15_gram1685_run8 := by decide +kernel

private theorem box17503_15_gram1685_run : box17503_15_gram1684_left.bind (run row17503Orientation.signs 11 0x927697a192a1a981725121a051a8918475a184a1a081) = box17503_15_gram1685_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a981725121a051a8918475a184a1a081 box17503_15_gram1685_run0_eq (box17503_15_gram1685_run8_eq)

def box17503_15_gram1685 : Tree 11 := .close 11 0x927697a192a1a981725121a051a8918475a184a1a081
private theorem box17503_15_gram1685_checked : box17503_15_gram1685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1684_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1685_run (by decide +kernel)

private def box17503_15_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1684_right.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0))).map Grid.toRows)
private def box17503_15_gram1686_run0 : Option (Grid 11) := box17503_15_gram1686_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1686_run0_eq : (box17503_15_gram1684_right.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0)) = box17503_15_gram1686_run0 := by decide +kernel

private def box17503_15_gram1686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1686_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905292a1a98182a021a091a850a8a285))).map Grid.toRows)
private def box17503_15_gram1686_run8 : Option (Grid 11) := box17503_15_gram1686_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1686_run8_eq : (box17503_15_gram1686_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905292a1a98182a021a091a850a8a285)) = box17503_15_gram1686_run8 := by decide +kernel

private def box17503_15_gram1686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1686_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285))).map Grid.toRows)
private def box17503_15_gram1686_run16 : Option (Grid 11) := box17503_15_gram1686_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1686_run16_eq : (box17503_15_gram1686_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285)) = box17503_15_gram1686_run16 := by decide +kernel

private def box17503_15_gram1686_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1686_run16.bind (run row17503Orientation.signs 4 0xa092905292a190a1))).map Grid.toRows)
private def box17503_15_gram1686_run24 : Option (Grid 11) := box17503_15_gram1686_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1686_run24_eq : (box17503_15_gram1686_run16.bind (run row17503Orientation.signs 4 0xa092905292a190a1)) = box17503_15_gram1686_run24 := by decide +kernel

private theorem box17503_15_gram1686_run : box17503_15_gram1684_right.bind (run row17503Orientation.signs 28 0xa092905292a190a150a1a04191a021a0a980a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0) = box17503_15_gram1686_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa092905292a190a150a1a04191a021a0a980a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0 box17503_15_gram1686_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa092905292a190a150a1a04191a021a0a980a9404098a285905292a1a98182a021a091a850a8a285 box17503_15_gram1686_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a190a150a1a04191a021a0a980a9404098a285 box17503_15_gram1686_run16_eq (box17503_15_gram1686_run24_eq)))

def box17503_15_gram1686 : Tree 11 := .close 28 0xa092905292a190a150a1a04191a021a0a980a9404098a285905292a1a98182a021a091a850a8a28591849084954384a154a140a1a08182a0
private theorem box17503_15_gram1686_checked : box17503_15_gram1686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1684_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1686_run (by decide +kernel)

def box17503_15_gram1684 : Tree 11 := .split 19 0xa28582a0a28582a093814381a2519031215053a891a851a850a8918484a1a3819381a0818031 1 10 (109005771662428) box17503_15_gram1685 box17503_15_gram1686
private theorem box17503_15_gram1684_checked : box17503_15_gram1684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1682_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1684_run box17503_15_gram1684_left_eq box17503_15_gram1684_right_eq box17503_15_gram1685_checked box17503_15_gram1686_checked

def box17503_15_gram1682 : Tree 11 := .split 4 0x87a575a1a25151a8 1 8 (165292165390749) box17503_15_gram1683 box17503_15_gram1684
private theorem box17503_15_gram1682_checked : box17503_15_gram1682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1681_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1682_run box17503_15_gram1682_left_eq box17503_15_gram1682_right_eq box17503_15_gram1683_checked box17503_15_gram1684_checked

private def box17503_15_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1681_right.bind (run row17503Orientation.signs 8 0x904140a187a575a1a25151a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram1687_run0 : Option (Grid 11) := box17503_15_gram1687_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1687_run0_eq : (box17503_15_gram1681_right.bind (run row17503Orientation.signs 8 0x904140a187a575a1a25151a8918484a1a081)) = box17503_15_gram1687_run0 := by decide +kernel

private def box17503_15_gram1687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1687_run0.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_15_gram1687_run8 : Option (Grid 11) := box17503_15_gram1687_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1687_run8_eq : (box17503_15_gram1687_run0.bind (run row17503Orientation.signs 1 0x9041)) = box17503_15_gram1687_run8 := by decide +kernel

private theorem box17503_15_gram1687_run : box17503_15_gram1681_right.bind (run row17503Orientation.signs 9 0x904140a187a575a1a25151a8918484a1a081) = box17503_15_gram1687_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x904140a187a575a1a25151a8918484a1a081 box17503_15_gram1687_run0_eq (box17503_15_gram1687_run8_eq)

private def box17503_15_gram1687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1687_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1687_left : Option (Grid 11) := box17503_15_gram1687_leftRows.map Grid.ofRows
private theorem box17503_15_gram1687_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1687_run8 0 0 1 8 (165292165390749) false = box17503_15_gram1687_left := by decide +kernel

private def box17503_15_gram1687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1687_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1687_right : Option (Grid 11) := box17503_15_gram1687_rightRows.map Grid.ofRows
private theorem box17503_15_gram1687_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1687_run8 0 0 1 8 (165292165390749) true = box17503_15_gram1687_right := by decide +kernel

private def box17503_15_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1687_left.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a154a1408184a082a075a853a851a870a8a08787a184a1a3819381a08140818031))).map Grid.toRows)
private def box17503_15_gram1688_run0 : Option (Grid 11) := box17503_15_gram1688_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1688_run0_eq : (box17503_15_gram1687_left.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a154a1408184a082a075a853a851a870a8a08787a184a1a3819381a08140818031)) = box17503_15_gram1688_run0 := by decide +kernel

private def box17503_15_gram1688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1688_run0.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a154a1408184a082a075a853a851a870a8))).map Grid.toRows)
private def box17503_15_gram1688_run8 : Option (Grid 11) := box17503_15_gram1688_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1688_run8_eq : (box17503_15_gram1688_run0.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a154a1408184a082a075a853a851a870a8)) = box17503_15_gram1688_run8 := by decide +kernel

private def box17503_15_gram1688_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1688_run8.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a1))).map Grid.toRows)
private def box17503_15_gram1688_run16 : Option (Grid 11) := box17503_15_gram1688_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1688_run16_eq : (box17503_15_gram1688_run8.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a1)) = box17503_15_gram1688_run16 := by decide +kernel

private def box17503_15_gram1688_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1688_run16.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a2859285728591839543a981978193814381))).map Grid.toRows)
private def box17503_15_gram1688_run24 : Option (Grid 11) := box17503_15_gram1688_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1688_run24_eq : (box17503_15_gram1688_run16.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a2859285728591839543a981978193814381)) = box17503_15_gram1688_run24 := by decide +kernel

private def box17503_15_gram1688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1688_run24.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a285))).map Grid.toRows)
private def box17503_15_gram1688_run32 : Option (Grid 11) := box17503_15_gram1688_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1688_run32_eq : (box17503_15_gram1688_run24.bind (run row17503Orientation.signs 8 0x439242a1938121a0324021a942989276a285)) = box17503_15_gram1688_run32 := by decide +kernel

private def box17503_15_gram1688_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1688_run32.bind (run row17503Orientation.signs 1 0x4392))).map Grid.toRows)
private def box17503_15_gram1688_run40 : Option (Grid 11) := box17503_15_gram1688_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1688_run40_eq : (box17503_15_gram1688_run32.bind (run row17503Orientation.signs 1 0x4392)) = box17503_15_gram1688_run40 := by decide +kernel

private theorem box17503_15_gram1688_run : box17503_15_gram1687_left.bind (run row17503Orientation.signs 41 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a154a1408184a082a075a853a851a870a8a08787a184a1a3819381a08140818031) = box17503_15_gram1688_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a154a1408184a082a075a853a851a870a8a08787a184a1a3819381a08140818031 box17503_15_gram1688_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a154a1408184a082a075a853a851a870a8 box17503_15_gram1688_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a1 box17503_15_gram1688_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x439242a1938121a0324021a942989276a2859285728591839543a981978193814381 box17503_15_gram1688_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x439242a1938121a0324021a942989276a285 box17503_15_gram1688_run32_eq (box17503_15_gram1688_run40_eq)))))

def box17503_15_gram1688 : Tree 11 := .close 41 0x439242a1938121a0324021a942989276a2859285728591839543a98197819381438184a082a042a0a087a2859184918375a154a1408184a082a075a853a851a870a8a08787a184a1a3819381a08140818031
private theorem box17503_15_gram1688_checked : box17503_15_gram1688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1687_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1688_run (by decide +kernel)

private def box17503_15_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1687_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a28582a0918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram1689_run0 : Option (Grid 11) := box17503_15_gram1689_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1689_run0_eq : (box17503_15_gram1687_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a28582a0918484a1a0818031)) = box17503_15_gram1689_run0 := by decide +kernel

private def box17503_15_gram1689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1689_run0.bind (run row17503Orientation.signs 6 0xa2859183938182a0a2859183))).map Grid.toRows)
private def box17503_15_gram1689_run8 : Option (Grid 11) := box17503_15_gram1689_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1689_run8_eq : (box17503_15_gram1689_run0.bind (run row17503Orientation.signs 6 0xa2859183938182a0a2859183)) = box17503_15_gram1689_run8 := by decide +kernel

private theorem box17503_15_gram1689_run : box17503_15_gram1687_right.bind (run row17503Orientation.signs 14 0xa2859183938182a0a2859183938182a0a28582a0918484a1a0818031) = box17503_15_gram1689_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa2859183938182a0a2859183938182a0a28582a0918484a1a0818031 box17503_15_gram1689_run0_eq (box17503_15_gram1689_run8_eq)

private def box17503_15_gram1689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1689_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1689_left : Option (Grid 11) := box17503_15_gram1689_leftRows.map Grid.ofRows
private theorem box17503_15_gram1689_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1689_run8 0 0 1 10 (109005771662428) false = box17503_15_gram1689_left := by decide +kernel

private def box17503_15_gram1689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1689_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1689_right : Option (Grid 11) := box17503_15_gram1689_rightRows.map Grid.ofRows
private theorem box17503_15_gram1689_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1689_run8 0 0 1 10 (109005771662428) true = box17503_15_gram1689_right := by decide +kernel

private def box17503_15_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1689_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725182a021a053a851a8918487a175a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram1690_run0 : Option (Grid 11) := box17503_15_gram1690_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1690_run0_eq : (box17503_15_gram1689_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725182a021a053a851a8918487a175a184a1a381a081)) = box17503_15_gram1690_run0 := by decide +kernel

private def box17503_15_gram1690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1690_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725182a021a0))).map Grid.toRows)
private def box17503_15_gram1690_run8 : Option (Grid 11) := box17503_15_gram1690_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1690_run8_eq : (box17503_15_gram1690_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981978193814381725182a021a0)) = box17503_15_gram1690_run8 := by decide +kernel

private def box17503_15_gram1690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1690_run8.bind (run row17503Orientation.signs 4 0x92769285954397a1))).map Grid.toRows)
private def box17503_15_gram1690_run16 : Option (Grid 11) := box17503_15_gram1690_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1690_run16_eq : (box17503_15_gram1690_run8.bind (run row17503Orientation.signs 4 0x92769285954397a1)) = box17503_15_gram1690_run16 := by decide +kernel

private theorem box17503_15_gram1690_run : box17503_15_gram1689_left.bind (run row17503Orientation.signs 20 0x92769285954397a154a1a981978193814381725182a021a053a851a8918487a175a184a1a381a081) = box17503_15_gram1690_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x92769285954397a154a1a981978193814381725182a021a053a851a8918487a175a184a1a381a081 box17503_15_gram1690_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x92769285954397a154a1a981978193814381725182a021a0 box17503_15_gram1690_run8_eq (box17503_15_gram1690_run16_eq))

def box17503_15_gram1690 : Tree 11 := .close 20 0x92769285954397a154a1a981978193814381725182a021a053a851a8918487a175a184a1a381a081
private theorem box17503_15_gram1690_checked : box17503_15_gram1690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1689_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1690_run (by decide +kernel)

private def box17503_15_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1689_right.bind (run row17503Orientation.signs 8 0x809490a240a1a041a94040989052a28592859084954354a193814381408182a053a851a850a8a285918484a1a981a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1691_run0 : Option (Grid 11) := box17503_15_gram1691_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1691_run0_eq : (box17503_15_gram1689_right.bind (run row17503Orientation.signs 8 0x809490a240a1a041a94040989052a28592859084954354a193814381408182a053a851a850a8a285918484a1a981a381a08182a0)) = box17503_15_gram1691_run0 := by decide +kernel

private def box17503_15_gram1691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1691_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a041a94040989052a28592859084954354a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_15_gram1691_run8 : Option (Grid 11) := box17503_15_gram1691_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1691_run8_eq : (box17503_15_gram1691_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a041a94040989052a28592859084954354a193814381408182a053a851a8)) = box17503_15_gram1691_run8 := by decide +kernel

private def box17503_15_gram1691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1691_run8.bind (run row17503Orientation.signs 8 0x809490a240a1a041a94040989052a28592859084))).map Grid.toRows)
private def box17503_15_gram1691_run16 : Option (Grid 11) := box17503_15_gram1691_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1691_run16_eq : (box17503_15_gram1691_run8.bind (run row17503Orientation.signs 8 0x809490a240a1a041a94040989052a28592859084)) = box17503_15_gram1691_run16 := by decide +kernel

private def box17503_15_gram1691_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1691_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_15_gram1691_run24 : Option (Grid 11) := box17503_15_gram1691_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1691_run24_eq : (box17503_15_gram1691_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_15_gram1691_run24 := by decide +kernel

private theorem box17503_15_gram1691_run : box17503_15_gram1689_right.bind (run row17503Orientation.signs 26 0x809490a240a1a041a94040989052a28592859084954354a193814381408182a053a851a850a8a285918484a1a981a381a08182a0) = box17503_15_gram1691_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a240a1a041a94040989052a28592859084954354a193814381408182a053a851a850a8a285918484a1a981a381a08182a0 box17503_15_gram1691_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a240a1a041a94040989052a28592859084954354a193814381408182a053a851a8 box17503_15_gram1691_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a240a1a041a94040989052a28592859084 box17503_15_gram1691_run16_eq (box17503_15_gram1691_run24_eq)))

def box17503_15_gram1691 : Tree 11 := .close 26 0x809490a240a1a041a94040989052a28592859084954354a193814381408182a053a851a850a8a285918484a1a981a381a08182a0
private theorem box17503_15_gram1691_checked : box17503_15_gram1691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1689_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1691_run (by decide +kernel)

def box17503_15_gram1689 : Tree 11 := .split 14 0xa2859183938182a0a2859183938182a0a28582a0918484a1a0818031 1 10 (109005771662428) box17503_15_gram1690 box17503_15_gram1691
private theorem box17503_15_gram1689_checked : box17503_15_gram1689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1687_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1689_run box17503_15_gram1689_left_eq box17503_15_gram1689_right_eq box17503_15_gram1690_checked box17503_15_gram1691_checked

def box17503_15_gram1687 : Tree 11 := .split 9 0x904140a187a575a1a25151a8918484a1a081 1 8 (165292165390749) box17503_15_gram1688 box17503_15_gram1689
private theorem box17503_15_gram1687_checked : box17503_15_gram1687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1681_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1687_run box17503_15_gram1687_left_eq box17503_15_gram1687_right_eq box17503_15_gram1688_checked box17503_15_gram1689_checked

def box17503_15_gram1681 : Tree 11 := .split 2 0xa083a381 8 10 (-66030530111298) box17503_15_gram1682 box17503_15_gram1687
private theorem box17503_15_gram1681_checked : box17503_15_gram1681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1680_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1681_run box17503_15_gram1681_left_eq box17503_15_gram1681_right_eq box17503_15_gram1682_checked box17503_15_gram1687_checked

private def box17503_15_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1680_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram1692_run0 : Option (Grid 11) := box17503_15_gram1692_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1692_run0_eq : (box17503_15_gram1680_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram1692_run0 := by decide +kernel

private theorem box17503_15_gram1692_run : box17503_15_gram1680_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_15_gram1692_run0 :=
  box17503_15_gram1692_run0_eq

private def box17503_15_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1692_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1692_left : Option (Grid 11) := box17503_15_gram1692_leftRows.map Grid.ofRows
private theorem box17503_15_gram1692_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1692_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram1692_left := by decide +kernel

private def box17503_15_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1692_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1692_right : Option (Grid 11) := box17503_15_gram1692_rightRows.map Grid.ofRows
private theorem box17503_15_gram1692_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1692_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram1692_right := by decide +kernel

private def box17503_15_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1692_left.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_15_gram1693_run0 : Option (Grid 11) := box17503_15_gram1693_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1693_run0_eq : (box17503_15_gram1692_left.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_15_gram1693_run0 := by decide +kernel

private theorem box17503_15_gram1693_run : box17503_15_gram1692_left.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_15_gram1693_run0 :=
  box17503_15_gram1693_run0_eq

private def box17503_15_gram1693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1693_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1693_left : Option (Grid 11) := box17503_15_gram1693_leftRows.map Grid.ofRows
private theorem box17503_15_gram1693_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1693_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1693_left := by decide +kernel

private def box17503_15_gram1693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1693_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1693_right : Option (Grid 11) := box17503_15_gram1693_rightRows.map Grid.ofRows
private theorem box17503_15_gram1693_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1693_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1693_right := by decide +kernel

private def box17503_15_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1693_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram1694_run0 : Option (Grid 11) := box17503_15_gram1694_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1694_run0_eq : (box17503_15_gram1693_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_15_gram1694_run0 := by decide +kernel

private def box17503_15_gram1694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1694_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_15_gram1694_run8 : Option (Grid 11) := box17503_15_gram1694_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1694_run8_eq : (box17503_15_gram1694_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a8)) = box17503_15_gram1694_run8 := by decide +kernel

private def box17503_15_gram1694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1694_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a28590849543))).map Grid.toRows)
private def box17503_15_gram1694_run16 : Option (Grid 11) := box17503_15_gram1694_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1694_run16_eq : (box17503_15_gram1694_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a28590849543)) = box17503_15_gram1694_run16 := by decide +kernel

private def box17503_15_gram1694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1694_run16.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a940a285905282a0))).map Grid.toRows)
private def box17503_15_gram1694_run24 : Option (Grid 11) := box17503_15_gram1694_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1694_run24_eq : (box17503_15_gram1694_run16.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a940a285905282a0)) = box17503_15_gram1694_run24 := by decide +kernel

private def box17503_15_gram1694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1694_run24.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_15_gram1694_run32 : Option (Grid 11) := box17503_15_gram1694_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1694_run32_eq : (box17503_15_gram1694_run24.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_15_gram1694_run32 := by decide +kernel

private theorem box17503_15_gram1694_run : box17503_15_gram1693_left.bind (run row17503Orientation.signs 34 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_15_gram1694_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_15_gram1694_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a8 box17503_15_gram1694_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a28590849543 box17503_15_gram1694_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890a2905292a121a0a940a285905282a0 box17503_15_gram1694_run24_eq (box17503_15_gram1694_run32_eq))))

def box17503_15_gram1694 : Tree 11 := .close 34 0x8410409890a2905292a121a0a940a285905282a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_15_gram1694_checked : box17503_15_gram1694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1693_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1694_run (by decide +kernel)

private def box17503_15_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1693_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859381438182a053a891a851a890a4918484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram1695_run0 : Option (Grid 11) := box17503_15_gram1695_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1695_run0_eq : (box17503_15_gram1693_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859381438182a053a891a851a890a4918484a140a1a981a381a0818031)) = box17503_15_gram1695_run0 := by decide +kernel

private def box17503_15_gram1695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1695_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859381438182a053a891a851a8))).map Grid.toRows)
private def box17503_15_gram1695_run8 : Option (Grid 11) := box17503_15_gram1695_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1695_run8_eq : (box17503_15_gram1695_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859381438182a053a891a851a8)) = box17503_15_gram1695_run8 := by decide +kernel

private def box17503_15_gram1695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1695_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram1695_run16 : Option (Grid 11) := box17503_15_gram1695_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1695_run16_eq : (box17503_15_gram1695_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_15_gram1695_run16 := by decide +kernel

private theorem box17503_15_gram1695_run : box17503_15_gram1693_right.bind (run row17503Orientation.signs 23 0xa28582a0a28582a0a28582a0a28582a0a2859381438182a053a891a851a890a4918484a140a1a981a381a0818031) = box17503_15_gram1695_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a0a28582a0a2859381438182a053a891a851a890a4918484a140a1a981a381a0818031 box17503_15_gram1695_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a2859381438182a053a891a851a8 box17503_15_gram1695_run8_eq (box17503_15_gram1695_run16_eq))

private def box17503_15_gram1695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1695_run16 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1695_left : Option (Grid 11) := box17503_15_gram1695_leftRows.map Grid.ofRows
private theorem box17503_15_gram1695_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1695_run16 0 0 1 10 (121284412105608) false = box17503_15_gram1695_left := by decide +kernel

private def box17503_15_gram1695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1695_run16 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1695_right : Option (Grid 11) := box17503_15_gram1695_rightRows.map Grid.ofRows
private theorem box17503_15_gram1695_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1695_run16 0 0 1 10 (121284412105608) true = box17503_15_gram1695_right := by decide +kernel

private def box17503_15_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1695_left.bind (run row17503Orientation.signs 8 0x4098809490a2a041a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081))).map Grid.toRows)
private def box17503_15_gram1696_run0 : Option (Grid 11) := box17503_15_gram1696_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1696_run0_eq : (box17503_15_gram1695_left.bind (run row17503Orientation.signs 8 0x4098809490a2a041a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081)) = box17503_15_gram1696_run0 := by decide +kernel

private def box17503_15_gram1696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1696_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a041a9404098a285905292a1a98182a021a0))).map Grid.toRows)
private def box17503_15_gram1696_run8 : Option (Grid 11) := box17503_15_gram1696_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1696_run8_eq : (box17503_15_gram1696_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a041a9404098a285905292a1a98182a021a0)) = box17503_15_gram1696_run8 := by decide +kernel

private def box17503_15_gram1696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1696_run8.bind (run row17503Orientation.signs 4 0x4098809490a2a041))).map Grid.toRows)
private def box17503_15_gram1696_run16 : Option (Grid 11) := box17503_15_gram1696_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1696_run16_eq : (box17503_15_gram1696_run8.bind (run row17503Orientation.signs 4 0x4098809490a2a041)) = box17503_15_gram1696_run16 := by decide +kernel

private theorem box17503_15_gram1696_run : box17503_15_gram1695_left.bind (run row17503Orientation.signs 20 0x4098809490a2a041a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081) = box17503_15_gram1696_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4098809490a2a041a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081 box17503_15_gram1696_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490a2a041a9404098a285905292a1a98182a021a0 box17503_15_gram1696_run8_eq (box17503_15_gram1696_run16_eq))

def box17503_15_gram1696 : Tree 11 := .close 20 0x4098809490a2a041a9404098a285905292a1a98182a021a050a891849084954384a154a140a1a081
private theorem box17503_15_gram1696_checked : box17503_15_gram1696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1695_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1696_run (by decide +kernel)

private def box17503_15_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1695_right.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285905292a182a021a091a850a891849084a943954384a154a140a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram1697_run0 : Option (Grid 11) := box17503_15_gram1697_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1697_run0_eq : (box17503_15_gram1695_right.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285905292a182a021a091a850a891849084a943954384a154a140a1a981a381a081)) = box17503_15_gram1697_run0 := by decide +kernel

private def box17503_15_gram1697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1697_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285905292a182a021a091a850a891849084))).map Grid.toRows)
private def box17503_15_gram1697_run8 : Option (Grid 11) := box17503_15_gram1697_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1697_run8_eq : (box17503_15_gram1697_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285905292a182a021a091a850a891849084)) = box17503_15_gram1697_run8 := by decide +kernel

private def box17503_15_gram1697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1697_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285))).map Grid.toRows)
private def box17503_15_gram1697_run16 : Option (Grid 11) := box17503_15_gram1697_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1697_run16_eq : (box17503_15_gram1697_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285)) = box17503_15_gram1697_run16 := by decide +kernel

private def box17503_15_gram1697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1697_run16.bind (run row17503Orientation.signs 7 0x90a290a1a941a041a98091809130))).map Grid.toRows)
private def box17503_15_gram1697_run24 : Option (Grid 11) := box17503_15_gram1697_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1697_run24_eq : (box17503_15_gram1697_run16.bind (run row17503Orientation.signs 7 0x90a290a1a941a041a98091809130)) = box17503_15_gram1697_run24 := by decide +kernel

private theorem box17503_15_gram1697_run : box17503_15_gram1695_right.bind (run row17503Orientation.signs 31 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285905292a182a021a091a850a891849084a943954384a154a140a1a981a381a081) = box17503_15_gram1697_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285905292a182a021a091a850a891849084a943954384a154a140a1a981a381a081 box17503_15_gram1697_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285905292a182a021a091a850a891849084 box17503_15_gram1697_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285 box17503_15_gram1697_run16_eq (box17503_15_gram1697_run24_eq)))

def box17503_15_gram1697 : Tree 11 := .close 31 0x90a290a1a941a041a9809180913093a8409890a2905292a1a9404098a285905292a182a021a091a850a891849084a943954384a154a140a1a981a381a081
private theorem box17503_15_gram1697_checked : box17503_15_gram1697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1695_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1697_run (by decide +kernel)

def box17503_15_gram1695 : Tree 11 := .split 23 0xa28582a0a28582a0a28582a0a28582a0a2859381438182a053a891a851a890a4918484a140a1a981a381a0818031 1 10 (121284412105608) box17503_15_gram1696 box17503_15_gram1697
private theorem box17503_15_gram1695_checked : box17503_15_gram1695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1693_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1695_run box17503_15_gram1695_left_eq box17503_15_gram1695_right_eq box17503_15_gram1696_checked box17503_15_gram1697_checked

def box17503_15_gram1693 : Tree 11 := .split 3 0xa25191a851a8 1 8 (165292165390749) box17503_15_gram1694 box17503_15_gram1695
private theorem box17503_15_gram1693_checked : box17503_15_gram1693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1692_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1693_run box17503_15_gram1693_left_eq box17503_15_gram1693_right_eq box17503_15_gram1694_checked box17503_15_gram1695_checked

private def box17503_15_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1692_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_15_gram1698_run0 : Option (Grid 11) := box17503_15_gram1698_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1698_run0_eq : (box17503_15_gram1692_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_15_gram1698_run0 := by decide +kernel

private theorem box17503_15_gram1698_run : box17503_15_gram1692_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_15_gram1698_run0 :=
  box17503_15_gram1698_run0_eq

private def box17503_15_gram1698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1698_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1698_left : Option (Grid 11) := box17503_15_gram1698_leftRows.map Grid.ofRows
private theorem box17503_15_gram1698_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1698_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1698_left := by decide +kernel

private def box17503_15_gram1698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1698_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1698_right : Option (Grid 11) := box17503_15_gram1698_rightRows.map Grid.ofRows
private theorem box17503_15_gram1698_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1698_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1698_right := by decide +kernel

private def box17503_15_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1698_left.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0a28582a0a285918354a1903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram1699_run0 : Option (Grid 11) := box17503_15_gram1699_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1699_run0_eq : (box17503_15_gram1698_left.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0a28582a0a285918354a1903182a053a851a850a8918484a1a3819381a0818031)) = box17503_15_gram1699_run0 := by decide +kernel

private def box17503_15_gram1699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1699_run0.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0a28582a0a285918354a1903182a053a8))).map Grid.toRows)
private def box17503_15_gram1699_run8 : Option (Grid 11) := box17503_15_gram1699_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1699_run8_eq : (box17503_15_gram1699_run0.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0a28582a0a285918354a1903182a053a8)) = box17503_15_gram1699_run8 := by decide +kernel

private def box17503_15_gram1699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1699_run8.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0))).map Grid.toRows)
private def box17503_15_gram1699_run16 : Option (Grid 11) := box17503_15_gram1699_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1699_run16_eq : (box17503_15_gram1699_run8.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0)) = box17503_15_gram1699_run16 := by decide +kernel

private def box17503_15_gram1699_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1699_run16.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a28591849084))).map Grid.toRows)
private def box17503_15_gram1699_run24 : Option (Grid 11) := box17503_15_gram1699_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1699_run24_eq : (box17503_15_gram1699_run16.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a28591849084)) = box17503_15_gram1699_run24 := by decide +kernel

private def box17503_15_gram1699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1699_run24.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a285928591839543))).map Grid.toRows)
private def box17503_15_gram1699_run32 : Option (Grid 11) := box17503_15_gram1699_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1699_run32_eq : (box17503_15_gram1699_run24.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a285928591839543)) = box17503_15_gram1699_run32 := by decide +kernel

private def box17503_15_gram1699_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1699_run32.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a9409543))).map Grid.toRows)
private def box17503_15_gram1699_run40 : Option (Grid 11) := box17503_15_gram1699_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1699_run40_eq : (box17503_15_gram1699_run32.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a9409543)) = box17503_15_gram1699_run40 := by decide +kernel

private def box17503_15_gram1699_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1699_run40.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a9409285))).map Grid.toRows)
private def box17503_15_gram1699_run48 : Option (Grid 11) := box17503_15_gram1699_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1699_run48_eq : (box17503_15_gram1699_run40.bind (run row17503Orientation.signs 8 0x4098905295a892a89543a980a94093a89052a9409285)) = box17503_15_gram1699_run48 := by decide +kernel

private def box17503_15_gram1699_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1699_run48.bind (run row17503Orientation.signs 3 0x4098905295a8))).map Grid.toRows)
private def box17503_15_gram1699_run56 : Option (Grid 11) := box17503_15_gram1699_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1699_run56_eq : (box17503_15_gram1699_run48.bind (run row17503Orientation.signs 3 0x4098905295a8)) = box17503_15_gram1699_run56 := by decide +kernel

private theorem box17503_15_gram1699_run : box17503_15_gram1698_left.bind (run row17503Orientation.signs 59 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0a28582a0a285918354a1903182a053a851a850a8918484a1a3819381a0818031) = box17503_15_gram1699_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0a28582a0a285918354a1903182a053a851a850a8918484a1a3819381a0818031 box17503_15_gram1699_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0a28582a0a285918354a1903182a053a8 box17503_15_gram1699_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0 box17503_15_gram1699_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a28591849084 box17503_15_gram1699_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a285928591839543 box17503_15_gram1699_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a9409543 box17503_15_gram1699_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x4098905295a892a89543a980a94093a89052a9409285 box17503_15_gram1699_run48_eq (box17503_15_gram1699_run56_eq)))))))

private def box17503_15_gram1699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1699_run56 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1699_left : Option (Grid 11) := box17503_15_gram1699_leftRows.map Grid.ofRows
private theorem box17503_15_gram1699_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1699_run56 0 0 1 10 (121284412105608) false = box17503_15_gram1699_left := by decide +kernel

private def box17503_15_gram1699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1699_run56 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1699_right : Option (Grid 11) := box17503_15_gram1699_rightRows.map Grid.ofRows
private theorem box17503_15_gram1699_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1699_run56 0 0 1 10 (121284412105608) true = box17503_15_gram1699_right := by decide +kernel

private def box17503_15_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1699_left.bind (run row17503Orientation.signs 8 0x908490a284a140a1a081a0418490a940))).map Grid.toRows)
private def box17503_15_gram1700_run0 : Option (Grid 11) := box17503_15_gram1700_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1700_run0_eq : (box17503_15_gram1699_left.bind (run row17503Orientation.signs 8 0x908490a284a140a1a081a0418490a940)) = box17503_15_gram1700_run0 := by decide +kernel

private theorem box17503_15_gram1700_run : box17503_15_gram1699_left.bind (run row17503Orientation.signs 8 0x908490a284a140a1a081a0418490a940) = box17503_15_gram1700_run0 :=
  box17503_15_gram1700_run0_eq

def box17503_15_gram1700 : Tree 11 := .close 8 0x908490a284a140a1a081a0418490a940
private theorem box17503_15_gram1700_checked : box17503_15_gram1700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1699_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1700_run (by decide +kernel)

private def box17503_15_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1699_right.bind (run row17503Orientation.signs 7 0x908490a284a140a1a0418490a940))).map Grid.toRows)
private def box17503_15_gram1701_run0 : Option (Grid 11) := box17503_15_gram1701_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1701_run0_eq : (box17503_15_gram1699_right.bind (run row17503Orientation.signs 7 0x908490a284a140a1a0418490a940)) = box17503_15_gram1701_run0 := by decide +kernel

private theorem box17503_15_gram1701_run : box17503_15_gram1699_right.bind (run row17503Orientation.signs 7 0x908490a284a140a1a0418490a940) = box17503_15_gram1701_run0 :=
  box17503_15_gram1701_run0_eq

def box17503_15_gram1701 : Tree 11 := .close 7 0x908490a284a140a1a0418490a940
private theorem box17503_15_gram1701_checked : box17503_15_gram1701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1699_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1701_run (by decide +kernel)

def box17503_15_gram1699 : Tree 11 := .split 59 0x4098905295a892a89543a980a94093a89052a94092859543905282a093a8a2859285a94095439052a981938182a0a28592859183954393814381408184a082a0a2859184908491839381408184a082a0a285408182a0a28582a0a285918354a1903182a053a851a850a8918484a1a3819381a0818031 1 10 (121284412105608) box17503_15_gram1700 box17503_15_gram1701
private theorem box17503_15_gram1699_checked : box17503_15_gram1699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1698_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1699_run box17503_15_gram1699_left_eq box17503_15_gram1699_right_eq box17503_15_gram1700_checked box17503_15_gram1701_checked

private def box17503_15_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1698_right.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a2859183938182a0a285903182a091a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_15_gram1702_run0 : Option (Grid 11) := box17503_15_gram1702_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1702_run0_eq : (box17503_15_gram1698_right.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a2859183938182a0a285903182a091a89384918484a14381a0818031)) = box17503_15_gram1702_run0 := by decide +kernel

private def box17503_15_gram1702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1702_run0.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a2859183938182a0a2859031))).map Grid.toRows)
private def box17503_15_gram1702_run8 : Option (Grid 11) := box17503_15_gram1702_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1702_run8_eq : (box17503_15_gram1702_run0.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a2859183938182a0a2859031)) = box17503_15_gram1702_run8 := by decide +kernel

private def box17503_15_gram1702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1702_run8.bind (run row17503Orientation.signs 4 0xa28582a0a2859183))).map Grid.toRows)
private def box17503_15_gram1702_run16 : Option (Grid 11) := box17503_15_gram1702_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1702_run16_eq : (box17503_15_gram1702_run8.bind (run row17503Orientation.signs 4 0xa28582a0a2859183)) = box17503_15_gram1702_run16 := by decide +kernel

private theorem box17503_15_gram1702_run : box17503_15_gram1698_right.bind (run row17503Orientation.signs 20 0xa28582a0a2859183938182a0a2859183938182a0a285903182a091a89384918484a14381a0818031) = box17503_15_gram1702_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a2859183938182a0a2859183938182a0a285903182a091a89384918484a14381a0818031 box17503_15_gram1702_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a2859183938182a0a2859183938182a0a2859031 box17503_15_gram1702_run8_eq (box17503_15_gram1702_run16_eq))

private def box17503_15_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1702_run16 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1702_left : Option (Grid 11) := box17503_15_gram1702_leftRows.map Grid.ofRows
private theorem box17503_15_gram1702_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1702_run16 0 0 1 10 (121284412105608) false = box17503_15_gram1702_left := by decide +kernel

private def box17503_15_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1702_run16 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1702_right : Option (Grid 11) := box17503_15_gram1702_rightRows.map Grid.ofRows
private theorem box17503_15_gram1702_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1702_run16 0 0 1 10 (121284412105608) true = box17503_15_gram1702_right := by decide +kernel

private def box17503_15_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1702_left.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1703_run0 : Option (Grid 11) := box17503_15_gram1703_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1703_run0_eq : (box17503_15_gram1702_left.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_15_gram1703_run0 := by decide +kernel

private def box17503_15_gram1703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1703_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a2859285954354a1a9819381438182a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram1703_run8 : Option (Grid 11) := box17503_15_gram1703_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1703_run8_eq : (box17503_15_gram1703_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a2859285954354a1a9819381438182a053a851a850a8)) = box17503_15_gram1703_run8 := by decide +kernel

private def box17503_15_gram1703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1703_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a28592859543))).map Grid.toRows)
private def box17503_15_gram1703_run16 : Option (Grid 11) := box17503_15_gram1703_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1703_run16_eq : (box17503_15_gram1703_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a28592859543)) = box17503_15_gram1703_run16 := by decide +kernel

private def box17503_15_gram1703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1703_run16.bind (run row17503Orientation.signs 5 0x908490a240a1a0418490))).map Grid.toRows)
private def box17503_15_gram1703_run24 : Option (Grid 11) := box17503_15_gram1703_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1703_run24_eq : (box17503_15_gram1703_run16.bind (run row17503Orientation.signs 5 0x908490a240a1a0418490)) = box17503_15_gram1703_run24 := by decide +kernel

private theorem box17503_15_gram1703_run : box17503_15_gram1702_left.bind (run row17503Orientation.signs 29 0x908490a240a1a0418490a9404098a285905282a0a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0) = box17503_15_gram1703_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x908490a240a1a0418490a9404098a285905282a0a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0 box17503_15_gram1703_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x908490a240a1a0418490a9404098a285905282a0a2859285954354a1a9819381438182a053a851a850a8 box17503_15_gram1703_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x908490a240a1a0418490a9404098a285905282a0a28592859543 box17503_15_gram1703_run16_eq (box17503_15_gram1703_run24_eq)))

def box17503_15_gram1703 : Tree 11 := .close 29 0x908490a240a1a0418490a9404098a285905282a0a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_15_gram1703_checked : box17503_15_gram1703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1702_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1703_run (by decide +kernel)

private def box17503_15_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1702_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1a9819381438182a053a891a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1704_run0 : Option (Grid 11) := box17503_15_gram1704_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1704_run0_eq : (box17503_15_gram1702_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1a9819381438182a053a891a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_15_gram1704_run0 := by decide +kernel

private def box17503_15_gram1704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1704_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1a9819381438182a053a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1704_run8 : Option (Grid 11) := box17503_15_gram1704_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1704_run8_eq : (box17503_15_gram1704_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1a9819381438182a053a891a851a850a8)) = box17503_15_gram1704_run8 := by decide +kernel

private def box17503_15_gram1704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1704_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1))).map Grid.toRows)
private def box17503_15_gram1704_run16 : Option (Grid 11) := box17503_15_gram1704_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1704_run16_eq : (box17503_15_gram1704_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1)) = box17503_15_gram1704_run16 := by decide +kernel

private def box17503_15_gram1704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1704_run16.bind (run row17503Orientation.signs 7 0x905292a190a150a1a04191a021a0))).map Grid.toRows)
private def box17503_15_gram1704_run24 : Option (Grid 11) := box17503_15_gram1704_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1704_run24_eq : (box17503_15_gram1704_run16.bind (run row17503Orientation.signs 7 0x905292a190a150a1a04191a021a0)) = box17503_15_gram1704_run24 := by decide +kernel

private theorem box17503_15_gram1704_run : box17503_15_gram1702_right.bind (run row17503Orientation.signs 31 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1a9819381438182a053a891a851a850a8a2859184908484a140a1a381a08182a0) = box17503_15_gram1704_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1a9819381438182a053a891a851a850a8a2859184908484a140a1a381a08182a0 box17503_15_gram1704_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1a9819381438182a053a891a851a850a8 box17503_15_gram1704_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1 box17503_15_gram1704_run16_eq (box17503_15_gram1704_run24_eq)))

def box17503_15_gram1704 : Tree 11 := .close 31 0x905292a190a150a1a04191a021a0a980a9404098a28590529285954354a1a9819381438182a053a891a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_15_gram1704_checked : box17503_15_gram1704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1702_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1704_run (by decide +kernel)

def box17503_15_gram1702 : Tree 11 := .split 20 0xa28582a0a2859183938182a0a2859183938182a0a285903182a091a89384918484a14381a0818031 1 10 (121284412105608) box17503_15_gram1703 box17503_15_gram1704
private theorem box17503_15_gram1702_checked : box17503_15_gram1702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1698_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1702_run box17503_15_gram1702_left_eq box17503_15_gram1702_right_eq box17503_15_gram1703_checked box17503_15_gram1704_checked

def box17503_15_gram1698 : Tree 11 := .split 2 0xa25151a8 1 8 (165292165390749) box17503_15_gram1699 box17503_15_gram1702
private theorem box17503_15_gram1698_checked : box17503_15_gram1698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1692_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1698_run box17503_15_gram1698_left_eq box17503_15_gram1698_right_eq box17503_15_gram1699_checked box17503_15_gram1702_checked

def box17503_15_gram1692 : Tree 11 := .split 1 0x51a4 8 10 (-66030530111298) box17503_15_gram1693 box17503_15_gram1698
private theorem box17503_15_gram1692_checked : box17503_15_gram1692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1680_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1692_run box17503_15_gram1692_left_eq box17503_15_gram1692_right_eq box17503_15_gram1693_checked box17503_15_gram1698_checked

def box17503_15_gram1680 : Tree 11 := .split 0 0x0 1 10 (115145091884018) box17503_15_gram1681 box17503_15_gram1692
theorem box17503_15_gram1680_checked : box17503_15_gram1680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1679_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1680_run box17503_15_gram1680_left_eq box17503_15_gram1680_right_eq box17503_15_gram1681_checked box17503_15_gram1692_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
