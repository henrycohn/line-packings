module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram1658_run : box17503_9_gram1657_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1657_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1657_left

private def box17503_9_gram1658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1657_left 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram1658_left : Option (Grid 11) := box17503_9_gram1658_leftRows.map Grid.ofRows
private theorem box17503_9_gram1658_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1657_left 0 0 1 8 (174126806918569) false = box17503_9_gram1658_left := by decide +kernel

private def box17503_9_gram1658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1657_left 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram1658_right : Option (Grid 11) := box17503_9_gram1658_rightRows.map Grid.ofRows
private theorem box17503_9_gram1658_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1657_left 0 0 1 8 (174126806918569) true = box17503_9_gram1658_right := by decide +kernel

private def box17503_9_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1658_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8))).map Grid.toRows)
private def box17503_9_gram1659_run0 : Option (Grid 11) := box17503_9_gram1659_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1659_run0_eq : (box17503_9_gram1658_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8)) = box17503_9_gram1659_run0 := by decide +kernel

private theorem box17503_9_gram1659_run : box17503_9_gram1658_left.bind (run row17503Orientation.signs 4 0x51a454a151a451a8) = box17503_9_gram1659_run0 :=
  box17503_9_gram1659_run0_eq

private def box17503_9_gram1659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1659_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1659_left : Option (Grid 11) := box17503_9_gram1659_leftRows.map Grid.ofRows
private theorem box17503_9_gram1659_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1659_run0 0 0 1 10 (160793880264098) false = box17503_9_gram1659_left := by decide +kernel

private def box17503_9_gram1659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1659_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1659_right : Option (Grid 11) := box17503_9_gram1659_rightRows.map Grid.ofRows
private theorem box17503_9_gram1659_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1659_run0 0 0 1 10 (160793880264098) true = box17503_9_gram1659_right := by decide +kernel

private def box17503_9_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1659_left.bind (run row17503Orientation.signs 3 0x9031938191a4))).map Grid.toRows)
private def box17503_9_gram1660_run0 : Option (Grid 11) := box17503_9_gram1660_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1660_run0_eq : (box17503_9_gram1659_left.bind (run row17503Orientation.signs 3 0x9031938191a4)) = box17503_9_gram1660_run0 := by decide +kernel

private theorem box17503_9_gram1660_run : box17503_9_gram1659_left.bind (run row17503Orientation.signs 3 0x9031938191a4) = box17503_9_gram1660_run0 :=
  box17503_9_gram1660_run0_eq

private def box17503_9_gram1660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1660_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1660_left : Option (Grid 11) := box17503_9_gram1660_leftRows.map Grid.ofRows
private theorem box17503_9_gram1660_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1660_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1660_left := by decide +kernel

private def box17503_9_gram1660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1660_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1660_right : Option (Grid 11) := box17503_9_gram1660_rightRows.map Grid.ofRows
private theorem box17503_9_gram1660_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1660_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1660_right := by decide +kernel

private def box17503_9_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1660_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_9_gram1661_run0 : Option (Grid 11) := box17503_9_gram1661_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1661_run0_eq : (box17503_9_gram1660_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_9_gram1661_run0 := by decide +kernel

private theorem box17503_9_gram1661_run : box17503_9_gram1660_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_9_gram1661_run0 :=
  box17503_9_gram1661_run0_eq

private def box17503_9_gram1661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1661_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1661_left : Option (Grid 11) := box17503_9_gram1661_leftRows.map Grid.ofRows
private theorem box17503_9_gram1661_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1661_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1661_left := by decide +kernel

private def box17503_9_gram1661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1661_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1661_right : Option (Grid 11) := box17503_9_gram1661_rightRows.map Grid.ofRows
private theorem box17503_9_gram1661_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1661_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1661_right := by decide +kernel

private def box17503_9_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1661_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a28554a1a981438182a053a851a850a8918484a1a381a08140818031))).map Grid.toRows)
private def box17503_9_gram1662_run0 : Option (Grid 11) := box17503_9_gram1662_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1662_run0_eq : (box17503_9_gram1661_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a28554a1a981438182a053a851a850a8918484a1a381a08140818031)) = box17503_9_gram1662_run0 := by decide +kernel

private def box17503_9_gram1662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1662_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a28554a1a981438182a053a8))).map Grid.toRows)
private def box17503_9_gram1662_run8 : Option (Grid 11) := box17503_9_gram1662_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1662_run8_eq : (box17503_9_gram1662_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a28554a1a981438182a053a8)) = box17503_9_gram1662_run8 := by decide +kernel

private def box17503_9_gram1662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1662_run8.bind (run row17503Orientation.signs 5 0x84104098905292859543))).map Grid.toRows)
private def box17503_9_gram1662_run16 : Option (Grid 11) := box17503_9_gram1662_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1662_run16_eq : (box17503_9_gram1662_run8.bind (run row17503Orientation.signs 5 0x84104098905292859543)) = box17503_9_gram1662_run16 := by decide +kernel

private theorem box17503_9_gram1662_run : box17503_9_gram1661_left.bind (run row17503Orientation.signs 21 0x8410409890529285954382a093a8a28554a1a981438182a053a851a850a8918484a1a381a08140818031) = box17503_9_gram1662_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8410409890529285954382a093a8a28554a1a981438182a053a851a850a8918484a1a381a08140818031 box17503_9_gram1662_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8410409890529285954382a093a8a28554a1a981438182a053a8 box17503_9_gram1662_run8_eq (box17503_9_gram1662_run16_eq))

def box17503_9_gram1662 : Tree 11 := .close 21 0x8410409890529285954382a093a8a28554a1a981438182a053a851a850a8918484a1a381a08140818031
private theorem box17503_9_gram1662_checked : box17503_9_gram1662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1661_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1662_run (by decide +kernel)

private def box17503_9_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1661_right.bind (run row17503Orientation.signs 8 0x809440939052928582a095a890a8a285a943954382a093a8a285a94354a193814381a94182a053a891a851a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1663_run0 : Option (Grid 11) := box17503_9_gram1663_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1663_run0_eq : (box17503_9_gram1661_right.bind (run row17503Orientation.signs 8 0x809440939052928582a095a890a8a285a943954382a093a8a285a94354a193814381a94182a053a891a851a850a884a140a1a381a0818031)) = box17503_9_gram1663_run0 := by decide +kernel

private def box17503_9_gram1663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1663_run0.bind (run row17503Orientation.signs 8 0x809440939052928582a095a890a8a285a943954382a093a8a285a94354a193814381a94182a053a8))).map Grid.toRows)
private def box17503_9_gram1663_run8 : Option (Grid 11) := box17503_9_gram1663_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1663_run8_eq : (box17503_9_gram1663_run0.bind (run row17503Orientation.signs 8 0x809440939052928582a095a890a8a285a943954382a093a8a285a94354a193814381a94182a053a8)) = box17503_9_gram1663_run8 := by decide +kernel

private def box17503_9_gram1663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1663_run8.bind (run row17503Orientation.signs 8 0x809440939052928582a095a890a8a285a943954382a093a8))).map Grid.toRows)
private def box17503_9_gram1663_run16 : Option (Grid 11) := box17503_9_gram1663_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1663_run16_eq : (box17503_9_gram1663_run8.bind (run row17503Orientation.signs 8 0x809440939052928582a095a890a8a285a943954382a093a8)) = box17503_9_gram1663_run16 := by decide +kernel

private def box17503_9_gram1663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1663_run16.bind (run row17503Orientation.signs 4 0x8094409390529285))).map Grid.toRows)
private def box17503_9_gram1663_run24 : Option (Grid 11) := box17503_9_gram1663_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1663_run24_eq : (box17503_9_gram1663_run16.bind (run row17503Orientation.signs 4 0x8094409390529285)) = box17503_9_gram1663_run24 := by decide +kernel

private theorem box17503_9_gram1663_run : box17503_9_gram1661_right.bind (run row17503Orientation.signs 28 0x809440939052928582a095a890a8a285a943954382a093a8a285a94354a193814381a94182a053a891a851a850a884a140a1a381a0818031) = box17503_9_gram1663_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809440939052928582a095a890a8a285a943954382a093a8a285a94354a193814381a94182a053a891a851a850a884a140a1a381a0818031 box17503_9_gram1663_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809440939052928582a095a890a8a285a943954382a093a8a285a94354a193814381a94182a053a8 box17503_9_gram1663_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809440939052928582a095a890a8a285a943954382a093a8 box17503_9_gram1663_run16_eq (box17503_9_gram1663_run24_eq)))

def box17503_9_gram1663 : Tree 11 := .close 28 0x809440939052928582a095a890a8a285a943954382a093a8a285a94354a193814381a94182a053a891a851a850a884a140a1a381a0818031
private theorem box17503_9_gram1663_checked : box17503_9_gram1663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1661_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1663_run (by decide +kernel)

def box17503_9_gram1661 : Tree 11 := .split 2 0xa25151a8 1 8 (161932018082701) box17503_9_gram1662 box17503_9_gram1663
private theorem box17503_9_gram1661_checked : box17503_9_gram1661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1660_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1661_run box17503_9_gram1661_left_eq box17503_9_gram1661_right_eq box17503_9_gram1662_checked box17503_9_gram1663_checked

private def box17503_9_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1660_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_9_gram1664_run0 : Option (Grid 11) := box17503_9_gram1664_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1664_run0_eq : (box17503_9_gram1660_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_9_gram1664_run0 := by decide +kernel

private theorem box17503_9_gram1664_run : box17503_9_gram1660_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_9_gram1664_run0 :=
  box17503_9_gram1664_run0_eq

private def box17503_9_gram1664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1664_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1664_left : Option (Grid 11) := box17503_9_gram1664_leftRows.map Grid.ofRows
private theorem box17503_9_gram1664_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1664_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1664_left := by decide +kernel

private def box17503_9_gram1664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1664_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1664_right : Option (Grid 11) := box17503_9_gram1664_rightRows.map Grid.ofRows
private theorem box17503_9_gram1664_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1664_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1664_right := by decide +kernel

private def box17503_9_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1664_left.bind (run row17503Orientation.signs 8 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1665_run0 : Option (Grid 11) := box17503_9_gram1665_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1665_run0_eq : (box17503_9_gram1664_left.bind (run row17503Orientation.signs 8 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_9_gram1665_run0 := by decide +kernel

private def box17503_9_gram1665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1665_run0.bind (run row17503Orientation.signs 8 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a093a8a28554a14381a94182a053a851a8))).map Grid.toRows)
private def box17503_9_gram1665_run8 : Option (Grid 11) := box17503_9_gram1665_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1665_run8_eq : (box17503_9_gram1665_run0.bind (run row17503Orientation.signs 8 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a093a8a28554a14381a94182a053a851a8)) = box17503_9_gram1665_run8 := by decide +kernel

private def box17503_9_gram1665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1665_run8.bind (run row17503Orientation.signs 8 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a0))).map Grid.toRows)
private def box17503_9_gram1665_run16 : Option (Grid 11) := box17503_9_gram1665_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1665_run16_eq : (box17503_9_gram1665_run8.bind (run row17503Orientation.signs 8 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a0)) = box17503_9_gram1665_run16 := by decide +kernel

private def box17503_9_gram1665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1665_run16.bind (run row17503Orientation.signs 7 0x8094905240a1a04192a84098a285))).map Grid.toRows)
private def box17503_9_gram1665_run24 : Option (Grid 11) := box17503_9_gram1665_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1665_run24_eq : (box17503_9_gram1665_run16.bind (run row17503Orientation.signs 7 0x8094905240a1a04192a84098a285)) = box17503_9_gram1665_run24 := by decide +kernel

private theorem box17503_9_gram1665_run : box17503_9_gram1664_left.bind (run row17503Orientation.signs 31 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_9_gram1665_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a1a3819381a0818031 box17503_9_gram1665_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a093a8a28554a14381a94182a053a851a8 box17503_9_gram1665_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a0 box17503_9_gram1665_run16_eq (box17503_9_gram1665_run24_eq)))

def box17503_9_gram1665 : Tree 11 := .close 31 0x8094905240a1a04192a84098a285905282a092a8a2859285a943954382a093a8a28554a14381a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_9_gram1665_checked : box17503_9_gram1665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1664_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1665_run (by decide +kernel)

private def box17503_9_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1664_right.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a1a381a08150818031))).map Grid.toRows)
private def box17503_9_gram1666_run0 : Option (Grid 11) := box17503_9_gram1666_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1666_run0_eq : (box17503_9_gram1664_right.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a1a381a08150818031)) = box17503_9_gram1666_run0 := by decide +kernel

private def box17503_9_gram1666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1666_run0.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285a94354a193814381a94182a053a851a8))).map Grid.toRows)
private def box17503_9_gram1666_run8 : Option (Grid 11) := box17503_9_gram1666_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1666_run8_eq : (box17503_9_gram1666_run0.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285a94354a193814381a94182a053a851a8)) = box17503_9_gram1666_run8 := by decide +kernel

private def box17503_9_gram1666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1666_run8.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285))).map Grid.toRows)
private def box17503_9_gram1666_run16 : Option (Grid 11) := box17503_9_gram1666_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1666_run16_eq : (box17503_9_gram1666_run8.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285)) = box17503_9_gram1666_run16 := by decide +kernel

private def box17503_9_gram1666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1666_run16.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a285))).map Grid.toRows)
private def box17503_9_gram1666_run24 : Option (Grid 11) := box17503_9_gram1666_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1666_run24_eq : (box17503_9_gram1666_run16.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a285)) = box17503_9_gram1666_run24 := by decide +kernel

private def box17503_9_gram1666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1666_run24.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098))).map Grid.toRows)
private def box17503_9_gram1666_run32 : Option (Grid 11) := box17503_9_gram1666_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1666_run32_eq : (box17503_9_gram1666_run24.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a941a041a980918091304098)) = box17503_9_gram1666_run32 := by decide +kernel

private def box17503_9_gram1666_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1666_run32.bind (run row17503Orientation.signs 2 0x90a29052))).map Grid.toRows)
private def box17503_9_gram1666_run40 : Option (Grid 11) := box17503_9_gram1666_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1666_run40_eq : (box17503_9_gram1666_run32.bind (run row17503Orientation.signs 2 0x90a29052)) = box17503_9_gram1666_run40 := by decide +kernel

private theorem box17503_9_gram1666_run : box17503_9_gram1664_right.bind (run row17503Orientation.signs 42 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a1a381a08150818031) = box17503_9_gram1666_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a1a381a08150818031 box17503_9_gram1666_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285a94354a193814381a94182a053a851a8 box17503_9_gram1666_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285 box17503_9_gram1666_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a285 box17503_9_gram1666_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2905290a150a1a941a041a980918091304098 box17503_9_gram1666_run32_eq (box17503_9_gram1666_run40_eq)))))

def box17503_9_gram1666 : Tree 11 := .close 42 0x90a2905290a150a1a941a041a980918091304098a285905282a092a8a285928582a0a28582a090a8a285a943954382a093a8a285a94354a193814381a94182a053a851a850a89184918384a1a381a08150818031
private theorem box17503_9_gram1666_checked : box17503_9_gram1666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1664_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1666_run (by decide +kernel)

def box17503_9_gram1664 : Tree 11 := .split 2 0xa25151a8 1 8 (161932018082701) box17503_9_gram1665 box17503_9_gram1666
private theorem box17503_9_gram1664_checked : box17503_9_gram1664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1660_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1664_run box17503_9_gram1664_left_eq box17503_9_gram1664_right_eq box17503_9_gram1665_checked box17503_9_gram1666_checked

def box17503_9_gram1660 : Tree 11 := .split 3 0x9031938191a4 8 10 (-35052199176745) box17503_9_gram1661 box17503_9_gram1664
private theorem box17503_9_gram1660_checked : box17503_9_gram1660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1659_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1660_run box17503_9_gram1660_left_eq box17503_9_gram1660_right_eq box17503_9_gram1661_checked box17503_9_gram1664_checked

private def box17503_9_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1659_right.bind (run row17503Orientation.signs 4 0x84a591a454a19381))).map Grid.toRows)
private def box17503_9_gram1667_run0 : Option (Grid 11) := box17503_9_gram1667_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1667_run0_eq : (box17503_9_gram1659_right.bind (run row17503Orientation.signs 4 0x84a591a454a19381)) = box17503_9_gram1667_run0 := by decide +kernel

private theorem box17503_9_gram1667_run : box17503_9_gram1659_right.bind (run row17503Orientation.signs 4 0x84a591a454a19381) = box17503_9_gram1667_run0 :=
  box17503_9_gram1667_run0_eq

private def box17503_9_gram1667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1667_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1667_left : Option (Grid 11) := box17503_9_gram1667_leftRows.map Grid.ofRows
private theorem box17503_9_gram1667_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1667_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1667_left := by decide +kernel

private def box17503_9_gram1667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1667_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1667_right : Option (Grid 11) := box17503_9_gram1667_rightRows.map Grid.ofRows
private theorem box17503_9_gram1667_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1667_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1667_right := by decide +kernel

private def box17503_9_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1667_left.bind (run row17503Orientation.signs 8 0xa251903191a451a454a151a4a94191a851a8))).map Grid.toRows)
private def box17503_9_gram1668_run0 : Option (Grid 11) := box17503_9_gram1668_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1668_run0_eq : (box17503_9_gram1667_left.bind (run row17503Orientation.signs 8 0xa251903191a451a454a151a4a94191a851a8)) = box17503_9_gram1668_run0 := by decide +kernel

private def box17503_9_gram1668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1668_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_9_gram1668_run8 : Option (Grid 11) := box17503_9_gram1668_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1668_run8_eq : (box17503_9_gram1668_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_9_gram1668_run8 := by decide +kernel

private theorem box17503_9_gram1668_run : box17503_9_gram1667_left.bind (run row17503Orientation.signs 9 0xa251903191a451a454a151a4a94191a851a8) = box17503_9_gram1668_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa251903191a451a454a151a4a94191a851a8 box17503_9_gram1668_run0_eq (box17503_9_gram1668_run8_eq)

private def box17503_9_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1668_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1668_left : Option (Grid 11) := box17503_9_gram1668_leftRows.map Grid.ofRows
private theorem box17503_9_gram1668_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1668_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1668_left := by decide +kernel

private def box17503_9_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1668_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1668_right : Option (Grid 11) := box17503_9_gram1668_rightRows.map Grid.ofRows
private theorem box17503_9_gram1668_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1668_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1668_right := by decide +kernel

private def box17503_9_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1668_left.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954382a093a8a285a94354a1a9819381438182a053a851a850a884a150a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1669_run0 : Option (Grid 11) := box17503_9_gram1669_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1669_run0_eq : (box17503_9_gram1668_left.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954382a093a8a285a94354a1a9819381438182a053a851a850a884a150a140a1a381a0818031)) = box17503_9_gram1669_run0 := by decide +kernel

private def box17503_9_gram1669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1669_run0.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954382a093a8a285a94354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_9_gram1669_run8 : Option (Grid 11) := box17503_9_gram1669_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1669_run8_eq : (box17503_9_gram1669_run0.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954382a093a8a285a94354a1a9819381438182a053a8)) = box17503_9_gram1669_run8 := by decide +kernel

private def box17503_9_gram1669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1669_run8.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954382a093a8))).map Grid.toRows)
private def box17503_9_gram1669_run16 : Option (Grid 11) := box17503_9_gram1669_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1669_run16_eq : (box17503_9_gram1669_run8.bind (run row17503Orientation.signs 8 0x84104098905295a892a8a2859285a943954382a093a8)) = box17503_9_gram1669_run16 := by decide +kernel

private def box17503_9_gram1669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1669_run16.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_9_gram1669_run24 : Option (Grid 11) := box17503_9_gram1669_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1669_run24_eq : (box17503_9_gram1669_run16.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_9_gram1669_run24 := by decide +kernel

private theorem box17503_9_gram1669_run : box17503_9_gram1668_left.bind (run row17503Orientation.signs 27 0x84104098905295a892a8a2859285a943954382a093a8a285a94354a1a9819381438182a053a851a850a884a150a140a1a381a0818031) = box17503_9_gram1669_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x84104098905295a892a8a2859285a943954382a093a8a285a94354a1a9819381438182a053a851a850a884a150a140a1a381a0818031 box17503_9_gram1669_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x84104098905295a892a8a2859285a943954382a093a8a285a94354a1a9819381438182a053a8 box17503_9_gram1669_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x84104098905295a892a8a2859285a943954382a093a8 box17503_9_gram1669_run16_eq (box17503_9_gram1669_run24_eq)))

def box17503_9_gram1669 : Tree 11 := .close 27 0x84104098905295a892a8a2859285a943954382a093a8a285a94354a1a9819381438182a053a851a850a884a150a140a1a381a0818031
private theorem box17503_9_gram1669_checked : box17503_9_gram1669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1668_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1669_run (by decide +kernel)

private def box17503_9_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1668_right.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1670_run0 : Option (Grid 11) := box17503_9_gram1670_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1670_run0_eq : (box17503_9_gram1668_right.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031)) = box17503_9_gram1670_run0 := by decide +kernel

private def box17503_9_gram1670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1670_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a1))).map Grid.toRows)
private def box17503_9_gram1670_run8 : Option (Grid 11) := box17503_9_gram1670_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1670_run8_eq : (box17503_9_gram1670_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a1)) = box17503_9_gram1670_run8 := by decide +kernel

private def box17503_9_gram1670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1670_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a1))).map Grid.toRows)
private def box17503_9_gram1670_run16 : Option (Grid 11) := box17503_9_gram1670_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1670_run16_eq : (box17503_9_gram1670_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a1)) = box17503_9_gram1670_run16 := by decide +kernel

private def box17503_9_gram1670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1670_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943))).map Grid.toRows)
private def box17503_9_gram1670_run24 : Option (Grid 11) := box17503_9_gram1670_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1670_run24_eq : (box17503_9_gram1670_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943)) = box17503_9_gram1670_run24 := by decide +kernel

private def box17503_9_gram1670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1670_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a2859052))).map Grid.toRows)
private def box17503_9_gram1670_run32 : Option (Grid 11) := box17503_9_gram1670_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1670_run32_eq : (box17503_9_gram1670_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a2859052)) = box17503_9_gram1670_run32 := by decide +kernel

private def box17503_9_gram1670_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1670_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a941))).map Grid.toRows)
private def box17503_9_gram1670_run40 : Option (Grid 11) := box17503_9_gram1670_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1670_run40_eq : (box17503_9_gram1670_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a941)) = box17503_9_gram1670_run40 := by decide +kernel

private def box17503_9_gram1670_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1670_run40.bind (run row17503Orientation.signs 6 0x312032a921a993a892a891a8))).map Grid.toRows)
private def box17503_9_gram1670_run48 : Option (Grid 11) := box17503_9_gram1670_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1670_run48_eq : (box17503_9_gram1670_run40.bind (run row17503Orientation.signs 6 0x312032a921a993a892a891a8)) = box17503_9_gram1670_run48 := by decide +kernel

private theorem box17503_9_gram1670_run : box17503_9_gram1668_right.bind (run row17503Orientation.signs 54 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031) = box17503_9_gram1670_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031 box17503_9_gram1670_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a1 box17503_9_gram1670_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a1 box17503_9_gram1670_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943 box17503_9_gram1670_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a2859052 box17503_9_gram1670_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a941 box17503_9_gram1670_run40_eq (box17503_9_gram1670_run48_eq))))))

def box17503_9_gram1670 : Tree 11 := .close 54 0x312032a921a993a892a891a8a2982198a28591a4a943a3914381a94182a0849091809130a0988295a285905282a095a893a890a88295928591a4a943a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031
private theorem box17503_9_gram1670_checked : box17503_9_gram1670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1668_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1670_run (by decide +kernel)

def box17503_9_gram1668 : Tree 11 := .split 9 0xa251903191a451a454a151a4a94191a851a8 1 8 (161932018082701) box17503_9_gram1669 box17503_9_gram1670
private theorem box17503_9_gram1668_checked : box17503_9_gram1668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1667_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1668_run box17503_9_gram1668_left_eq box17503_9_gram1668_right_eq box17503_9_gram1669_checked box17503_9_gram1670_checked

private def box17503_9_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1667_right.bind (run row17503Orientation.signs 5 0xa25151a454a151a89031))).map Grid.toRows)
private def box17503_9_gram1671_run0 : Option (Grid 11) := box17503_9_gram1671_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1671_run0_eq : (box17503_9_gram1667_right.bind (run row17503Orientation.signs 5 0xa25151a454a151a89031)) = box17503_9_gram1671_run0 := by decide +kernel

private theorem box17503_9_gram1671_run : box17503_9_gram1667_right.bind (run row17503Orientation.signs 5 0xa25151a454a151a89031) = box17503_9_gram1671_run0 :=
  box17503_9_gram1671_run0_eq

private def box17503_9_gram1671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1671_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1671_left : Option (Grid 11) := box17503_9_gram1671_leftRows.map Grid.ofRows
private theorem box17503_9_gram1671_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1671_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1671_left := by decide +kernel

private def box17503_9_gram1671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1671_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1671_right : Option (Grid 11) := box17503_9_gram1671_rightRows.map Grid.ofRows
private theorem box17503_9_gram1671_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1671_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1671_right := by decide +kernel

private def box17503_9_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1671_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a19381a94182a053a851a850a89184918384a140a1a38193814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1672_run0 : Option (Grid 11) := box17503_9_gram1672_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1672_run0_eq : (box17503_9_gram1671_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a19381a94182a053a851a850a89184918384a140a1a38193814381a08150818031)) = box17503_9_gram1672_run0 := by decide +kernel

private def box17503_9_gram1672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1672_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a19381a94182a053a851a850a891849183))).map Grid.toRows)
private def box17503_9_gram1672_run8 : Option (Grid 11) := box17503_9_gram1672_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1672_run8_eq : (box17503_9_gram1672_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a19381a94182a053a851a850a891849183)) = box17503_9_gram1672_run8 := by decide +kernel

private def box17503_9_gram1672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1672_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a1))).map Grid.toRows)
private def box17503_9_gram1672_run16 : Option (Grid 11) := box17503_9_gram1672_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1672_run16_eq : (box17503_9_gram1672_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954382a093a8a285a94354a1)) = box17503_9_gram1672_run16 := by decide +kernel

private def box17503_9_gram1672_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1672_run16.bind (run row17503Orientation.signs 5 0x84104098905292a8a285))).map Grid.toRows)
private def box17503_9_gram1672_run24 : Option (Grid 11) := box17503_9_gram1672_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1672_run24_eq : (box17503_9_gram1672_run16.bind (run row17503Orientation.signs 5 0x84104098905292a8a285)) = box17503_9_gram1672_run24 := by decide +kernel

private theorem box17503_9_gram1672_run : box17503_9_gram1671_left.bind (run row17503Orientation.signs 29 0x84104098905292a8a2859285a943954382a093a8a285a94354a19381a94182a053a851a850a89184918384a140a1a38193814381a08150818031) = box17503_9_gram1672_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x84104098905292a8a2859285a943954382a093a8a285a94354a19381a94182a053a851a850a89184918384a140a1a38193814381a08150818031 box17503_9_gram1672_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x84104098905292a8a2859285a943954382a093a8a285a94354a19381a94182a053a851a850a891849183 box17503_9_gram1672_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x84104098905292a8a2859285a943954382a093a8a285a94354a1 box17503_9_gram1672_run16_eq (box17503_9_gram1672_run24_eq)))

def box17503_9_gram1672 : Tree 11 := .close 29 0x84104098905292a8a2859285a943954382a093a8a285a94354a19381a94182a053a851a850a89184918384a140a1a38193814381a08150818031
private theorem box17503_9_gram1672_checked : box17503_9_gram1672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1671_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1672_run (by decide +kernel)

private def box17503_9_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1671_right.bind (run row17503Orientation.signs 8 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a093814381a251a941903153a851a850a891a4918384a1a981a381a08150818031))).map Grid.toRows)
private def box17503_9_gram1673_run0 : Option (Grid 11) := box17503_9_gram1673_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1673_run0_eq : (box17503_9_gram1671_right.bind (run row17503Orientation.signs 8 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a093814381a251a941903153a851a850a891a4918384a1a981a381a08150818031)) = box17503_9_gram1673_run0 := by decide +kernel

private def box17503_9_gram1673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1673_run0.bind (run row17503Orientation.signs 8 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a093814381a251a941903153a851a850a8))).map Grid.toRows)
private def box17503_9_gram1673_run8 : Option (Grid 11) := box17503_9_gram1673_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1673_run8_eq : (box17503_9_gram1673_run0.bind (run row17503Orientation.signs 8 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a093814381a251a941903153a851a850a8)) = box17503_9_gram1673_run8 := by decide +kernel

private def box17503_9_gram1673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1673_run8.bind (run row17503Orientation.signs 8 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a0))).map Grid.toRows)
private def box17503_9_gram1673_run16 : Option (Grid 11) := box17503_9_gram1673_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1673_run16_eq : (box17503_9_gram1673_run8.bind (run row17503Orientation.signs 8 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a0)) = box17503_9_gram1673_run16 := by decide +kernel

private def box17503_9_gram1673_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1673_run16.bind (run row17503Orientation.signs 8 0xa98090529285954354a182a0a28551a454a182a0))).map Grid.toRows)
private def box17503_9_gram1673_run24 : Option (Grid 11) := box17503_9_gram1673_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1673_run24_eq : (box17503_9_gram1673_run16.bind (run row17503Orientation.signs 8 0xa98090529285954354a182a0a28551a454a182a0)) = box17503_9_gram1673_run24 := by decide +kernel

private def box17503_9_gram1673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1673_run24.bind (run row17503Orientation.signs 2 0xa9809052))).map Grid.toRows)
private def box17503_9_gram1673_run32 : Option (Grid 11) := box17503_9_gram1673_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1673_run32_eq : (box17503_9_gram1673_run24.bind (run row17503Orientation.signs 2 0xa9809052)) = box17503_9_gram1673_run32 := by decide +kernel

private theorem box17503_9_gram1673_run : box17503_9_gram1671_right.bind (run row17503Orientation.signs 34 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a093814381a251a941903153a851a850a891a4918384a1a981a381a08150818031) = box17503_9_gram1673_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a093814381a251a941903153a851a850a891a4918384a1a981a381a08150818031 box17503_9_gram1673_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a093814381a251a941903153a851a850a8 box17503_9_gram1673_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a0 box17503_9_gram1673_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa98090529285954354a182a0a28551a454a182a0 box17503_9_gram1673_run24_eq (box17503_9_gram1673_run32_eq))))

private def box17503_9_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1673_run32 0 0 1 10 (167080964318466) false).map Grid.toRows)
private def box17503_9_gram1673_left : Option (Grid 11) := box17503_9_gram1673_leftRows.map Grid.ofRows
private theorem box17503_9_gram1673_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1673_run32 0 0 1 10 (167080964318466) false = box17503_9_gram1673_left := by decide +kernel

private def box17503_9_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1673_run32 0 0 1 10 (167080964318466) true).map Grid.toRows)
private def box17503_9_gram1673_right : Option (Grid 11) := box17503_9_gram1673_rightRows.map Grid.ofRows
private theorem box17503_9_gram1673_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1673_run32 0 0 1 10 (167080964318466) true = box17503_9_gram1673_right := by decide +kernel

private def box17503_9_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1673_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a850a84098a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1674_run0 : Option (Grid 11) := box17503_9_gram1674_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1674_run0_eq : (box17503_9_gram1673_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a850a84098a943954384a154a140a1a381a081)) = box17503_9_gram1674_run0 := by decide +kernel

private def box17503_9_gram1674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1674_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a850a8))).map Grid.toRows)
private def box17503_9_gram1674_run8 : Option (Grid 11) := box17503_9_gram1674_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1674_run8_eq : (box17503_9_gram1674_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849095a890a850a8)) = box17503_9_gram1674_run8 := by decide +kernel

private def box17503_9_gram1674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1674_run8.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_9_gram1674_run16 : Option (Grid 11) := box17503_9_gram1674_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1674_run16_eq : (box17503_9_gram1674_run8.bind (run row17503Orientation.signs 1 0x9084)) = box17503_9_gram1674_run16 := by decide +kernel

private theorem box17503_9_gram1674_run : box17503_9_gram1673_left.bind (run row17503Orientation.signs 17 0x9084905250a140a1a041849095a890a850a84098a943954384a154a140a1a381a081) = box17503_9_gram1674_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9084905250a140a1a041849095a890a850a84098a943954384a154a140a1a381a081 box17503_9_gram1674_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9084905250a140a1a041849095a890a850a8 box17503_9_gram1674_run8_eq (box17503_9_gram1674_run16_eq))

def box17503_9_gram1674 : Tree 11 := .close 17 0x9084905250a140a1a041849095a890a850a84098a943954384a154a140a1a381a081
private theorem box17503_9_gram1674_checked : box17503_9_gram1674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1673_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1674_run (by decide +kernel)

private def box17503_9_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1673_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04195a84098a943954384a154a1a381))).map Grid.toRows)
private def box17503_9_gram1675_run0 : Option (Grid 11) := box17503_9_gram1675_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1675_run0_eq : (box17503_9_gram1673_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04195a84098a943954384a154a1a381)) = box17503_9_gram1675_run0 := by decide +kernel

private def box17503_9_gram1675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1675_run0.bind (run row17503Orientation.signs 4 0x8094905250a140a1))).map Grid.toRows)
private def box17503_9_gram1675_run8 : Option (Grid 11) := box17503_9_gram1675_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1675_run8_eq : (box17503_9_gram1675_run0.bind (run row17503Orientation.signs 4 0x8094905250a140a1)) = box17503_9_gram1675_run8 := by decide +kernel

private theorem box17503_9_gram1675_run : box17503_9_gram1673_right.bind (run row17503Orientation.signs 12 0x8094905250a140a1a04195a84098a943954384a154a1a381) = box17503_9_gram1675_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8094905250a140a1a04195a84098a943954384a154a1a381 box17503_9_gram1675_run0_eq (box17503_9_gram1675_run8_eq)

def box17503_9_gram1675 : Tree 11 := .close 12 0x8094905250a140a1a04195a84098a943954384a154a1a381
private theorem box17503_9_gram1675_checked : box17503_9_gram1675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1673_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1675_run (by decide +kernel)

def box17503_9_gram1673 : Tree 11 := .split 34 0xa98090529285954354a182a0a28551a454a182a0a28582a0a28582a093a8a285a94382a093814381a251a941903153a851a850a891a4918384a1a981a381a08150818031 1 10 (167080964318466) box17503_9_gram1674 box17503_9_gram1675
private theorem box17503_9_gram1673_checked : box17503_9_gram1673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1671_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1673_run box17503_9_gram1673_left_eq box17503_9_gram1673_right_eq box17503_9_gram1674_checked box17503_9_gram1675_checked

def box17503_9_gram1671 : Tree 11 := .split 5 0xa25151a454a151a89031 1 8 (161932018082701) box17503_9_gram1672 box17503_9_gram1673
private theorem box17503_9_gram1671_checked : box17503_9_gram1671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1667_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1671_run box17503_9_gram1671_left_eq box17503_9_gram1671_right_eq box17503_9_gram1672_checked box17503_9_gram1673_checked

def box17503_9_gram1667 : Tree 11 := .split 4 0x84a591a454a19381 8 10 (-35052199176745) box17503_9_gram1668 box17503_9_gram1671
private theorem box17503_9_gram1667_checked : box17503_9_gram1667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1659_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1667_run box17503_9_gram1667_left_eq box17503_9_gram1667_right_eq box17503_9_gram1668_checked box17503_9_gram1671_checked

def box17503_9_gram1659 : Tree 11 := .split 4 0x51a454a151a451a8 1 10 (160793880264098) box17503_9_gram1660 box17503_9_gram1667
private theorem box17503_9_gram1659_checked : box17503_9_gram1659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1658_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1659_run box17503_9_gram1659_left_eq box17503_9_gram1659_right_eq box17503_9_gram1660_checked box17503_9_gram1667_checked

private def box17503_9_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1658_right.bind (run row17503Orientation.signs 2 0x938191a8))).map Grid.toRows)
private def box17503_9_gram1676_run0 : Option (Grid 11) := box17503_9_gram1676_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1676_run0_eq : (box17503_9_gram1658_right.bind (run row17503Orientation.signs 2 0x938191a8)) = box17503_9_gram1676_run0 := by decide +kernel

private theorem box17503_9_gram1676_run : box17503_9_gram1658_right.bind (run row17503Orientation.signs 2 0x938191a8) = box17503_9_gram1676_run0 :=
  box17503_9_gram1676_run0_eq

private def box17503_9_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1676_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1676_left : Option (Grid 11) := box17503_9_gram1676_leftRows.map Grid.ofRows
private theorem box17503_9_gram1676_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1676_run0 0 0 1 10 (160793880264098) false = box17503_9_gram1676_left := by decide +kernel

private def box17503_9_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1676_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1676_right : Option (Grid 11) := box17503_9_gram1676_rightRows.map Grid.ofRows
private theorem box17503_9_gram1676_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1676_run0 0 0 1 10 (160793880264098) true = box17503_9_gram1676_right := by decide +kernel

private def box17503_9_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1676_left.bind (run row17503Orientation.signs 5 0x84a554a151a851a4a371))).map Grid.toRows)
private def box17503_9_gram1677_run0 : Option (Grid 11) := box17503_9_gram1677_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1677_run0_eq : (box17503_9_gram1676_left.bind (run row17503Orientation.signs 5 0x84a554a151a851a4a371)) = box17503_9_gram1677_run0 := by decide +kernel

private theorem box17503_9_gram1677_run : box17503_9_gram1676_left.bind (run row17503Orientation.signs 5 0x84a554a151a851a4a371) = box17503_9_gram1677_run0 :=
  box17503_9_gram1677_run0_eq

private def box17503_9_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1677_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1677_left : Option (Grid 11) := box17503_9_gram1677_leftRows.map Grid.ofRows
private theorem box17503_9_gram1677_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1677_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1677_left := by decide +kernel

private def box17503_9_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1677_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1677_right : Option (Grid 11) := box17503_9_gram1677_rightRows.map Grid.ofRows
private theorem box17503_9_gram1677_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1677_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1677_right := by decide +kernel

private def box17503_9_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1677_left.bind (run row17503Orientation.signs 8 0x93a884a582a554a1a251a94191a451a453a891a851a884a1))).map Grid.toRows)
private def box17503_9_gram1678_run0 : Option (Grid 11) := box17503_9_gram1678_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1678_run0_eq : (box17503_9_gram1677_left.bind (run row17503Orientation.signs 8 0x93a884a582a554a1a251a94191a451a453a891a851a884a1)) = box17503_9_gram1678_run0 := by decide +kernel

private def box17503_9_gram1678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1678_run0.bind (run row17503Orientation.signs 4 0x93a884a582a554a1))).map Grid.toRows)
private def box17503_9_gram1678_run8 : Option (Grid 11) := box17503_9_gram1678_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1678_run8_eq : (box17503_9_gram1678_run0.bind (run row17503Orientation.signs 4 0x93a884a582a554a1)) = box17503_9_gram1678_run8 := by decide +kernel

private theorem box17503_9_gram1678_run : box17503_9_gram1677_left.bind (run row17503Orientation.signs 12 0x93a884a582a554a1a251a94191a451a453a891a851a884a1) = box17503_9_gram1678_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a884a582a554a1a251a94191a451a453a891a851a884a1 box17503_9_gram1678_run0_eq (box17503_9_gram1678_run8_eq)

private def box17503_9_gram1678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1678_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1678_left : Option (Grid 11) := box17503_9_gram1678_leftRows.map Grid.ofRows
private theorem box17503_9_gram1678_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1678_run8 0 0 1 8 (186321595754437) false = box17503_9_gram1678_left := by decide +kernel

private def box17503_9_gram1678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1678_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1678_right : Option (Grid 11) := box17503_9_gram1678_rightRows.map Grid.ofRows
private theorem box17503_9_gram1678_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1678_run8 0 0 1 8 (186321595754437) true = box17503_9_gram1678_right := by decide +kernel

private def box17503_9_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1678_left.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a94354a14381903195a893a851a850a8a943954384a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1679_run0 : Option (Grid 11) := box17503_9_gram1679_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run0_eq : (box17503_9_gram1678_left.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a94354a14381903195a893a851a850a8a943954384a150a140a1a3814381a0818031)) = box17503_9_gram1679_run0 := by decide +kernel

private def box17503_9_gram1679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run0.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a94354a14381903195a893a851a850a8a943))).map Grid.toRows)
private def box17503_9_gram1679_run8 : Option (Grid 11) := box17503_9_gram1679_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run8_eq : (box17503_9_gram1679_run0.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a94354a14381903195a893a851a850a8a943)) = box17503_9_gram1679_run8 := by decide +kernel

private def box17503_9_gram1679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run8.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a943))).map Grid.toRows)
private def box17503_9_gram1679_run16 : Option (Grid 11) := box17503_9_gram1679_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run16_eq : (box17503_9_gram1679_run8.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a943)) = box17503_9_gram1679_run16 := by decide +kernel

private def box17503_9_gram1679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run16.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943))).map Grid.toRows)
private def box17503_9_gram1679_run24 : Option (Grid 11) := box17503_9_gram1679_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run24_eq : (box17503_9_gram1679_run16.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943)) = box17503_9_gram1679_run24 := by decide +kernel

private def box17503_9_gram1679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run24.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285))).map Grid.toRows)
private def box17503_9_gram1679_run32 : Option (Grid 11) := box17503_9_gram1679_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run32_eq : (box17503_9_gram1679_run24.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285)) = box17503_9_gram1679_run32 := by decide +kernel

private def box17503_9_gram1679_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run32.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a943))).map Grid.toRows)
private def box17503_9_gram1679_run40 : Option (Grid 11) := box17503_9_gram1679_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run40_eq : (box17503_9_gram1679_run32.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a943)) = box17503_9_gram1679_run40 := by decide +kernel

private def box17503_9_gram1679_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run40.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a85098))).map Grid.toRows)
private def box17503_9_gram1679_run48 : Option (Grid 11) := box17503_9_gram1679_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run48_eq : (box17503_9_gram1679_run40.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a85098)) = box17503_9_gram1679_run48 := by decide +kernel

private def box17503_9_gram1679_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run48.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a8))).map Grid.toRows)
private def box17503_9_gram1679_run56 : Option (Grid 11) := box17503_9_gram1679_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run56_eq : (box17503_9_gram1679_run48.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a8)) = box17503_9_gram1679_run56 := by decide +kernel

private def box17503_9_gram1679_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run56.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295))).map Grid.toRows)
private def box17503_9_gram1679_run64 : Option (Grid 11) := box17503_9_gram1679_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run64_eq : (box17503_9_gram1679_run56.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295)) = box17503_9_gram1679_run64 := by decide +kernel

private def box17503_9_gram1679_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run64.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a251))).map Grid.toRows)
private def box17503_9_gram1679_run72 : Option (Grid 11) := box17503_9_gram1679_run72Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run72_eq : (box17503_9_gram1679_run64.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a251)) = box17503_9_gram1679_run72 := by decide +kernel

private def box17503_9_gram1679_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run72.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8))).map Grid.toRows)
private def box17503_9_gram1679_run80 : Option (Grid 11) := box17503_9_gram1679_run80Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run80_eq : (box17503_9_gram1679_run72.bind (run row17503Orientation.signs 8 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8)) = box17503_9_gram1679_run80 := by decide +kernel

private def box17503_9_gram1679_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_run80.bind (run row17503Orientation.signs 6 0x82a990a8a298a098a2859285))).map Grid.toRows)
private def box17503_9_gram1679_run88 : Option (Grid 11) := box17503_9_gram1679_run88Rows.map Grid.ofRows
private theorem box17503_9_gram1679_run88_eq : (box17503_9_gram1679_run80.bind (run row17503Orientation.signs 6 0x82a990a8a298a098a2859285)) = box17503_9_gram1679_run88 := by decide +kernel

private theorem box17503_9_gram1679_run : box17503_9_gram1678_left.bind (run row17503Orientation.signs 94 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a94354a14381903195a893a851a850a8a943954384a150a140a1a3814381a0818031) = box17503_9_gram1679_run88 :=
  run_from_eq row17503Orientation.signs 8 86 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a94354a14381903195a893a851a850a8a943954384a150a140a1a3814381a0818031 box17503_9_gram1679_run0_eq (run_from_eq row17503Orientation.signs 8 78 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a94354a14381903195a893a851a850a8a943 box17503_9_gram1679_run8_eq (run_from_eq row17503Orientation.signs 8 70 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a943 box17503_9_gram1679_run16_eq (run_from_eq row17503Orientation.signs 8 62 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943 box17503_9_gram1679_run24_eq (run_from_eq row17503Orientation.signs 8 54 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285 box17503_9_gram1679_run32_eq (run_from_eq row17503Orientation.signs 8 46 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a943 box17503_9_gram1679_run40_eq (run_from_eq row17503Orientation.signs 8 38 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a85098 box17503_9_gram1679_run48_eq (run_from_eq row17503Orientation.signs 8 30 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a8 box17503_9_gram1679_run56_eq (run_from_eq row17503Orientation.signs 8 22 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295 box17503_9_gram1679_run64_eq (run_from_eq row17503Orientation.signs 8 14 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a251 box17503_9_gram1679_run72_eq (run_from_eq row17503Orientation.signs 8 6 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8 box17503_9_gram1679_run80_eq (box17503_9_gram1679_run88_eq)))))))))))

private def box17503_9_gram1679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1679_run88 0 0 1 10 (154506796209730) false).map Grid.toRows)
private def box17503_9_gram1679_left : Option (Grid 11) := box17503_9_gram1679_leftRows.map Grid.ofRows
private theorem box17503_9_gram1679_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1679_run88 0 0 1 10 (154506796209730) false = box17503_9_gram1679_left := by decide +kernel

private def box17503_9_gram1679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1679_run88 0 0 1 10 (154506796209730) true).map Grid.toRows)
private def box17503_9_gram1679_right : Option (Grid 11) := box17503_9_gram1679_rightRows.map Grid.ofRows
private theorem box17503_9_gram1679_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1679_run88 0 0 1 10 (154506796209730) true = box17503_9_gram1679_right := by decide +kernel

private def box17503_9_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_left.bind (run row17503Orientation.signs 2 0xa290a280))).map Grid.toRows)
private def box17503_9_gram1680_run0 : Option (Grid 11) := box17503_9_gram1680_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1680_run0_eq : (box17503_9_gram1679_left.bind (run row17503Orientation.signs 2 0xa290a280)) = box17503_9_gram1680_run0 := by decide +kernel

private theorem box17503_9_gram1680_run : box17503_9_gram1679_left.bind (run row17503Orientation.signs 2 0xa290a280) = box17503_9_gram1680_run0 :=
  box17503_9_gram1680_run0_eq

def box17503_9_gram1680 : Tree 11 := .close 2 0xa290a280
private theorem box17503_9_gram1680_checked : box17503_9_gram1680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1679_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1680_run (by decide +kernel)

private def box17503_9_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1679_right.bind (run row17503Orientation.signs 2 0xa290a280))).map Grid.toRows)
private def box17503_9_gram1681_run0 : Option (Grid 11) := box17503_9_gram1681_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1681_run0_eq : (box17503_9_gram1679_right.bind (run row17503Orientation.signs 2 0xa290a280)) = box17503_9_gram1681_run0 := by decide +kernel

private theorem box17503_9_gram1681_run : box17503_9_gram1679_right.bind (run row17503Orientation.signs 2 0xa290a280) = box17503_9_gram1681_run0 :=
  box17503_9_gram1681_run0_eq

def box17503_9_gram1681 : Tree 11 := .close 2 0xa290a280
private theorem box17503_9_gram1681_checked : box17503_9_gram1681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1679_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1681_run (by decide +kernel)

def box17503_9_gram1679 : Tree 11 := .split 94 0x82a990a8a298a098a2859285a9439052438182a08490a31095a893a8a098a2859285a943905240a14381a25182a08490215095a893a8a09850988295a2859285a94390524381849095a893a85098a94390524381849095a893a8509882959285a94390524381849095a8a9439052438184909285905282a0a2859285a25182a08295a28551a495a88295a943904354a1a25195a893a8928551a4a94354a14381903195a893a851a850a8a943954384a150a140a1a3814381a0818031 1 10 (154506796209730) box17503_9_gram1680 box17503_9_gram1681
private theorem box17503_9_gram1679_checked : box17503_9_gram1679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1678_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1679_run box17503_9_gram1679_left_eq box17503_9_gram1679_right_eq box17503_9_gram1680_checked box17503_9_gram1681_checked

private def box17503_9_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1678_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1682_run0 : Option (Grid 11) := box17503_9_gram1682_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1682_run0_eq : (box17503_9_gram1678_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031)) = box17503_9_gram1682_run0 := by decide +kernel

private def box17503_9_gram1682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1682_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381a2515031215095a893a851a850a8a083))).map Grid.toRows)
private def box17503_9_gram1682_run8 : Option (Grid 11) := box17503_9_gram1682_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1682_run8_eq : (box17503_9_gram1682_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381a2515031215095a893a851a850a8a083)) = box17503_9_gram1682_run8 := by decide +kernel

private def box17503_9_gram1682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1682_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381))).map Grid.toRows)
private def box17503_9_gram1682_run16 : Option (Grid 11) := box17503_9_gram1682_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1682_run16_eq : (box17503_9_gram1682_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381)) = box17503_9_gram1682_run16 := by decide +kernel

private def box17503_9_gram1682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1682_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a5))).map Grid.toRows)
private def box17503_9_gram1682_run24 : Option (Grid 11) := box17503_9_gram1682_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1682_run24_eq : (box17503_9_gram1682_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a5)) = box17503_9_gram1682_run24 := by decide +kernel

private def box17503_9_gram1682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1682_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381))).map Grid.toRows)
private def box17503_9_gram1682_run32 : Option (Grid 11) := box17503_9_gram1682_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1682_run32_eq : (box17503_9_gram1682_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381)) = box17503_9_gram1682_run32 := by decide +kernel

private def box17503_9_gram1682_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1682_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8))).map Grid.toRows)
private def box17503_9_gram1682_run40 : Option (Grid 11) := box17503_9_gram1682_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1682_run40_eq : (box17503_9_gram1682_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8)) = box17503_9_gram1682_run40 := by decide +kernel

private def box17503_9_gram1682_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1682_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a5))).map Grid.toRows)
private def box17503_9_gram1682_run48 : Option (Grid 11) := box17503_9_gram1682_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1682_run48_eq : (box17503_9_gram1682_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a5)) = box17503_9_gram1682_run48 := by decide +kernel

private def box17503_9_gram1682_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1682_run48.bind (run row17503Orientation.signs 7 0x321032a921a993a8a29882a5a941))).map Grid.toRows)
private def box17503_9_gram1682_run56 : Option (Grid 11) := box17503_9_gram1682_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1682_run56_eq : (box17503_9_gram1682_run48.bind (run row17503Orientation.signs 7 0x321032a921a993a8a29882a5a941)) = box17503_9_gram1682_run56 := by decide +kernel

private theorem box17503_9_gram1682_run : box17503_9_gram1678_right.bind (run row17503Orientation.signs 63 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031) = box17503_9_gram1682_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031 box17503_9_gram1682_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381a2515031215095a893a851a850a8a083 box17503_9_gram1682_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381 box17503_9_gram1682_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a5 box17503_9_gram1682_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381 box17503_9_gram1682_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8 box17503_9_gram1682_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a5 box17503_9_gram1682_run48_eq (box17503_9_gram1682_run56_eq)))))))

def box17503_9_gram1682 : Tree 11 := .close 63 0x321032a921a993a8a29882a5a941a280918091302130a31032a8a09882a58295a94390524381a251215095a892a8509884a582a58295a943905254a14381a25190315031215095a893a892a884a582a58295928591a451a4a94354a14381a2515031215095a893a851a850a8a083a943954384a1a3814381a08150818031
private theorem box17503_9_gram1682_checked : box17503_9_gram1682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1678_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1682_run (by decide +kernel)

def box17503_9_gram1678 : Tree 11 := .split 12 0x93a884a582a554a1a251a94191a451a453a891a851a884a1 1 8 (186321595754437) box17503_9_gram1679 box17503_9_gram1682
private theorem box17503_9_gram1678_checked : box17503_9_gram1678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1677_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1678_run box17503_9_gram1678_left_eq box17503_9_gram1678_right_eq box17503_9_gram1679_checked box17503_9_gram1682_checked

private def box17503_9_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1677_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a94191a451a451a884a1a941))).map Grid.toRows)
private def box17503_9_gram1683_run0 : Option (Grid 11) := box17503_9_gram1683_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1683_run0_eq : (box17503_9_gram1677_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a94191a451a451a884a1a941)) = box17503_9_gram1683_run0 := by decide +kernel

private def box17503_9_gram1683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1683_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_9_gram1683_run8 : Option (Grid 11) := box17503_9_gram1683_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1683_run8_eq : (box17503_9_gram1683_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_9_gram1683_run8 := by decide +kernel

private theorem box17503_9_gram1683_run : box17503_9_gram1677_right.bind (run row17503Orientation.signs 9 0x93a851a454a1a94191a451a451a884a1a941) = box17503_9_gram1683_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a851a454a1a94191a451a451a884a1a941 box17503_9_gram1683_run0_eq (box17503_9_gram1683_run8_eq)

private def box17503_9_gram1683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1683_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1683_left : Option (Grid 11) := box17503_9_gram1683_leftRows.map Grid.ofRows
private theorem box17503_9_gram1683_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1683_run8 0 0 1 8 (186321595754437) false = box17503_9_gram1683_left := by decide +kernel

private def box17503_9_gram1683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1683_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1683_right : Option (Grid 11) := box17503_9_gram1683_rightRows.map Grid.ofRows
private theorem box17503_9_gram1683_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1683_run8 0 0 1 8 (186321595754437) true = box17503_9_gram1683_right := by decide +kernel

private def box17503_9_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1683_left.bind (run row17503Orientation.signs 8 0x928582a0954354a1a25193a853a851a8a943a3814381a081508190318031))).map Grid.toRows)
private def box17503_9_gram1684_run0 : Option (Grid 11) := box17503_9_gram1684_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1684_run0_eq : (box17503_9_gram1683_left.bind (run row17503Orientation.signs 8 0x928582a0954354a1a25193a853a851a8a943a3814381a081508190318031)) = box17503_9_gram1684_run0 := by decide +kernel

private def box17503_9_gram1684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1684_run0.bind (run row17503Orientation.signs 7 0x928582a0954354a1a25193a853a8))).map Grid.toRows)
private def box17503_9_gram1684_run8 : Option (Grid 11) := box17503_9_gram1684_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1684_run8_eq : (box17503_9_gram1684_run0.bind (run row17503Orientation.signs 7 0x928582a0954354a1a25193a853a8)) = box17503_9_gram1684_run8 := by decide +kernel

private theorem box17503_9_gram1684_run : box17503_9_gram1683_left.bind (run row17503Orientation.signs 15 0x928582a0954354a1a25193a853a851a8a943a3814381a081508190318031) = box17503_9_gram1684_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x928582a0954354a1a25193a853a851a8a943a3814381a081508190318031 box17503_9_gram1684_run0_eq (box17503_9_gram1684_run8_eq)

private def box17503_9_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1684_run8 0 0 8 10 (-28765115122377) false).map Grid.toRows)
private def box17503_9_gram1684_left : Option (Grid 11) := box17503_9_gram1684_leftRows.map Grid.ofRows
private theorem box17503_9_gram1684_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1684_run8 0 0 8 10 (-28765115122377) false = box17503_9_gram1684_left := by decide +kernel

private def box17503_9_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1684_run8 0 0 8 10 (-28765115122377) true).map Grid.toRows)
private def box17503_9_gram1684_right : Option (Grid 11) := box17503_9_gram1684_rightRows.map Grid.ofRows
private theorem box17503_9_gram1684_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1684_run8 0 0 8 10 (-28765115122377) true = box17503_9_gram1684_right := by decide +kernel

private def box17503_9_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1684_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04195a840989285a9439052438195a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1685_run0 : Option (Grid 11) := box17503_9_gram1685_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1685_run0_eq : (box17503_9_gram1684_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04195a840989285a9439052438195a850a8a94384a1a381a081)) = box17503_9_gram1685_run0 := by decide +kernel

private def box17503_9_gram1685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1685_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04195a840989285a943))).map Grid.toRows)
private def box17503_9_gram1685_run8 : Option (Grid 11) := box17503_9_gram1685_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1685_run8_eq : (box17503_9_gram1685_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04195a840989285a943)) = box17503_9_gram1685_run8 := by decide +kernel

private def box17503_9_gram1685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1685_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1685_run16 : Option (Grid 11) := box17503_9_gram1685_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1685_run16_eq : (box17503_9_gram1685_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1685_run16 := by decide +kernel

private theorem box17503_9_gram1685_run : box17503_9_gram1684_left.bind (run row17503Orientation.signs 17 0x8094905250a140a1a04195a840989285a9439052438195a850a8a94384a1a381a081) = box17503_9_gram1685_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905250a140a1a04195a840989285a9439052438195a850a8a94384a1a381a081 box17503_9_gram1685_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905250a140a1a04195a840989285a943 box17503_9_gram1685_run8_eq (box17503_9_gram1685_run16_eq))

def box17503_9_gram1685 : Tree 11 := .close 17 0x8094905250a140a1a04195a840989285a9439052438195a850a8a94384a1a381a081
private theorem box17503_9_gram1685_checked : box17503_9_gram1685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1684_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1685_run (by decide +kernel)

private def box17503_9_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1684_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a1438182a051a850a8a94384a140a1a081))).map Grid.toRows)
private def box17503_9_gram1686_run0 : Option (Grid 11) := box17503_9_gram1686_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1686_run0_eq : (box17503_9_gram1684_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a1438182a051a850a8a94384a140a1a081)) = box17503_9_gram1686_run0 := by decide +kernel

private def box17503_9_gram1686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1686_run0.bind (run row17503Orientation.signs 7 0x84104098905295a89285954354a1))).map Grid.toRows)
private def box17503_9_gram1686_run8 : Option (Grid 11) := box17503_9_gram1686_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1686_run8_eq : (box17503_9_gram1686_run0.bind (run row17503Orientation.signs 7 0x84104098905295a89285954354a1)) = box17503_9_gram1686_run8 := by decide +kernel

private theorem box17503_9_gram1686_run : box17503_9_gram1684_right.bind (run row17503Orientation.signs 15 0x84104098905295a89285954354a1438182a051a850a8a94384a140a1a081) = box17503_9_gram1686_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x84104098905295a89285954354a1438182a051a850a8a94384a140a1a081 box17503_9_gram1686_run0_eq (box17503_9_gram1686_run8_eq)

def box17503_9_gram1686 : Tree 11 := .close 15 0x84104098905295a89285954354a1438182a051a850a8a94384a140a1a081
private theorem box17503_9_gram1686_checked : box17503_9_gram1686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1684_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1686_run (by decide +kernel)

def box17503_9_gram1684 : Tree 11 := .split 15 0x928582a0954354a1a25193a853a851a8a943a3814381a081508190318031 8 10 (-28765115122377) box17503_9_gram1685 box17503_9_gram1686
private theorem box17503_9_gram1684_checked : box17503_9_gram1684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1683_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1684_run box17503_9_gram1684_left_eq box17503_9_gram1684_right_eq box17503_9_gram1685_checked box17503_9_gram1686_checked

private def box17503_9_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1683_right.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1687_run0 : Option (Grid 11) := box17503_9_gram1687_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1687_run0_eq : (box17503_9_gram1683_right.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a94384a1a3814381a08150818031)) = box17503_9_gram1687_run0 := by decide +kernel

private def box17503_9_gram1687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1687_run0.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a8))).map Grid.toRows)
private def box17503_9_gram1687_run8 : Option (Grid 11) := box17503_9_gram1687_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1687_run8_eq : (box17503_9_gram1687_run0.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a8)) = box17503_9_gram1687_run8 := by decide +kernel

private def box17503_9_gram1687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1687_run8.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183))).map Grid.toRows)
private def box17503_9_gram1687_run16 : Option (Grid 11) := box17503_9_gram1687_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1687_run16_eq : (box17503_9_gram1687_run8.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183)) = box17503_9_gram1687_run16 := by decide +kernel

private def box17503_9_gram1687_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1687_run16.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a251))).map Grid.toRows)
private def box17503_9_gram1687_run24 : Option (Grid 11) := box17503_9_gram1687_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1687_run24_eq : (box17503_9_gram1687_run16.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a251)) = box17503_9_gram1687_run24 := by decide +kernel

private def box17503_9_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1687_run24.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a8))).map Grid.toRows)
private def box17503_9_gram1687_run32 : Option (Grid 11) := box17503_9_gram1687_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1687_run32_eq : (box17503_9_gram1687_run24.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a8)) = box17503_9_gram1687_run32 := by decide +kernel

private def box17503_9_gram1687_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1687_run32.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a5))).map Grid.toRows)
private def box17503_9_gram1687_run40 : Option (Grid 11) := box17503_9_gram1687_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1687_run40_eq : (box17503_9_gram1687_run32.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a5)) = box17503_9_gram1687_run40 := by decide +kernel

private def box17503_9_gram1687_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1687_run40.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a0))).map Grid.toRows)
private def box17503_9_gram1687_run48 : Option (Grid 11) := box17503_9_gram1687_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1687_run48_eq : (box17503_9_gram1687_run40.bind (run row17503Orientation.signs 8 0x321032542154429392434381425121a0)) = box17503_9_gram1687_run48 := by decide +kernel

private theorem box17503_9_gram1687_run : box17503_9_gram1683_right.bind (run row17503Orientation.signs 56 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a94384a1a3814381a08150818031) = box17503_9_gram1687_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a94384a1a3814381a08150818031 box17503_9_gram1687_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a8 box17503_9_gram1687_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183 box17503_9_gram1687_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a251 box17503_9_gram1687_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a8 box17503_9_gram1687_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x321032542154429392434381425121a084904210321093a8a298a098409882a5 box17503_9_gram1687_run40_eq (box17503_9_gram1687_run48_eq))))))

def box17503_9_gram1687 : Tree 11 := .close 56 0x321032542154429392434381425121a084904210321093a8a298a098409882a59285a94390524381a2518490215092a85098409882a58295905292a15081a25190315031215095a893a891a451a49183a943954354a140a14381503193a853a851a8a94384a1a3814381a08150818031
private theorem box17503_9_gram1687_checked : box17503_9_gram1687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1683_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1687_run (by decide +kernel)

def box17503_9_gram1683 : Tree 11 := .split 9 0x93a851a454a1a94191a451a451a884a1a941 1 8 (186321595754437) box17503_9_gram1684 box17503_9_gram1687
private theorem box17503_9_gram1683_checked : box17503_9_gram1683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1677_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1683_run box17503_9_gram1683_left_eq box17503_9_gram1683_right_eq box17503_9_gram1684_checked box17503_9_gram1687_checked

def box17503_9_gram1677 : Tree 11 := .split 5 0x84a554a151a851a4a371 8 10 (-35052199176745) box17503_9_gram1678 box17503_9_gram1683
private theorem box17503_9_gram1677_checked : box17503_9_gram1677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1676_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1677_run box17503_9_gram1677_left_eq box17503_9_gram1677_right_eq box17503_9_gram1678_checked box17503_9_gram1683_checked

private def box17503_9_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1676_right.bind (run row17503Orientation.signs 8 0x84a551a454a191a451a451a8a371a031))).map Grid.toRows)
private def box17503_9_gram1688_run0 : Option (Grid 11) := box17503_9_gram1688_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1688_run0_eq : (box17503_9_gram1676_right.bind (run row17503Orientation.signs 8 0x84a551a454a191a451a451a8a371a031)) = box17503_9_gram1688_run0 := by decide +kernel

private theorem box17503_9_gram1688_run : box17503_9_gram1676_right.bind (run row17503Orientation.signs 8 0x84a551a454a191a451a451a8a371a031) = box17503_9_gram1688_run0 :=
  box17503_9_gram1688_run0_eq

private def box17503_9_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1688_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1688_left : Option (Grid 11) := box17503_9_gram1688_leftRows.map Grid.ofRows
private theorem box17503_9_gram1688_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1688_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1688_left := by decide +kernel

private def box17503_9_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1688_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1688_right : Option (Grid 11) := box17503_9_gram1688_rightRows.map Grid.ofRows
private theorem box17503_9_gram1688_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1688_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1688_right := by decide +kernel

private def box17503_9_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1688_left.bind (run row17503Orientation.signs 8 0x503193a853a884a551a4954354a14381a941a31093a853a891a851a891a484a1a081a941))).map Grid.toRows)
private def box17503_9_gram1689_run0 : Option (Grid 11) := box17503_9_gram1689_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1689_run0_eq : (box17503_9_gram1688_left.bind (run row17503Orientation.signs 8 0x503193a853a884a551a4954354a14381a941a31093a853a891a851a891a484a1a081a941)) = box17503_9_gram1689_run0 := by decide +kernel

private def box17503_9_gram1689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1689_run0.bind (run row17503Orientation.signs 8 0x503193a853a884a551a4954354a14381a941a310))).map Grid.toRows)
private def box17503_9_gram1689_run8 : Option (Grid 11) := box17503_9_gram1689_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1689_run8_eq : (box17503_9_gram1689_run0.bind (run row17503Orientation.signs 8 0x503193a853a884a551a4954354a14381a941a310)) = box17503_9_gram1689_run8 := by decide +kernel

private def box17503_9_gram1689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1689_run8.bind (run row17503Orientation.signs 2 0x503193a8))).map Grid.toRows)
private def box17503_9_gram1689_run16 : Option (Grid 11) := box17503_9_gram1689_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1689_run16_eq : (box17503_9_gram1689_run8.bind (run row17503Orientation.signs 2 0x503193a8)) = box17503_9_gram1689_run16 := by decide +kernel

private theorem box17503_9_gram1689_run : box17503_9_gram1688_left.bind (run row17503Orientation.signs 18 0x503193a853a884a551a4954354a14381a941a31093a853a891a851a891a484a1a081a941) = box17503_9_gram1689_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x503193a853a884a551a4954354a14381a941a31093a853a891a851a891a484a1a081a941 box17503_9_gram1689_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x503193a853a884a551a4954354a14381a941a310 box17503_9_gram1689_run8_eq (box17503_9_gram1689_run16_eq))

private def box17503_9_gram1689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1689_run16 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1689_left : Option (Grid 11) := box17503_9_gram1689_leftRows.map Grid.ofRows
private theorem box17503_9_gram1689_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1689_run16 0 0 1 8 (186321595754437) false = box17503_9_gram1689_left := by decide +kernel

private def box17503_9_gram1689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1689_run16 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1689_right : Option (Grid 11) := box17503_9_gram1689_rightRows.map Grid.ofRows
private theorem box17503_9_gram1689_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1689_run16 0 0 1 8 (186321595754437) true = box17503_9_gram1689_right := by decide +kernel

private def box17503_9_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1689_left.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3a293a9434381a251215064a995a893a851a850a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1690_run0 : Option (Grid 11) := box17503_9_gram1690_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1690_run0_eq : (box17503_9_gram1689_left.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3a293a9434381a251215064a995a893a851a850a8a94384a1a3814381a0818031)) = box17503_9_gram1690_run0 := by decide +kernel

private def box17503_9_gram1690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1690_run0.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3a293a9434381a251215064a995a893a8))).map Grid.toRows)
private def box17503_9_gram1690_run8 : Option (Grid 11) := box17503_9_gram1690_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1690_run8_eq : (box17503_9_gram1690_run0.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3a293a9434381a251215064a995a893a8)) = box17503_9_gram1690_run8 := by decide +kernel

private def box17503_9_gram1690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1690_run8.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3))).map Grid.toRows)
private def box17503_9_gram1690_run16 : Option (Grid 11) := box17503_9_gram1690_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1690_run16_eq : (box17503_9_gram1690_run8.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3)) = box17503_9_gram1690_run16 := by decide +kernel

private def box17503_9_gram1690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1690_run16.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a591a43294a251))).map Grid.toRows)
private def box17503_9_gram1690_run24 : Option (Grid 11) := box17503_9_gram1690_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1690_run24_eq : (box17503_9_gram1690_run16.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a591a43294a251)) = box17503_9_gram1690_run24 := by decide +kernel

private theorem box17503_9_gram1690_run : box17503_9_gram1689_left.bind (run row17503Orientation.signs 32 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3a293a9434381a251215064a995a893a851a850a8a94384a1a3814381a0818031) = box17503_9_gram1690_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3a293a9434381a251215064a995a893a851a850a8a94384a1a3814381a0818031 box17503_9_gram1690_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3a293a9434381a251215064a995a893a8 box17503_9_gram1690_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3 box17503_9_gram1690_run16_eq (box17503_9_gram1690_run24_eq)))

def box17503_9_gram1690 : Tree 11 := .close 32 0x321021a992a8a29882a591a43294a25142512130321032a8429682a5829592a3a293a9434381a251215064a995a893a851a850a8a94384a1a3814381a0818031
private theorem box17503_9_gram1690_checked : box17503_9_gram1690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1689_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1690_run (by decide +kernel)

private def box17503_9_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1689_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_9_gram1691_run0 : Option (Grid 11) := box17503_9_gram1691_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1691_run0_eq : (box17503_9_gram1689_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_9_gram1691_run0 := by decide +kernel

private theorem box17503_9_gram1691_run : box17503_9_gram1689_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_9_gram1691_run0 :=
  box17503_9_gram1691_run0_eq

def box17503_9_gram1691 : Tree 11 := .close 1 0x8051
private theorem box17503_9_gram1691_checked : box17503_9_gram1691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1689_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1691_run (by decide +kernel)

def box17503_9_gram1689 : Tree 11 := .split 18 0x503193a853a884a551a4954354a14381a941a31093a853a891a851a891a484a1a081a941 1 8 (186321595754437) box17503_9_gram1690 box17503_9_gram1691
private theorem box17503_9_gram1689_checked : box17503_9_gram1689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1688_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1689_run box17503_9_gram1689_left_eq box17503_9_gram1689_right_eq box17503_9_gram1690_checked box17503_9_gram1691_checked

private def box17503_9_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1688_right.bind (run row17503Orientation.signs 8 0x503193a884a551a454a1a94153a851a8))).map Grid.toRows)
private def box17503_9_gram1692_run0 : Option (Grid 11) := box17503_9_gram1692_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1692_run0_eq : (box17503_9_gram1688_right.bind (run row17503Orientation.signs 8 0x503193a884a551a454a1a94153a851a8)) = box17503_9_gram1692_run0 := by decide +kernel

private theorem box17503_9_gram1692_run : box17503_9_gram1688_right.bind (run row17503Orientation.signs 8 0x503193a884a551a454a1a94153a851a8) = box17503_9_gram1692_run0 :=
  box17503_9_gram1692_run0_eq

private def box17503_9_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1692_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1692_left : Option (Grid 11) := box17503_9_gram1692_leftRows.map Grid.ofRows
private theorem box17503_9_gram1692_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1692_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1692_left := by decide +kernel

private def box17503_9_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1692_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1692_right : Option (Grid 11) := box17503_9_gram1692_rightRows.map Grid.ofRows
private theorem box17503_9_gram1692_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1692_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1692_right := by decide +kernel

private def box17503_9_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1692_left.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543904354a14381a251215093a851a8a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_9_gram1693_run0 : Option (Grid 11) := box17503_9_gram1693_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1693_run0_eq : (box17503_9_gram1692_left.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543904354a14381a251215093a851a8a94384a140a1a3814381a081508190318031)) = box17503_9_gram1693_run0 := by decide +kernel

private def box17503_9_gram1693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1693_run0.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543904354a14381a251215093a851a8a943))).map Grid.toRows)
private def box17503_9_gram1693_run8 : Option (Grid 11) := box17503_9_gram1693_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1693_run8_eq : (box17503_9_gram1693_run0.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543904354a14381a251215093a851a8a943)) = box17503_9_gram1693_run8 := by decide +kernel

private def box17503_9_gram1693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1693_run8.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543))).map Grid.toRows)
private def box17503_9_gram1693_run16 : Option (Grid 11) := box17503_9_gram1693_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1693_run16_eq : (box17503_9_gram1693_run8.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543)) = box17503_9_gram1693_run16 := by decide +kernel

private def box17503_9_gram1693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1693_run16.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381a2518490918021509130509882959052))).map Grid.toRows)
private def box17503_9_gram1693_run24 : Option (Grid 11) := box17503_9_gram1693_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1693_run24_eq : (box17503_9_gram1693_run16.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381a2518490918021509130509882959052)) = box17503_9_gram1693_run24 := by decide +kernel

private def box17503_9_gram1693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1693_run24.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381))).map Grid.toRows)
private def box17503_9_gram1693_run32 : Option (Grid 11) := box17503_9_gram1693_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1693_run32_eq : (box17503_9_gram1693_run24.bind (run row17503Orientation.signs 8 0x312032a921a992a8a29882a591a492a3a9434381)) = box17503_9_gram1693_run32 := by decide +kernel

private def box17503_9_gram1693_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1693_run32.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_9_gram1693_run40 : Option (Grid 11) := box17503_9_gram1693_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1693_run40_eq : (box17503_9_gram1693_run32.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_9_gram1693_run40 := by decide +kernel

private theorem box17503_9_gram1693_run : box17503_9_gram1692_left.bind (run row17503Orientation.signs 42 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543904354a14381a251215093a851a8a94384a140a1a3814381a081508190318031) = box17503_9_gram1693_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543904354a14381a251215093a851a8a94384a140a1a3814381a081508190318031 box17503_9_gram1693_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543904354a14381a251215093a851a8a943 box17503_9_gram1693_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543 box17503_9_gram1693_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a992a8a29882a591a492a3a9434381a2518490918021509130509882959052 box17503_9_gram1693_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a992a8a29882a591a492a3a9434381 box17503_9_gram1693_run32_eq (box17503_9_gram1693_run40_eq)))))

def box17503_9_gram1693 : Tree 11 := .close 42 0x312032a921a992a8a29882a591a492a3a9434381a25184909180215091305098829590525081503195a893a851a492a3a9439543904354a14381a251215093a851a8a94384a140a1a3814381a081508190318031
private theorem box17503_9_gram1693_checked : box17503_9_gram1693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1692_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1693_run (by decide +kernel)

private def box17503_9_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1692_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_9_gram1694_run0 : Option (Grid 11) := box17503_9_gram1694_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1694_run0_eq : (box17503_9_gram1692_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_9_gram1694_run0 := by decide +kernel

private theorem box17503_9_gram1694_run : box17503_9_gram1692_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_9_gram1694_run0 :=
  box17503_9_gram1694_run0_eq

def box17503_9_gram1694 : Tree 11 := .close 1 0x8051
private theorem box17503_9_gram1694_checked : box17503_9_gram1694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1692_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1694_run (by decide +kernel)

def box17503_9_gram1692 : Tree 11 := .split 8 0x503193a884a551a454a1a94153a851a8 1 8 (186321595754437) box17503_9_gram1693 box17503_9_gram1694
private theorem box17503_9_gram1692_checked : box17503_9_gram1692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1688_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1692_run box17503_9_gram1692_left_eq box17503_9_gram1692_right_eq box17503_9_gram1693_checked box17503_9_gram1694_checked

def box17503_9_gram1688 : Tree 11 := .split 8 0x84a551a454a191a451a451a8a371a031 8 10 (-35052199176745) box17503_9_gram1689 box17503_9_gram1692
private theorem box17503_9_gram1688_checked : box17503_9_gram1688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1676_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1688_run box17503_9_gram1688_left_eq box17503_9_gram1688_right_eq box17503_9_gram1689_checked box17503_9_gram1692_checked

def box17503_9_gram1676 : Tree 11 := .split 2 0x938191a8 1 10 (160793880264098) box17503_9_gram1677 box17503_9_gram1688
private theorem box17503_9_gram1676_checked : box17503_9_gram1676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1658_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1676_run box17503_9_gram1676_left_eq box17503_9_gram1676_right_eq box17503_9_gram1677_checked box17503_9_gram1688_checked

def box17503_9_gram1658 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram1659 box17503_9_gram1676
theorem box17503_9_gram1658_checked : box17503_9_gram1658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1657_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1658_run box17503_9_gram1658_left_eq box17503_9_gram1658_right_eq box17503_9_gram1659_checked box17503_9_gram1676_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
