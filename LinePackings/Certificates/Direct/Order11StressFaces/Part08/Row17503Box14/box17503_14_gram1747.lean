module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1733_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_14_gram1747_run0 : Option (Grid 11) := box17503_14_gram1747_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1747_run0_eq : (box17503_14_gram1733_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram1747_run0 := by decide +kernel

private theorem box17503_14_gram1747_run : box17503_14_gram1733_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_14_gram1747_run0 :=
  box17503_14_gram1747_run0_eq

private def box17503_14_gram1747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1747_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1747_left : Option (Grid 11) := box17503_14_gram1747_leftRows.map Grid.ofRows
private theorem box17503_14_gram1747_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1747_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram1747_left := by decide +kernel

private def box17503_14_gram1747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1747_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1747_right : Option (Grid 11) := box17503_14_gram1747_rightRows.map Grid.ofRows
private theorem box17503_14_gram1747_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1747_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram1747_right := by decide +kernel

private def box17503_14_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1747_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_14_gram1748_run0 : Option (Grid 11) := box17503_14_gram1748_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1748_run0_eq : (box17503_14_gram1747_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_14_gram1748_run0 := by decide +kernel

private theorem box17503_14_gram1748_run : box17503_14_gram1747_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_14_gram1748_run0 :=
  box17503_14_gram1748_run0_eq

private def box17503_14_gram1748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1748_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1748_left : Option (Grid 11) := box17503_14_gram1748_leftRows.map Grid.ofRows
private theorem box17503_14_gram1748_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1748_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1748_left := by decide +kernel

private def box17503_14_gram1748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1748_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1748_right : Option (Grid 11) := box17503_14_gram1748_rightRows.map Grid.ofRows
private theorem box17503_14_gram1748_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1748_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1748_right := by decide +kernel

private def box17503_14_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1748_left.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1749_run0 : Option (Grid 11) := box17503_14_gram1749_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1749_run0_eq : (box17503_14_gram1748_left.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031)) = box17503_14_gram1749_run0 := by decide +kernel

private def box17503_14_gram1749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1749_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0954354a1))).map Grid.toRows)
private def box17503_14_gram1749_run8 : Option (Grid 11) := box17503_14_gram1749_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1749_run8_eq : (box17503_14_gram1749_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0954354a1)) = box17503_14_gram1749_run8 := by decide +kernel

private def box17503_14_gram1749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1749_run8.bind (run row17503Orientation.signs 2 0x93a8a285))).map Grid.toRows)
private def box17503_14_gram1749_run16 : Option (Grid 11) := box17503_14_gram1749_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1749_run16_eq : (box17503_14_gram1749_run8.bind (run row17503Orientation.signs 2 0x93a8a285)) = box17503_14_gram1749_run16 := by decide +kernel

private theorem box17503_14_gram1749_run : box17503_14_gram1748_left.bind (run row17503Orientation.signs 18 0x93a8a285a94382a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031) = box17503_14_gram1749_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a285a94382a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031 box17503_14_gram1749_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a285a94382a093a8a285a94382a0954354a1 box17503_14_gram1749_run8_eq (box17503_14_gram1749_run16_eq))

private def box17503_14_gram1749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1749_run16 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1749_left : Option (Grid 11) := box17503_14_gram1749_leftRows.map Grid.ofRows
private theorem box17503_14_gram1749_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1749_run16 0 0 1 10 (145188335813993) false = box17503_14_gram1749_left := by decide +kernel

private def box17503_14_gram1749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1749_run16 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1749_right : Option (Grid 11) := box17503_14_gram1749_rightRows.map Grid.ofRows
private theorem box17503_14_gram1749_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1749_run16 0 0 1 10 (145188335813993) true = box17503_14_gram1749_right := by decide +kernel

private def box17503_14_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1749_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a943438182a021a050a8918484a140a1a081))).map Grid.toRows)
private def box17503_14_gram1750_run0 : Option (Grid 11) := box17503_14_gram1750_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1750_run0_eq : (box17503_14_gram1749_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a285a943438182a021a050a8918484a140a1a081)) = box17503_14_gram1750_run0 := by decide +kernel

private def box17503_14_gram1750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1750_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a285a943))).map Grid.toRows)
private def box17503_14_gram1750_run8 : Option (Grid 11) := box17503_14_gram1750_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1750_run8_eq : (box17503_14_gram1750_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a285a943)) = box17503_14_gram1750_run8 := by decide +kernel

private theorem box17503_14_gram1750_run : box17503_14_gram1749_left.bind (run row17503Orientation.signs 14 0x809490a2905292a1a285a943438182a021a050a8918484a140a1a081) = box17503_14_gram1750_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a285a943438182a021a050a8918484a140a1a081 box17503_14_gram1750_run0_eq (box17503_14_gram1750_run8_eq)

def box17503_14_gram1750 : Tree 11 := .close 14 0x809490a2905292a1a285a943438182a021a050a8918484a140a1a081
private theorem box17503_14_gram1750_checked : box17503_14_gram1750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1749_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1750_run (by decide +kernel)

private def box17503_14_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1749_right.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a943905295a893a8a2859285a943438182a095a893a850a89084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1751_run0 : Option (Grid 11) := box17503_14_gram1751_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1751_run0_eq : (box17503_14_gram1749_right.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a943905295a893a8a2859285a943438182a095a893a850a89084a94384a140a1a381a081)) = box17503_14_gram1751_run0 := by decide +kernel

private def box17503_14_gram1751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1751_run0.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a943905295a893a8a2859285a943438182a095a8))).map Grid.toRows)
private def box17503_14_gram1751_run8 : Option (Grid 11) := box17503_14_gram1751_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1751_run8_eq : (box17503_14_gram1751_run0.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a943905295a893a8a2859285a943438182a095a8)) = box17503_14_gram1751_run8 := by decide +kernel

private def box17503_14_gram1751_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1751_run8.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a9439052))).map Grid.toRows)
private def box17503_14_gram1751_run16 : Option (Grid 11) := box17503_14_gram1751_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1751_run16_eq : (box17503_14_gram1751_run8.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a9439052)) = box17503_14_gram1751_run16 := by decide +kernel

private def box17503_14_gram1751_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1751_run16.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a9418490))).map Grid.toRows)
private def box17503_14_gram1751_run24 : Option (Grid 11) := box17503_14_gram1751_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1751_run24_eq : (box17503_14_gram1751_run16.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a9418490)) = box17503_14_gram1751_run24 := by decide +kernel

private def box17503_14_gram1751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1751_run24.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198))).map Grid.toRows)
private def box17503_14_gram1751_run32 : Option (Grid 11) := box17503_14_gram1751_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1751_run32_eq : (box17503_14_gram1751_run24.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198)) = box17503_14_gram1751_run32 := by decide +kernel

private def box17503_14_gram1751_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1751_run32.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a0418490))).map Grid.toRows)
private def box17503_14_gram1751_run40 : Option (Grid 11) := box17503_14_gram1751_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1751_run40_eq : (box17503_14_gram1751_run32.bind (run row17503Orientation.signs 8 0x205442935043509254a192a142a190a140a14381a941a0418490)) = box17503_14_gram1751_run40 := by decide +kernel

private def box17503_14_gram1751_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1751_run40.bind (run row17503Orientation.signs 5 0x205442935043509254a1))).map Grid.toRows)
private def box17503_14_gram1751_run48 : Option (Grid 11) := box17503_14_gram1751_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1751_run48_eq : (box17503_14_gram1751_run40.bind (run row17503Orientation.signs 5 0x205442935043509254a1)) = box17503_14_gram1751_run48 := by decide +kernel

private theorem box17503_14_gram1751_run : box17503_14_gram1749_right.bind (run row17503Orientation.signs 53 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a943905295a893a8a2859285a943438182a095a893a850a89084a94384a140a1a381a081) = box17503_14_gram1751_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a943905295a893a8a2859285a943438182a095a893a850a89084a94384a140a1a381a081 box17503_14_gram1751_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a943905295a893a8a2859285a943438182a095a8 box17503_14_gram1751_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a9439052 box17503_14_gram1751_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a9418490 box17503_14_gram1751_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198 box17503_14_gram1751_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x205442935043509254a192a142a190a140a14381a941a0418490 box17503_14_gram1751_run40_eq (box17503_14_gram1751_run48_eq))))))

def box17503_14_gram1751 : Tree 11 := .close 53 0x205442935043509254a192a142a190a140a14381a941a041849032402130321032a993a8a29842985198409882959285918490524251a94184909180213032a995a8928591a4a943905295a893a8a2859285a943438182a095a893a850a89084a94384a140a1a381a081
private theorem box17503_14_gram1751_checked : box17503_14_gram1751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1749_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1751_run (by decide +kernel)

def box17503_14_gram1749 : Tree 11 := .split 18 0x93a8a285a94382a093a8a285a94382a0954354a14381a25153a851a884a1a381a0818031 1 10 (145188335813993) box17503_14_gram1750 box17503_14_gram1751
private theorem box17503_14_gram1749_checked : box17503_14_gram1749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1748_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1749_run box17503_14_gram1749_left_eq box17503_14_gram1749_right_eq box17503_14_gram1750_checked box17503_14_gram1751_checked

private def box17503_14_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1748_right.bind (run row17503Orientation.signs 8 0x954354a153a851a8a3819381438184318031))).map Grid.toRows)
private def box17503_14_gram1752_run0 : Option (Grid 11) := box17503_14_gram1752_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1752_run0_eq : (box17503_14_gram1748_right.bind (run row17503Orientation.signs 8 0x954354a153a851a8a3819381438184318031)) = box17503_14_gram1752_run0 := by decide +kernel

private def box17503_14_gram1752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1752_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_14_gram1752_run8 : Option (Grid 11) := box17503_14_gram1752_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1752_run8_eq : (box17503_14_gram1752_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_14_gram1752_run8 := by decide +kernel

private theorem box17503_14_gram1752_run : box17503_14_gram1748_right.bind (run row17503Orientation.signs 9 0x954354a153a851a8a3819381438184318031) = box17503_14_gram1752_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a153a851a8a3819381438184318031 box17503_14_gram1752_run0_eq (box17503_14_gram1752_run8_eq)

private def box17503_14_gram1752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1752_run8 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1752_left : Option (Grid 11) := box17503_14_gram1752_leftRows.map Grid.ofRows
private theorem box17503_14_gram1752_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1752_run8 0 0 1 10 (145188335813993) false = box17503_14_gram1752_left := by decide +kernel

private def box17503_14_gram1752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1752_run8 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1752_right : Option (Grid 11) := box17503_14_gram1752_rightRows.map Grid.ofRows
private theorem box17503_14_gram1752_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1752_run8 0 0 1 10 (145188335813993) true = box17503_14_gram1752_right := by decide +kernel

private def box17503_14_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1752_left.bind (run row17503Orientation.signs 8 0x82a08295a285928582a095a8a285a94382a093a8a94393a8a943a25193a8a943438151a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1753_run0 : Option (Grid 11) := box17503_14_gram1753_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1753_run0_eq : (box17503_14_gram1752_left.bind (run row17503Orientation.signs 8 0x82a08295a285928582a095a8a285a94382a093a8a94393a8a943a25193a8a943438151a884a1a381a081)) = box17503_14_gram1753_run0 := by decide +kernel

private def box17503_14_gram1753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1753_run0.bind (run row17503Orientation.signs 8 0x82a08295a285928582a095a8a285a94382a093a8a94393a8a943))).map Grid.toRows)
private def box17503_14_gram1753_run8 : Option (Grid 11) := box17503_14_gram1753_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1753_run8_eq : (box17503_14_gram1753_run0.bind (run row17503Orientation.signs 8 0x82a08295a285928582a095a8a285a94382a093a8a94393a8a943)) = box17503_14_gram1753_run8 := by decide +kernel

private def box17503_14_gram1753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1753_run8.bind (run row17503Orientation.signs 5 0x82a08295a285928582a0))).map Grid.toRows)
private def box17503_14_gram1753_run16 : Option (Grid 11) := box17503_14_gram1753_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1753_run16_eq : (box17503_14_gram1753_run8.bind (run row17503Orientation.signs 5 0x82a08295a285928582a0)) = box17503_14_gram1753_run16 := by decide +kernel

private theorem box17503_14_gram1753_run : box17503_14_gram1752_left.bind (run row17503Orientation.signs 21 0x82a08295a285928582a095a8a285a94382a093a8a94393a8a943a25193a8a943438151a884a1a381a081) = box17503_14_gram1753_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x82a08295a285928582a095a8a285a94382a093a8a94393a8a943a25193a8a943438151a884a1a381a081 box17503_14_gram1753_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x82a08295a285928582a095a8a285a94382a093a8a94393a8a943 box17503_14_gram1753_run8_eq (box17503_14_gram1753_run16_eq))

private def box17503_14_gram1753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1753_run16 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1753_left : Option (Grid 11) := box17503_14_gram1753_leftRows.map Grid.ofRows
private theorem box17503_14_gram1753_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1753_run16 0 0 8 10 (-71218503672276) false = box17503_14_gram1753_left := by decide +kernel

private def box17503_14_gram1753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1753_run16 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1753_right : Option (Grid 11) := box17503_14_gram1753_rightRows.map Grid.ofRows
private theorem box17503_14_gram1753_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1753_run16 0 0 8 10 (-71218503672276) true = box17503_14_gram1753_right := by decide +kernel

private def box17503_14_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1753_left.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043504354a14381a25182a021a095a893a853a851a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1754_run0 : Option (Grid 11) := box17503_14_gram1754_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1754_run0_eq : (box17503_14_gram1753_left.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043504354a14381a25182a021a095a893a853a851a8a285a94384a140a1a381a081)) = box17503_14_gram1754_run0 := by decide +kernel

private def box17503_14_gram1754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1754_run0.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043504354a14381a25182a021a095a893a8))).map Grid.toRows)
private def box17503_14_gram1754_run8 : Option (Grid 11) := box17503_14_gram1754_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1754_run8_eq : (box17503_14_gram1754_run0.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043504354a14381a25182a021a095a893a8)) = box17503_14_gram1754_run8 := by decide +kernel

private def box17503_14_gram1754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1754_run8.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043))).map Grid.toRows)
private def box17503_14_gram1754_run16 : Option (Grid 11) := box17503_14_gram1754_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1754_run16_eq : (box17503_14_gram1754_run8.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043)) = box17503_14_gram1754_run16 := by decide +kernel

private def box17503_14_gram1754_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1754_run16.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a2514251))).map Grid.toRows)
private def box17503_14_gram1754_run24 : Option (Grid 11) := box17503_14_gram1754_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1754_run24_eq : (box17503_14_gram1754_run16.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a2514251)) = box17503_14_gram1754_run24 := by decide +kernel

private def box17503_14_gram1754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1754_run24.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8))).map Grid.toRows)
private def box17503_14_gram1754_run32 : Option (Grid 11) := box17503_14_gram1754_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1754_run32_eq : (box17503_14_gram1754_run24.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8)) = box17503_14_gram1754_run32 := by decide +kernel

private def box17503_14_gram1754_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1754_run32.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490))).map Grid.toRows)
private def box17503_14_gram1754_run40 : Option (Grid 11) := box17503_14_gram1754_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1754_run40_eq : (box17503_14_gram1754_run32.bind (run row17503Orientation.signs 8 0x20544293509292a190a14381a941a04150218490)) = box17503_14_gram1754_run40 := by decide +kernel

private def box17503_14_gram1754_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1754_run40.bind (run row17503Orientation.signs 2 0x20544293))).map Grid.toRows)
private def box17503_14_gram1754_run48 : Option (Grid 11) := box17503_14_gram1754_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1754_run48_eq : (box17503_14_gram1754_run40.bind (run row17503Orientation.signs 2 0x20544293)) = box17503_14_gram1754_run48 := by decide +kernel

private theorem box17503_14_gram1754_run : box17503_14_gram1753_left.bind (run row17503Orientation.signs 50 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043504354a14381a25182a021a095a893a853a851a8a285a94384a140a1a381a081) = box17503_14_gram1754_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043504354a14381a25182a021a095a893a853a851a8a285a94384a140a1a381a081 box17503_14_gram1754_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043504354a14381a25182a021a095a893a8 box17503_14_gram1754_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043 box17503_14_gram1754_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a2514251 box17503_14_gram1754_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8 box17503_14_gram1754_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x20544293509292a190a14381a941a04150218490 box17503_14_gram1754_run40_eq (box17503_14_gram1754_run48_eq))))))

def box17503_14_gram1754 : Tree 11 := .close 50 0x20544293509292a190a14381a941a04150218490a280918091302130321082a993a832a8409882a58295a285905292a1a251425150212130321095a832a88295a9439043504354a14381a25182a021a095a893a853a851a8a285a94384a140a1a381a081
private theorem box17503_14_gram1754_checked : box17503_14_gram1754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1753_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1754_run (by decide +kernel)

private def box17503_14_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1753_right.bind (run row17503Orientation.signs 8 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381a251425182a021a095a893a851a850a8a2859184a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1755_run0 : Option (Grid 11) := box17503_14_gram1755_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1755_run0_eq : (box17503_14_gram1753_right.bind (run row17503Orientation.signs 8 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381a251425182a021a095a893a851a850a8a2859184a94384a140a1a381a08182a0)) = box17503_14_gram1755_run0 := by decide +kernel

private def box17503_14_gram1755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1755_run0.bind (run row17503Orientation.signs 8 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381a251425182a021a095a893a851a850a8))).map Grid.toRows)
private def box17503_14_gram1755_run8 : Option (Grid 11) := box17503_14_gram1755_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1755_run8_eq : (box17503_14_gram1755_run0.bind (run row17503Orientation.signs 8 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381a251425182a021a095a893a851a850a8)) = box17503_14_gram1755_run8 := by decide +kernel

private def box17503_14_gram1755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1755_run8.bind (run row17503Orientation.signs 8 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381))).map Grid.toRows)
private def box17503_14_gram1755_run16 : Option (Grid 11) := box17503_14_gram1755_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1755_run16_eq : (box17503_14_gram1755_run8.bind (run row17503Orientation.signs 8 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381)) = box17503_14_gram1755_run16 := by decide +kernel

private def box17503_14_gram1755_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1755_run16.bind (run row17503Orientation.signs 8 0x439292a1a280428091802180824032404230213082a932a993a842984098))).map Grid.toRows)
private def box17503_14_gram1755_run24 : Option (Grid 11) := box17503_14_gram1755_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1755_run24_eq : (box17503_14_gram1755_run16.bind (run row17503Orientation.signs 8 0x439292a1a280428091802180824032404230213082a932a993a842984098)) = box17503_14_gram1755_run24 := by decide +kernel

private def box17503_14_gram1755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1755_run24.bind (run row17503Orientation.signs 7 0x439292a1a2804280918021808240))).map Grid.toRows)
private def box17503_14_gram1755_run32 : Option (Grid 11) := box17503_14_gram1755_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1755_run32_eq : (box17503_14_gram1755_run24.bind (run row17503Orientation.signs 7 0x439292a1a2804280918021808240)) = box17503_14_gram1755_run32 := by decide +kernel

private theorem box17503_14_gram1755_run : box17503_14_gram1753_right.bind (run row17503Orientation.signs 39 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381a251425182a021a095a893a851a850a8a2859184a94384a140a1a381a08182a0) = box17503_14_gram1755_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381a251425182a021a095a893a851a850a8a2859184a94384a140a1a381a08182a0 box17503_14_gram1755_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381a251425182a021a095a893a851a850a8 box17503_14_gram1755_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381 box17503_14_gram1755_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x439292a1a280428091802180824032404230213082a932a993a842984098 box17503_14_gram1755_run24_eq (box17503_14_gram1755_run32_eq))))

def box17503_14_gram1755 : Tree 11 := .close 39 0x439292a1a280428091802180824032404230213082a932a993a8429840988295a2859285a9439043905292a14381a251425182a021a095a893a851a850a8a2859184a94384a140a1a381a08182a0
private theorem box17503_14_gram1755_checked : box17503_14_gram1755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1753_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1755_run (by decide +kernel)

def box17503_14_gram1753 : Tree 11 := .split 21 0x82a08295a285928582a095a8a285a94382a093a8a94393a8a943a25193a8a943438151a884a1a381a081 8 10 (-71218503672276) box17503_14_gram1754 box17503_14_gram1755
private theorem box17503_14_gram1753_checked : box17503_14_gram1753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1752_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1753_run box17503_14_gram1753_left_eq box17503_14_gram1753_right_eq box17503_14_gram1754_checked box17503_14_gram1755_checked

private def box17503_14_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1752_right.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a94321a0a25121a093a891a451a4a94354a14381a25191a851a851a484a1a381a081))).map Grid.toRows)
private def box17503_14_gram1756_run0 : Option (Grid 11) := box17503_14_gram1756_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1756_run0_eq : (box17503_14_gram1752_right.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a94321a0a25121a093a891a451a4a94354a14381a25191a851a851a484a1a381a081)) = box17503_14_gram1756_run0 := by decide +kernel

private def box17503_14_gram1756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1756_run0.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a94321a0a25121a093a891a451a4a94354a1))).map Grid.toRows)
private def box17503_14_gram1756_run8 : Option (Grid 11) := box17503_14_gram1756_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1756_run8_eq : (box17503_14_gram1756_run0.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a94321a0a25121a093a891a451a4a94354a1)) = box17503_14_gram1756_run8 := by decide +kernel

private def box17503_14_gram1756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1756_run8.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a943))).map Grid.toRows)
private def box17503_14_gram1756_run16 : Option (Grid 11) := box17503_14_gram1756_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1756_run16_eq : (box17503_14_gram1756_run8.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a943)) = box17503_14_gram1756_run16 := by decide +kernel

private def box17503_14_gram1756_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1756_run16.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a943))).map Grid.toRows)
private def box17503_14_gram1756_run24 : Option (Grid 11) := box17503_14_gram1756_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1756_run24_eq : (box17503_14_gram1756_run16.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a943)) = box17503_14_gram1756_run24 := by decide +kernel

private def box17503_14_gram1756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1756_run24.bind (run row17503Orientation.signs 7 0xa25121a0a285a25121a08295a285))).map Grid.toRows)
private def box17503_14_gram1756_run32 : Option (Grid 11) := box17503_14_gram1756_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1756_run32_eq : (box17503_14_gram1756_run24.bind (run row17503Orientation.signs 7 0xa25121a0a285a25121a08295a285)) = box17503_14_gram1756_run32 := by decide +kernel

private theorem box17503_14_gram1756_run : box17503_14_gram1752_right.bind (run row17503Orientation.signs 39 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a94321a0a25121a093a891a451a4a94354a14381a25191a851a851a484a1a381a081) = box17503_14_gram1756_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a94321a0a25121a093a891a451a4a94354a14381a25191a851a851a484a1a381a081 box17503_14_gram1756_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a94321a0a25121a093a891a451a4a94354a1 box17503_14_gram1756_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a943 box17503_14_gram1756_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a943 box17503_14_gram1756_run24_eq (box17503_14_gram1756_run32_eq))))

private def box17503_14_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1756_run32 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1756_left : Option (Grid 11) := box17503_14_gram1756_leftRows.map Grid.ofRows
private theorem box17503_14_gram1756_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1756_run32 0 0 8 10 (-71218503672276) false = box17503_14_gram1756_left := by decide +kernel

private def box17503_14_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1756_run32 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1756_right : Option (Grid 11) := box17503_14_gram1756_rightRows.map Grid.ofRows
private theorem box17503_14_gram1756_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1756_run32 0 0 8 10 (-71218503672276) true = box17503_14_gram1756_right := by decide +kernel

private def box17503_14_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1756_left.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a143819081a25121a064a997a895a893a891a851a850a8a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1757_run0 : Option (Grid 11) := box17503_14_gram1757_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1757_run0_eq : (box17503_14_gram1756_left.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a143819081a25121a064a997a895a893a891a851a850a8a94387a184a140a1a381a081)) = box17503_14_gram1757_run0 := by decide +kernel

private def box17503_14_gram1757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1757_run0.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a143819081a25121a064a997a895a893a891a8))).map Grid.toRows)
private def box17503_14_gram1757_run8 : Option (Grid 11) := box17503_14_gram1757_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1757_run8_eq : (box17503_14_gram1757_run0.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a143819081a25121a064a997a895a893a891a8)) = box17503_14_gram1757_run8 := by decide +kernel

private def box17503_14_gram1757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1757_run8.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a14381))).map Grid.toRows)
private def box17503_14_gram1757_run16 : Option (Grid 11) := box17503_14_gram1757_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1757_run16_eq : (box17503_14_gram1757_run8.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a14381)) = box17503_14_gram1757_run16 := by decide +kernel

private def box17503_14_gram1757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1757_run16.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5))).map Grid.toRows)
private def box17503_14_gram1757_run24 : Option (Grid 11) := box17503_14_gram1757_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1757_run24_eq : (box17503_14_gram1757_run16.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5)) = box17503_14_gram1757_run24 := by decide +kernel

private def box17503_14_gram1757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1757_run24.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130))).map Grid.toRows)
private def box17503_14_gram1757_run32 : Option (Grid 11) := box17503_14_gram1757_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1757_run32_eq : (box17503_14_gram1757_run24.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130)) = box17503_14_gram1757_run32 := by decide +kernel

private def box17503_14_gram1757_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1757_run32.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296))).map Grid.toRows)
private def box17503_14_gram1757_run40 : Option (Grid 11) := box17503_14_gram1757_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1757_run40_eq : (box17503_14_gram1757_run32.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296)) = box17503_14_gram1757_run40 := by decide +kernel

private def box17503_14_gram1757_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1757_run40.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a25182316521502184909180))).map Grid.toRows)
private def box17503_14_gram1757_run48 : Option (Grid 11) := box17503_14_gram1757_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1757_run48_eq : (box17503_14_gram1757_run40.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a142a19081a25182316521502184909180)) = box17503_14_gram1757_run48 := by decide +kernel

private def box17503_14_gram1757_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1757_run48.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a1))).map Grid.toRows)
private def box17503_14_gram1757_run56 : Option (Grid 11) := box17503_14_gram1757_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1757_run56_eq : (box17503_14_gram1757_run48.bind (run row17503Orientation.signs 8 0x60546492609250926482865264529052605292a1)) = box17503_14_gram1757_run56 := by decide +kernel

private def box17503_14_gram1757_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1757_run56.bind (run row17503Orientation.signs 2 0x60546492))).map Grid.toRows)
private def box17503_14_gram1757_run64 : Option (Grid 11) := box17503_14_gram1757_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1757_run64_eq : (box17503_14_gram1757_run56.bind (run row17503Orientation.signs 2 0x60546492)) = box17503_14_gram1757_run64 := by decide +kernel

private theorem box17503_14_gram1757_run : box17503_14_gram1756_left.bind (run row17503Orientation.signs 66 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a143819081a25121a064a997a895a893a891a851a850a8a94387a184a140a1a381a081) = box17503_14_gram1757_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a143819081a25121a064a997a895a893a891a851a850a8a94387a184a140a1a381a081 box17503_14_gram1757_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a143819081a25121a064a997a895a893a891a8 box17503_14_gram1757_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a14381 box17503_14_gram1757_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5 box17503_14_gram1757_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130 box17503_14_gram1757_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296 box17503_14_gram1757_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x60546492609250926482865264529052605292a142a19081a25182316521502184909180 box17503_14_gram1757_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x60546492609250926482865264529052605292a1 box17503_14_gram1757_run56_eq (box17503_14_gram1757_run64_eq))))))))

def box17503_14_gram1757 : Tree 11 := .close 66 0x60546492609250926482865264529052605292a142a19081a2518231652150218490918021306120321082a932a8659850984296a9439052605292a1a251502164802130321095a893a832a8659886a7a69782a5829591a46194a943605254a192a143819081a25121a064a997a895a893a891a851a850a8a94387a184a140a1a381a081
private theorem box17503_14_gram1757_checked : box17503_14_gram1757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1756_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1757_run (by decide +kernel)

private def box17503_14_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1756_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a14381425182a021a095a893a851a850a8a285a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1758_run0 : Option (Grid 11) := box17503_14_gram1758_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1758_run0_eq : (box17503_14_gram1756_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a14381425182a021a095a893a851a850a8a285a94384a140a1a381a081a25121a0)) = box17503_14_gram1758_run0 := by decide +kernel

private def box17503_14_gram1758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1758_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a14381425182a021a095a893a851a850a8))).map Grid.toRows)
private def box17503_14_gram1758_run8 : Option (Grid 11) := box17503_14_gram1758_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1758_run8_eq : (box17503_14_gram1758_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a14381425182a021a095a893a851a850a8)) = box17503_14_gram1758_run8 := by decide +kernel

private def box17503_14_gram1758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1758_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a1))).map Grid.toRows)
private def box17503_14_gram1758_run16 : Option (Grid 11) := box17503_14_gram1758_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1758_run16_eq : (box17503_14_gram1758_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a1)) = box17503_14_gram1758_run16 := by decide +kernel

private def box17503_14_gram1758_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1758_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a8))).map Grid.toRows)
private def box17503_14_gram1758_run24 : Option (Grid 11) := box17503_14_gram1758_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1758_run24_eq : (box17503_14_gram1758_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a8)) = box17503_14_gram1758_run24 := by decide +kernel

private def box17503_14_gram1758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1758_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a9439052))).map Grid.toRows)
private def box17503_14_gram1758_run32 : Option (Grid 11) := box17503_14_gram1758_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1758_run32_eq : (box17503_14_gram1758_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28580944093a9439052)) = box17503_14_gram1758_run32 := by decide +kernel

private def box17503_14_gram1758_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1758_run32.bind (run row17503Orientation.signs 3 0x842084104210))).map Grid.toRows)
private def box17503_14_gram1758_run40 : Option (Grid 11) := box17503_14_gram1758_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1758_run40_eq : (box17503_14_gram1758_run32.bind (run row17503Orientation.signs 3 0x842084104210)) = box17503_14_gram1758_run40 := by decide +kernel

private theorem box17503_14_gram1758_run : box17503_14_gram1756_right.bind (run row17503Orientation.signs 43 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a14381425182a021a095a893a851a850a8a285a94384a140a1a381a081a25121a0) = box17503_14_gram1758_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a14381425182a021a095a893a851a850a8a285a94384a140a1a381a081a25121a0 box17503_14_gram1758_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a14381425182a021a095a893a851a850a8 box17503_14_gram1758_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a1 box17503_14_gram1758_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a8 box17503_14_gram1758_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x84208410421082a921a94098a28580944093a9439052 box17503_14_gram1758_run32_eq (box17503_14_gram1758_run40_eq)))))

def box17503_14_gram1758 : Tree 11 := .close 43 0x84208410421082a921a94098a28580944093a943905292a15021a280918042302130321093a832a88295a28591a4a9439043905292a14381425182a021a095a893a851a850a8a285a94384a140a1a381a081a25121a0
private theorem box17503_14_gram1758_checked : box17503_14_gram1758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1756_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1758_run (by decide +kernel)

def box17503_14_gram1756 : Tree 11 := .split 39 0xa25121a0a285a25121a08295a28592a1a25121a095a893a88295a285a94392a193a8829521a095a892a1a251a94321a0a25121a093a891a451a4a94354a14381a25191a851a851a484a1a381a081 8 10 (-71218503672276) box17503_14_gram1757 box17503_14_gram1758
private theorem box17503_14_gram1756_checked : box17503_14_gram1756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1752_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1756_run box17503_14_gram1756_left_eq box17503_14_gram1756_right_eq box17503_14_gram1757_checked box17503_14_gram1758_checked

def box17503_14_gram1752 : Tree 11 := .split 9 0x954354a153a851a8a3819381438184318031 1 10 (145188335813993) box17503_14_gram1753 box17503_14_gram1756
private theorem box17503_14_gram1752_checked : box17503_14_gram1752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1748_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1752_run box17503_14_gram1752_left_eq box17503_14_gram1752_right_eq box17503_14_gram1753_checked box17503_14_gram1756_checked

def box17503_14_gram1748 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (164730420639040) box17503_14_gram1749 box17503_14_gram1752
private theorem box17503_14_gram1748_checked : box17503_14_gram1748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1747_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1748_run box17503_14_gram1748_left_eq box17503_14_gram1748_right_eq box17503_14_gram1749_checked box17503_14_gram1752_checked

private def box17503_14_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1747_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_14_gram1759_run0 : Option (Grid 11) := box17503_14_gram1759_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1759_run0_eq : (box17503_14_gram1747_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_14_gram1759_run0 := by decide +kernel

private theorem box17503_14_gram1759_run : box17503_14_gram1747_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_14_gram1759_run0 :=
  box17503_14_gram1759_run0_eq

private def box17503_14_gram1759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1759_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1759_left : Option (Grid 11) := box17503_14_gram1759_leftRows.map Grid.ofRows
private theorem box17503_14_gram1759_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1759_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1759_left := by decide +kernel

private def box17503_14_gram1759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1759_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1759_right : Option (Grid 11) := box17503_14_gram1759_rightRows.map Grid.ofRows
private theorem box17503_14_gram1759_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1759_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1759_right := by decide +kernel

private def box17503_14_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1759_left.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a285954382a093a8a285a94382a093a8a94354a1a98193814381a25153a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1760_run0 : Option (Grid 11) := box17503_14_gram1760_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1760_run0_eq : (box17503_14_gram1759_left.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a285954382a093a8a285a94382a093a8a94354a1a98193814381a25153a851a850a8918484a1a381a0818031)) = box17503_14_gram1760_run0 := by decide +kernel

private def box17503_14_gram1760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1760_run0.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a285954382a093a8a285a94382a093a8a94354a1a98193814381a251))).map Grid.toRows)
private def box17503_14_gram1760_run8 : Option (Grid 11) := box17503_14_gram1760_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1760_run8_eq : (box17503_14_gram1760_run0.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a285954382a093a8a285a94382a093a8a94354a1a98193814381a251)) = box17503_14_gram1760_run8 := by decide +kernel

private def box17503_14_gram1760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1760_run8.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a285954382a093a8a285a943))).map Grid.toRows)
private def box17503_14_gram1760_run16 : Option (Grid 11) := box17503_14_gram1760_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1760_run16_eq : (box17503_14_gram1760_run8.bind (run row17503Orientation.signs 8 0x8410409890524081928582a095a8a285954382a093a8a285a943)) = box17503_14_gram1760_run16 := by decide +kernel

private def box17503_14_gram1760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1760_run16.bind (run row17503Orientation.signs 5 0x84104098905240819285))).map Grid.toRows)
private def box17503_14_gram1760_run24 : Option (Grid 11) := box17503_14_gram1760_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1760_run24_eq : (box17503_14_gram1760_run16.bind (run row17503Orientation.signs 5 0x84104098905240819285)) = box17503_14_gram1760_run24 := by decide +kernel

private theorem box17503_14_gram1760_run : box17503_14_gram1759_left.bind (run row17503Orientation.signs 29 0x8410409890524081928582a095a8a285954382a093a8a285a94382a093a8a94354a1a98193814381a25153a851a850a8918484a1a381a0818031) = box17503_14_gram1760_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8410409890524081928582a095a8a285954382a093a8a285a94382a093a8a94354a1a98193814381a25153a851a850a8918484a1a381a0818031 box17503_14_gram1760_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8410409890524081928582a095a8a285954382a093a8a285a94382a093a8a94354a1a98193814381a251 box17503_14_gram1760_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8410409890524081928582a095a8a285954382a093a8a285a943 box17503_14_gram1760_run16_eq (box17503_14_gram1760_run24_eq)))

def box17503_14_gram1760 : Tree 11 := .close 29 0x8410409890524081928582a095a8a285954382a093a8a285a94382a093a8a94354a1a98193814381a25153a851a850a8918484a1a381a0818031
private theorem box17503_14_gram1760_checked : box17503_14_gram1760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1759_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1760_run (by decide +kernel)

private def box17503_14_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1759_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438153a851a884a1a981a38193818031))).map Grid.toRows)
private def box17503_14_gram1761_run0 : Option (Grid 11) := box17503_14_gram1761_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1761_run0_eq : (box17503_14_gram1759_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a1438153a851a884a1a981a38193818031)) = box17503_14_gram1761_run0 := by decide +kernel

private def box17503_14_gram1761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1761_run0.bind (run row17503Orientation.signs 4 0x93a8a943954354a1))).map Grid.toRows)
private def box17503_14_gram1761_run8 : Option (Grid 11) := box17503_14_gram1761_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1761_run8_eq : (box17503_14_gram1761_run0.bind (run row17503Orientation.signs 4 0x93a8a943954354a1)) = box17503_14_gram1761_run8 := by decide +kernel

private theorem box17503_14_gram1761_run : box17503_14_gram1759_right.bind (run row17503Orientation.signs 12 0x93a8a943954354a1438153a851a884a1a981a38193818031) = box17503_14_gram1761_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a943954354a1438153a851a884a1a981a38193818031 box17503_14_gram1761_run0_eq (box17503_14_gram1761_run8_eq)

private def box17503_14_gram1761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1761_run8 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1761_left : Option (Grid 11) := box17503_14_gram1761_leftRows.map Grid.ofRows
private theorem box17503_14_gram1761_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1761_run8 0 0 1 10 (145188335813993) false = box17503_14_gram1761_left := by decide +kernel

private def box17503_14_gram1761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1761_run8 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1761_right : Option (Grid 11) := box17503_14_gram1761_rightRows.map Grid.ofRows
private theorem box17503_14_gram1761_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1761_run8 0 0 1 10 (145188335813993) true = box17503_14_gram1761_right := by decide +kernel

private def box17503_14_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1761_left.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943438182a093a850a884a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram1762_run0 : Option (Grid 11) := box17503_14_gram1762_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1762_run0_eq : (box17503_14_gram1761_left.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943438182a093a850a884a140a1a381a081a251)) = box17503_14_gram1762_run0 := by decide +kernel

private def box17503_14_gram1762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1762_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a9434381))).map Grid.toRows)
private def box17503_14_gram1762_run8 : Option (Grid 11) := box17503_14_gram1762_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1762_run8_eq : (box17503_14_gram1762_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a9434381)) = box17503_14_gram1762_run8 := by decide +kernel

private def box17503_14_gram1762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1762_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a285))).map Grid.toRows)
private def box17503_14_gram1762_run16 : Option (Grid 11) := box17503_14_gram1762_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1762_run16_eq : (box17503_14_gram1762_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a285)) = box17503_14_gram1762_run16 := by decide +kernel

private def box17503_14_gram1762_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1762_run16.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091409130409891849084905240a1a041))).map Grid.toRows)
private def box17503_14_gram1762_run24 : Option (Grid 11) := box17503_14_gram1762_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1762_run24_eq : (box17503_14_gram1762_run16.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a98091409130409891849084905240a1a041)) = box17503_14_gram1762_run24 := by decide +kernel

private def box17503_14_gram1762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1762_run24.bind (run row17503Orientation.signs 5 0x90a290a1a941a041a980))).map Grid.toRows)
private def box17503_14_gram1762_run32 : Option (Grid 11) := box17503_14_gram1762_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1762_run32_eq : (box17503_14_gram1762_run24.bind (run row17503Orientation.signs 5 0x90a290a1a941a041a980)) = box17503_14_gram1762_run32 := by decide +kernel

private theorem box17503_14_gram1762_run : box17503_14_gram1761_left.bind (run row17503Orientation.signs 37 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943438182a093a850a884a140a1a381a081a251) = box17503_14_gram1762_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943438182a093a850a884a140a1a381a081a251 box17503_14_gram1762_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a9434381 box17503_14_gram1762_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a285 box17503_14_gram1762_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x90a290a1a941a041a98091409130409891849084905240a1a041 box17503_14_gram1762_run24_eq (box17503_14_gram1762_run32_eq))))

def box17503_14_gram1762 : Tree 11 := .close 37 0x90a290a1a941a041a98091409130409891849084905240a1a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943438182a093a850a884a140a1a381a081a251
private theorem box17503_14_gram1762_checked : box17503_14_gram1762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1761_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1762_run (by decide +kernel)

private def box17503_14_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1761_right.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram1763_run0 : Option (Grid 11) := box17503_14_gram1763_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1763_run0_eq : (box17503_14_gram1761_right.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251)) = box17503_14_gram1763_run0 := by decide +kernel

private def box17503_14_gram1763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1763_run0.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8a285a943504354a1438182a093a853a8))).map Grid.toRows)
private def box17503_14_gram1763_run8 : Option (Grid 11) := box17503_14_gram1763_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1763_run8_eq : (box17503_14_gram1763_run0.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8a285a943504354a1438182a093a853a8)) = box17503_14_gram1763_run8 := by decide +kernel

private def box17503_14_gram1763_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1763_run8.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_14_gram1763_run16 : Option (Grid 11) := box17503_14_gram1763_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1763_run16_eq : (box17503_14_gram1763_run8.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8)) = box17503_14_gram1763_run16 := by decide +kernel

private def box17503_14_gram1763_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1763_run16.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a28592859052))).map Grid.toRows)
private def box17503_14_gram1763_run24 : Option (Grid 11) := box17503_14_gram1763_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1763_run24_eq : (box17503_14_gram1763_run16.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a28592859052)) = box17503_14_gram1763_run24 := by decide +kernel

private def box17503_14_gram1763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1763_run24.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a9435043))).map Grid.toRows)
private def box17503_14_gram1763_run32 : Option (Grid 11) := box17503_14_gram1763_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1763_run32_eq : (box17503_14_gram1763_run24.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a9435043)) = box17503_14_gram1763_run32 := by decide +kernel

private def box17503_14_gram1763_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1763_run32.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a94390524381))).map Grid.toRows)
private def box17503_14_gram1763_run40 : Option (Grid 11) := box17503_14_gram1763_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1763_run40_eq : (box17503_14_gram1763_run32.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a94390524381)) = box17503_14_gram1763_run40 := by decide +kernel

private def box17503_14_gram1763_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1763_run40.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a298))).map Grid.toRows)
private def box17503_14_gram1763_run48 : Option (Grid 11) := box17503_14_gram1763_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1763_run48_eq : (box17503_14_gram1763_run40.bind (run row17503Orientation.signs 8 0x321021a4325442934381425121a08490324032a993a8a298)) = box17503_14_gram1763_run48 := by decide +kernel

private def box17503_14_gram1763_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1763_run48.bind (run row17503Orientation.signs 4 0x321021a432544293))).map Grid.toRows)
private def box17503_14_gram1763_run56 : Option (Grid 11) := box17503_14_gram1763_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1763_run56_eq : (box17503_14_gram1763_run48.bind (run row17503Orientation.signs 4 0x321021a432544293)) = box17503_14_gram1763_run56 := by decide +kernel

private theorem box17503_14_gram1763_run : box17503_14_gram1761_right.bind (run row17503Orientation.signs 60 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251) = box17503_14_gram1763_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251 box17503_14_gram1763_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8a285a943504354a1438182a093a853a8 box17503_14_gram1763_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8 box17503_14_gram1763_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a28592859052 box17503_14_gram1763_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a9435043 box17503_14_gram1763_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a94390524381 box17503_14_gram1763_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a4325442934381425121a08490324032a993a8a298 box17503_14_gram1763_run48_eq (box17503_14_gram1763_run56_eq)))))))

def box17503_14_gram1763 : Tree 11 := .close 60 0x321021a4325442934381425121a08490324032a993a8a2984298a09840988295a285a9439052438182a0849095a893a8a2859285a94350439052438182a084908295a2859285905282a095a8a2859285a94382a095a893a8a285a943504354a1438182a093a853a851a850a8a94384a140a1a381a081a251
private theorem box17503_14_gram1763_checked : box17503_14_gram1763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1761_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1763_run (by decide +kernel)

def box17503_14_gram1761 : Tree 11 := .split 12 0x93a8a943954354a1438153a851a884a1a981a38193818031 1 10 (145188335813993) box17503_14_gram1762 box17503_14_gram1763
private theorem box17503_14_gram1761_checked : box17503_14_gram1761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1759_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1761_run box17503_14_gram1761_left_eq box17503_14_gram1761_right_eq box17503_14_gram1762_checked box17503_14_gram1763_checked

def box17503_14_gram1759 : Tree 11 := .split 3 0x9031938191a8 1 8 (164730420639040) box17503_14_gram1760 box17503_14_gram1761
private theorem box17503_14_gram1759_checked : box17503_14_gram1759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1747_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1759_run box17503_14_gram1759_left_eq box17503_14_gram1759_right_eq box17503_14_gram1760_checked box17503_14_gram1761_checked

def box17503_14_gram1747 : Tree 11 := .split 1 0x91a4 8 10 (-65054350993799) box17503_14_gram1748 box17503_14_gram1759
theorem box17503_14_gram1747_checked : box17503_14_gram1747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1733_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1747_run box17503_14_gram1747_left_eq box17503_14_gram1747_right_eq box17503_14_gram1748_checked box17503_14_gram1759_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
