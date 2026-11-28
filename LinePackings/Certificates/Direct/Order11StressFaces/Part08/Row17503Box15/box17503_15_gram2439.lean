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
private def box17503_15_gram2439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2438_left.bind (run row17503Orientation.signs 7 0x91a453a8a37191a886a7718387a1))).map Grid.toRows)
private def box17503_15_gram2439_run0 : Option (Grid 11) := box17503_15_gram2439_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2439_run0_eq : (box17503_15_gram2438_left.bind (run row17503Orientation.signs 7 0x91a453a8a37191a886a7718387a1)) = box17503_15_gram2439_run0 := by decide +kernel

private theorem box17503_15_gram2439_run : box17503_15_gram2438_left.bind (run row17503Orientation.signs 7 0x91a453a8a37191a886a7718387a1) = box17503_15_gram2439_run0 :=
  box17503_15_gram2439_run0_eq

private def box17503_15_gram2439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2439_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram2439_left : Option (Grid 11) := box17503_15_gram2439_leftRows.map Grid.ofRows
private theorem box17503_15_gram2439_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2439_run0 0 0 1 8 (129488755795221) false = box17503_15_gram2439_left := by decide +kernel

private def box17503_15_gram2439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2439_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram2439_right : Option (Grid 11) := box17503_15_gram2439_rightRows.map Grid.ofRows
private theorem box17503_15_gram2439_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2439_run0 0 0 1 8 (129488755795221) true = box17503_15_gram2439_right := by decide +kernel

private def box17503_15_gram2440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2439_left.bind (run row17503Orientation.signs 5 0x903191a4a98193818031))).map Grid.toRows)
private def box17503_15_gram2440_run0 : Option (Grid 11) := box17503_15_gram2440_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2440_run0_eq : (box17503_15_gram2439_left.bind (run row17503Orientation.signs 5 0x903191a4a98193818031)) = box17503_15_gram2440_run0 := by decide +kernel

private theorem box17503_15_gram2440_run : box17503_15_gram2439_left.bind (run row17503Orientation.signs 5 0x903191a4a98193818031) = box17503_15_gram2440_run0 :=
  box17503_15_gram2440_run0_eq

private def box17503_15_gram2440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2440_run0 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram2440_left : Option (Grid 11) := box17503_15_gram2440_leftRows.map Grid.ofRows
private theorem box17503_15_gram2440_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2440_run0 0 0 1 10 (188816934543098) false = box17503_15_gram2440_left := by decide +kernel

private def box17503_15_gram2440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2440_run0 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram2440_right : Option (Grid 11) := box17503_15_gram2440_rightRows.map Grid.ofRows
private theorem box17503_15_gram2440_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2440_run0 0 0 1 10 (188816934543098) true = box17503_15_gram2440_right := by decide +kernel

private def box17503_15_gram2441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2440_left.bind (run row17503Orientation.signs 3 0x54a151a4a031))).map Grid.toRows)
private def box17503_15_gram2441_run0 : Option (Grid 11) := box17503_15_gram2441_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2441_run0_eq : (box17503_15_gram2440_left.bind (run row17503Orientation.signs 3 0x54a151a4a031)) = box17503_15_gram2441_run0 := by decide +kernel

private theorem box17503_15_gram2441_run : box17503_15_gram2440_left.bind (run row17503Orientation.signs 3 0x54a151a4a031) = box17503_15_gram2441_run0 :=
  box17503_15_gram2441_run0_eq

private def box17503_15_gram2441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2441_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram2441_left : Option (Grid 11) := box17503_15_gram2441_leftRows.map Grid.ofRows
private theorem box17503_15_gram2441_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2441_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram2441_left := by decide +kernel

private def box17503_15_gram2441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2441_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram2441_right : Option (Grid 11) := box17503_15_gram2441_rightRows.map Grid.ofRows
private theorem box17503_15_gram2441_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2441_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram2441_right := by decide +kernel

private def box17503_15_gram2442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2441_left.bind (run row17503Orientation.signs 8 0x6052648093a891a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_15_gram2442_run0 : Option (Grid 11) := box17503_15_gram2442_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2442_run0_eq : (box17503_15_gram2441_left.bind (run row17503Orientation.signs 8 0x6052648093a891a850a886a791a4718387a184a140a1a981a081)) = box17503_15_gram2442_run0 := by decide +kernel

private def box17503_15_gram2442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2442_run0.bind (run row17503Orientation.signs 5 0x6052648093a891a850a8))).map Grid.toRows)
private def box17503_15_gram2442_run8 : Option (Grid 11) := box17503_15_gram2442_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2442_run8_eq : (box17503_15_gram2442_run0.bind (run row17503Orientation.signs 5 0x6052648093a891a850a8)) = box17503_15_gram2442_run8 := by decide +kernel

private theorem box17503_15_gram2442_run : box17503_15_gram2441_left.bind (run row17503Orientation.signs 13 0x6052648093a891a850a886a791a4718387a184a140a1a981a081) = box17503_15_gram2442_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x6052648093a891a850a886a791a4718387a184a140a1a981a081 box17503_15_gram2442_run0_eq (box17503_15_gram2442_run8_eq)

private def box17503_15_gram2442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2442_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2442_left : Option (Grid 11) := box17503_15_gram2442_leftRows.map Grid.ofRows
private theorem box17503_15_gram2442_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2442_run8 0 0 1 8 (117554285930045) false = box17503_15_gram2442_left := by decide +kernel

private def box17503_15_gram2442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2442_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2442_right : Option (Grid 11) := box17503_15_gram2442_rightRows.map Grid.ofRows
private theorem box17503_15_gram2442_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2442_run8 0 0 1 8 (117554285930045) true = box17503_15_gram2442_right := by decide +kernel

private def box17503_15_gram2443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2442_left.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a870a850a8519891a4608495a354a3a94384a19781a38193814381a08140818031))).map Grid.toRows)
private def box17503_15_gram2443_run0 : Option (Grid 11) := box17503_15_gram2443_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2443_run0_eq : (box17503_15_gram2442_left.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a870a850a8519891a4608495a354a3a94384a19781a38193814381a08140818031)) = box17503_15_gram2443_run0 := by decide +kernel

private def box17503_15_gram2443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2443_run0.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a870a850a8519891a4608495a354a3a943))).map Grid.toRows)
private def box17503_15_gram2443_run8 : Option (Grid 11) := box17503_15_gram2443_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2443_run8_eq : (box17503_15_gram2443_run0.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a870a850a8519891a4608495a354a3a943)) = box17503_15_gram2443_run8 := by decide +kernel

private def box17503_15_gram2443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2443_run8.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a8))).map Grid.toRows)
private def box17503_15_gram2443_run16 : Option (Grid 11) := box17503_15_gram2443_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2443_run16_eq : (box17503_15_gram2443_run8.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a8)) = box17503_15_gram2443_run16 := by decide +kernel

private def box17503_15_gram2443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2443_run16.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a4609454a3a943906260529381438190814081))).map Grid.toRows)
private def box17503_15_gram2443_run24 : Option (Grid 11) := box17503_15_gram2443_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2443_run24_eq : (box17503_15_gram2443_run16.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a4609454a3a943906260529381438190814081)) = box17503_15_gram2443_run24 := by decide +kernel

private def box17503_15_gram2443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2443_run24.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a46094))).map Grid.toRows)
private def box17503_15_gram2443_run32 : Option (Grid 11) := box17503_15_gram2443_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2443_run32_eq : (box17503_15_gram2443_run24.bind (run row17503Orientation.signs 8 0x90525042953293819271918072603240431095a84296409691a46094)) = box17503_15_gram2443_run32 := by decide +kernel

private def box17503_15_gram2443_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2443_run32.bind (run row17503Orientation.signs 6 0x905250429532938192719180))).map Grid.toRows)
private def box17503_15_gram2443_run40 : Option (Grid 11) := box17503_15_gram2443_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2443_run40_eq : (box17503_15_gram2443_run32.bind (run row17503Orientation.signs 6 0x905250429532938192719180)) = box17503_15_gram2443_run40 := by decide +kernel

private theorem box17503_15_gram2443_run : box17503_15_gram2442_left.bind (run row17503Orientation.signs 46 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a870a850a8519891a4608495a354a3a94384a19781a38193814381a08140818031) = box17503_15_gram2443_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a870a850a8519891a4608495a354a3a94384a19781a38193814381a08140818031 box17503_15_gram2443_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a870a850a8519891a4608495a354a3a943 box17503_15_gram2443_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a8 box17503_15_gram2443_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x90525042953293819271918072603240431095a84296409691a4609454a3a943906260529381438190814081 box17503_15_gram2443_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x90525042953293819271918072603240431095a84296409691a46094 box17503_15_gram2443_run32_eq (box17503_15_gram2443_run40_eq)))))

def box17503_15_gram2443 : Tree 11 := .close 46 0x90525042953293819271918072603240431095a84296409691a4609454a3a9439062605293814381908140819271425164802150652093a853a851a870a850a8519891a4608495a354a3a94384a19781a38193814381a08140818031
private theorem box17503_15_gram2443_checked : box17503_15_gram2443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2442_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2443_run (by decide +kernel)

private def box17503_15_gram2444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2442_right.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a891a451a4608454a3718387a184a1a98197814381a0818031))).map Grid.toRows)
private def box17503_15_gram2444_run0 : Option (Grid 11) := box17503_15_gram2444_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2444_run0_eq : (box17503_15_gram2442_right.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a891a451a4608454a3718387a184a1a98197814381a0818031)) = box17503_15_gram2444_run0 := by decide +kernel

private def box17503_15_gram2444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2444_run0.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a891a451a4608454a3))).map Grid.toRows)
private def box17503_15_gram2444_run8 : Option (Grid 11) := box17503_15_gram2444_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2444_run8_eq : (box17503_15_gram2444_run0.bind (run row17503Orientation.signs 8 0x906260529081927172512150652075a891a851a850a891a451a4608454a3)) = box17503_15_gram2444_run8 := by decide +kernel

private def box17503_15_gram2444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2444_run8.bind (run row17503Orientation.signs 7 0x9062605290819271725121506520))).map Grid.toRows)
private def box17503_15_gram2444_run16 : Option (Grid 11) := box17503_15_gram2444_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2444_run16_eq : (box17503_15_gram2444_run8.bind (run row17503Orientation.signs 7 0x9062605290819271725121506520)) = box17503_15_gram2444_run16 := by decide +kernel

private theorem box17503_15_gram2444_run : box17503_15_gram2442_right.bind (run row17503Orientation.signs 23 0x906260529081927172512150652075a891a851a850a891a451a4608454a3718387a184a1a98197814381a0818031) = box17503_15_gram2444_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x906260529081927172512150652075a891a851a850a891a451a4608454a3718387a184a1a98197814381a0818031 box17503_15_gram2444_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x906260529081927172512150652075a891a851a850a891a451a4608454a3 box17503_15_gram2444_run8_eq (box17503_15_gram2444_run16_eq))

def box17503_15_gram2444 : Tree 11 := .close 23 0x906260529081927172512150652075a891a851a850a891a451a4608454a3718387a184a1a98197814381a0818031
private theorem box17503_15_gram2444_checked : box17503_15_gram2444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2442_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2444_run (by decide +kernel)

def box17503_15_gram2442 : Tree 11 := .split 13 0x6052648093a891a850a886a791a4718387a184a140a1a981a081 1 8 (117554285930045) box17503_15_gram2443 box17503_15_gram2444
private theorem box17503_15_gram2442_checked : box17503_15_gram2442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2441_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2442_run box17503_15_gram2442_left_eq box17503_15_gram2442_right_eq box17503_15_gram2443_checked box17503_15_gram2444_checked

private def box17503_15_gram2445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2441_right.bind (run row17503Orientation.signs 3 0x605250a884a1))).map Grid.toRows)
private def box17503_15_gram2445_run0 : Option (Grid 11) := box17503_15_gram2445_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2445_run0_eq : (box17503_15_gram2441_right.bind (run row17503Orientation.signs 3 0x605250a884a1)) = box17503_15_gram2445_run0 := by decide +kernel

private theorem box17503_15_gram2445_run : box17503_15_gram2441_right.bind (run row17503Orientation.signs 3 0x605250a884a1) = box17503_15_gram2445_run0 :=
  box17503_15_gram2445_run0_eq

private def box17503_15_gram2445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2445_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2445_left : Option (Grid 11) := box17503_15_gram2445_leftRows.map Grid.ofRows
private theorem box17503_15_gram2445_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2445_run0 0 0 1 8 (117554285930045) false = box17503_15_gram2445_left := by decide +kernel

private def box17503_15_gram2445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2445_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2445_right : Option (Grid 11) := box17503_15_gram2445_rightRows.map Grid.ofRows
private theorem box17503_15_gram2445_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2445_run0 0 0 1 8 (117554285930045) true = box17503_15_gram2445_right := by decide +kernel

private def box17503_15_gram2446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2445_left.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480a250215051a890a850a891a454a3a94384a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_15_gram2446_run0 : Option (Grid 11) := box17503_15_gram2446_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2446_run0_eq : (box17503_15_gram2445_left.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480a250215051a890a850a891a454a3a94384a1a981a38193814381a08140818031)) = box17503_15_gram2446_run0 := by decide +kernel

private def box17503_15_gram2446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2446_run0.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480a250215051a890a850a891a454a3a943))).map Grid.toRows)
private def box17503_15_gram2446_run8 : Option (Grid 11) := box17503_15_gram2446_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2446_run8_eq : (box17503_15_gram2446_run0.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480a250215051a890a850a891a454a3a943)) = box17503_15_gram2446_run8 := by decide +kernel

private def box17503_15_gram2446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2446_run8.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480))).map Grid.toRows)
private def box17503_15_gram2446_run16 : Option (Grid 11) := box17503_15_gram2446_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2446_run16_eq : (box17503_15_gram2446_run8.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480)) = box17503_15_gram2446_run16 := by decide +kernel

private def box17503_15_gram2446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2446_run16.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a943))).map Grid.toRows)
private def box17503_15_gram2446_run24 : Option (Grid 11) := box17503_15_gram2446_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2446_run24_eq : (box17503_15_gram2446_run16.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a943)) = box17503_15_gram2446_run24 := by decide +kernel

private def box17503_15_gram2446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2446_run24.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a2859285906290819271))).map Grid.toRows)
private def box17503_15_gram2446_run32 : Option (Grid 11) := box17503_15_gram2446_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2446_run32_eq : (box17503_15_gram2446_run24.bind (run row17503Orientation.signs 8 0xa9329381a941918032404296a2859285906290819271)) = box17503_15_gram2446_run32 := by decide +kernel

private def box17503_15_gram2446_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2446_run32.bind (run row17503Orientation.signs 3 0xa9329381a941))).map Grid.toRows)
private def box17503_15_gram2446_run40 : Option (Grid 11) := box17503_15_gram2446_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2446_run40_eq : (box17503_15_gram2446_run32.bind (run row17503Orientation.signs 3 0xa9329381a941)) = box17503_15_gram2446_run40 := by decide +kernel

private theorem box17503_15_gram2446_run : box17503_15_gram2445_left.bind (run row17503Orientation.signs 43 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480a250215051a890a850a891a454a3a94384a1a981a38193814381a08140818031) = box17503_15_gram2446_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480a250215051a890a850a891a454a3a94384a1a981a38193814381a08140818031 box17503_15_gram2446_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480a250215051a890a850a891a454a3a943 box17503_15_gram2446_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480 box17503_15_gram2446_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a943 box17503_15_gram2446_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa9329381a941918032404296a2859285906290819271 box17503_15_gram2446_run32_eq (box17503_15_gram2446_run40_eq)))))

def box17503_15_gram2446 : Tree 11 := .close 43 0xa9329381a941918032404296a285928590629081927182a064804250a28591a4608495a3a94360529781938143814081425182a06480a250215051a890a850a891a454a3a94384a1a981a38193814381a08140818031
private theorem box17503_15_gram2446_checked : box17503_15_gram2446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2445_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2446_run (by decide +kernel)

private def box17503_15_gram2447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2445_right.bind (run row17503Orientation.signs 8 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a886a791a451a4608454a37183a94387a184a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2447_run0 : Option (Grid 11) := box17503_15_gram2447_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2447_run0_eq : (box17503_15_gram2445_right.bind (run row17503Orientation.signs 8 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a886a791a451a4608454a37183a94387a184a140a19781a38193814381a0818031)) = box17503_15_gram2447_run0 := by decide +kernel

private def box17503_15_gram2447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2447_run0.bind (run row17503Orientation.signs 8 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a886a791a451a4608454a37183a94387a1))).map Grid.toRows)
private def box17503_15_gram2447_run8 : Option (Grid 11) := box17503_15_gram2447_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2447_run8_eq : (box17503_15_gram2447_run0.bind (run row17503Orientation.signs 8 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a886a791a451a4608454a37183a94387a1)) = box17503_15_gram2447_run8 := by decide +kernel

private def box17503_15_gram2447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2447_run8.bind (run row17503Orientation.signs 8 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a8))).map Grid.toRows)
private def box17503_15_gram2447_run16 : Option (Grid 11) := box17503_15_gram2447_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2447_run16_eq : (box17503_15_gram2447_run8.bind (run row17503Orientation.signs 8 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a8)) = box17503_15_gram2447_run16 := by decide +kernel

private def box17503_15_gram2447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2447_run16.bind (run row17503Orientation.signs 8 0x906292719761726161806130619460946084906260529081408192717251))).map Grid.toRows)
private def box17503_15_gram2447_run24 : Option (Grid 11) := box17503_15_gram2447_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2447_run24_eq : (box17503_15_gram2447_run16.bind (run row17503Orientation.signs 8 0x906292719761726161806130619460946084906260529081408192717251)) = box17503_15_gram2447_run24 := by decide +kernel

private def box17503_15_gram2447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2447_run24.bind (run row17503Orientation.signs 7 0x9062927197617261618061306194))).map Grid.toRows)
private def box17503_15_gram2447_run32 : Option (Grid 11) := box17503_15_gram2447_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2447_run32_eq : (box17503_15_gram2447_run24.bind (run row17503Orientation.signs 7 0x9062927197617261618061306194)) = box17503_15_gram2447_run32 := by decide +kernel

private theorem box17503_15_gram2447_run : box17503_15_gram2445_right.bind (run row17503Orientation.signs 39 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a886a791a451a4608454a37183a94387a184a140a19781a38193814381a0818031) = box17503_15_gram2447_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a886a791a451a4608454a37183a94387a184a140a19781a38193814381a0818031 box17503_15_gram2447_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a886a791a451a4608454a37183a94387a1 box17503_15_gram2447_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a8 box17503_15_gram2447_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x906292719761726161806130619460946084906260529081408192717251 box17503_15_gram2447_run24_eq (box17503_15_gram2447_run32_eq))))

def box17503_15_gram2447 : Tree 11 := .close 39 0x90629271976172616180613061946094608490626052908140819271725164806380215075a891a851a890a850a886a791a451a4608454a37183a94387a184a140a19781a38193814381a0818031
private theorem box17503_15_gram2447_checked : box17503_15_gram2447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2445_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2447_run (by decide +kernel)

def box17503_15_gram2445 : Tree 11 := .split 3 0x605250a884a1 1 8 (117554285930045) box17503_15_gram2446 box17503_15_gram2447
private theorem box17503_15_gram2445_checked : box17503_15_gram2445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2441_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2445_run box17503_15_gram2445_left_eq box17503_15_gram2445_right_eq box17503_15_gram2446_checked box17503_15_gram2447_checked

def box17503_15_gram2441 : Tree 11 := .split 3 0x54a151a4a031 8 10 (-90587810997658) box17503_15_gram2442 box17503_15_gram2445
private theorem box17503_15_gram2441_checked : box17503_15_gram2441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2440_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2441_run box17503_15_gram2441_left_eq box17503_15_gram2441_right_eq box17503_15_gram2442_checked box17503_15_gram2445_checked

private def box17503_15_gram2448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2440_right.bind (run row17503Orientation.signs 8 0x504242a0429654a392a3a253a94343a193814381a37132a0648053a850a886a791a4718387a184a140a1a981a081a371a271a031))).map Grid.toRows)
private def box17503_15_gram2448_run0 : Option (Grid 11) := box17503_15_gram2448_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2448_run0_eq : (box17503_15_gram2440_right.bind (run row17503Orientation.signs 8 0x504242a0429654a392a3a253a94343a193814381a37132a0648053a850a886a791a4718387a184a140a1a981a081a371a271a031)) = box17503_15_gram2448_run0 := by decide +kernel

private def box17503_15_gram2448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2448_run0.bind (run row17503Orientation.signs 8 0x504242a0429654a392a3a253a94343a193814381a37132a0648053a850a886a791a47183))).map Grid.toRows)
private def box17503_15_gram2448_run8 : Option (Grid 11) := box17503_15_gram2448_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2448_run8_eq : (box17503_15_gram2448_run0.bind (run row17503Orientation.signs 8 0x504242a0429654a392a3a253a94343a193814381a37132a0648053a850a886a791a47183)) = box17503_15_gram2448_run8 := by decide +kernel

private def box17503_15_gram2448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2448_run8.bind (run row17503Orientation.signs 8 0x504242a0429654a392a3a253a94343a193814381))).map Grid.toRows)
private def box17503_15_gram2448_run16 : Option (Grid 11) := box17503_15_gram2448_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2448_run16_eq : (box17503_15_gram2448_run8.bind (run row17503Orientation.signs 8 0x504242a0429654a392a3a253a94343a193814381)) = box17503_15_gram2448_run16 := by decide +kernel

private def box17503_15_gram2448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2448_run16.bind (run row17503Orientation.signs 2 0x504242a0))).map Grid.toRows)
private def box17503_15_gram2448_run24 : Option (Grid 11) := box17503_15_gram2448_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2448_run24_eq : (box17503_15_gram2448_run16.bind (run row17503Orientation.signs 2 0x504242a0)) = box17503_15_gram2448_run24 := by decide +kernel

private theorem box17503_15_gram2448_run : box17503_15_gram2440_right.bind (run row17503Orientation.signs 26 0x504242a0429654a392a3a253a94343a193814381a37132a0648053a850a886a791a4718387a184a140a1a981a081a371a271a031) = box17503_15_gram2448_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x504242a0429654a392a3a253a94343a193814381a37132a0648053a850a886a791a4718387a184a140a1a981a081a371a271a031 box17503_15_gram2448_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x504242a0429654a392a3a253a94343a193814381a37132a0648053a850a886a791a47183 box17503_15_gram2448_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x504242a0429654a392a3a253a94343a193814381 box17503_15_gram2448_run16_eq (box17503_15_gram2448_run24_eq)))

def box17503_15_gram2448 : Tree 11 := .close 26 0x504242a0429654a392a3a253a94343a193814381a37132a0648053a850a886a791a4718387a184a140a1a981a081a371a271a031
private theorem box17503_15_gram2448_checked : box17503_15_gram2448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2440_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2448_run (by decide +kernel)

def box17503_15_gram2440 : Tree 11 := .split 5 0x903191a4a98193818031 1 10 (188816934543098) box17503_15_gram2441 box17503_15_gram2448
private theorem box17503_15_gram2440_checked : box17503_15_gram2440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2439_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2440_run box17503_15_gram2440_left_eq box17503_15_gram2440_right_eq box17503_15_gram2441_checked box17503_15_gram2448_checked

private def box17503_15_gram2449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2439_right.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381a371a941a03191a886a791a451a450a4a183718387a184a140a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram2449_run0 : Option (Grid 11) := box17503_15_gram2449_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2449_run0_eq : (box17503_15_gram2439_right.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381a371a941a03191a886a791a451a450a4a183718387a184a140a1a981a0818031)) = box17503_15_gram2449_run0 := by decide +kernel

private def box17503_15_gram2449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2449_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381a371a941a03191a886a791a451a450a4))).map Grid.toRows)
private def box17503_15_gram2449_run8 : Option (Grid 11) := box17503_15_gram2449_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2449_run8_eq : (box17503_15_gram2449_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381a371a941a03191a886a791a451a450a4)) = box17503_15_gram2449_run8 := by decide +kernel

private def box17503_15_gram2449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2449_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381))).map Grid.toRows)
private def box17503_15_gram2449_run16 : Option (Grid 11) := box17503_15_gram2449_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2449_run16_eq : (box17503_15_gram2449_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381)) = box17503_15_gram2449_run16 := by decide +kernel

private def box17503_15_gram2449_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2449_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a85198))).map Grid.toRows)
private def box17503_15_gram2449_run24 : Option (Grid 11) := box17503_15_gram2449_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2449_run24_eq : (box17503_15_gram2449_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a85198)) = box17503_15_gram2449_run24 := by decide +kernel

private def box17503_15_gram2449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2449_run24.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a941))).map Grid.toRows)
private def box17503_15_gram2449_run32 : Option (Grid 11) := box17503_15_gram2449_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2449_run32_eq : (box17503_15_gram2449_run24.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a941)) = box17503_15_gram2449_run32 := by decide +kernel

private def box17503_15_gram2449_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2449_run32.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a9413240))).map Grid.toRows)
private def box17503_15_gram2449_run40 : Option (Grid 11) := box17503_15_gram2449_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2449_run40_eq : (box17503_15_gram2449_run32.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a382a3a2539381a9413240)) = box17503_15_gram2449_run40 := by decide +kernel

private def box17503_15_gram2449_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2449_run40.bind (run row17503Orientation.signs 3 0xa142213032a9))).map Grid.toRows)
private def box17503_15_gram2449_run48 : Option (Grid 11) := box17503_15_gram2449_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2449_run48_eq : (box17503_15_gram2449_run40.bind (run row17503Orientation.signs 3 0xa142213032a9)) = box17503_15_gram2449_run48 := by decide +kernel

private theorem box17503_15_gram2449_run : box17503_15_gram2439_right.bind (run row17503Orientation.signs 51 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381a371a941a03191a886a791a451a450a4a183718387a184a140a1a981a0818031) = box17503_15_gram2449_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381a371a941a03191a886a791a451a450a4a183718387a184a140a1a981a0818031 box17503_15_gram2449_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381a371a941a03191a886a791a451a450a4 box17503_15_gram2449_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381 box17503_15_gram2449_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a85198 box17503_15_gram2449_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a941 box17503_15_gram2449_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa142213032a94296a28592a382a3a2539381a9413240 box17503_15_gram2449_run40_eq (box17503_15_gram2449_run48_eq))))))

def box17503_15_gram2449 : Tree 11 := .close 51 0xa142213032a94296a28592a382a3a2539381a941324053a8429691a4a271927172514251a94164802150605275a184a140a150a8519891a451a495a354a354a1978193814381a371a941a03191a886a791a451a450a4a183718387a184a140a1a981a0818031
private theorem box17503_15_gram2449_checked : box17503_15_gram2449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2439_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2449_run (by decide +kernel)

def box17503_15_gram2439 : Tree 11 := .split 7 0x91a453a8a37191a886a7718387a1 1 8 (129488755795221) box17503_15_gram2440 box17503_15_gram2449
theorem box17503_15_gram2439_checked : box17503_15_gram2439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2438_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2439_run box17503_15_gram2439_left_eq box17503_15_gram2439_right_eq box17503_15_gram2440_checked box17503_15_gram2449_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
