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
private def box17503_14_gram2506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2482_right.bind (run row17503Orientation.signs 3 0x904140a1a041))).map Grid.toRows)
private def box17503_14_gram2506_run0 : Option (Grid 11) := box17503_14_gram2506_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2506_run0_eq : (box17503_14_gram2482_right.bind (run row17503Orientation.signs 3 0x904140a1a041)) = box17503_14_gram2506_run0 := by decide +kernel

private theorem box17503_14_gram2506_run : box17503_14_gram2482_right.bind (run row17503Orientation.signs 3 0x904140a1a041) = box17503_14_gram2506_run0 :=
  box17503_14_gram2506_run0_eq

private def box17503_14_gram2506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2506_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2506_left : Option (Grid 11) := box17503_14_gram2506_leftRows.map Grid.ofRows
private theorem box17503_14_gram2506_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2506_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2506_left := by decide +kernel

private def box17503_14_gram2506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2506_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2506_right : Option (Grid 11) := box17503_14_gram2506_rightRows.map Grid.ofRows
private theorem box17503_14_gram2506_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2506_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2506_right := by decide +kernel

private def box17503_14_gram2507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2506_left.bind (run row17503Orientation.signs 5 0x51a454a195a851a8a285))).map Grid.toRows)
private def box17503_14_gram2507_run0 : Option (Grid 11) := box17503_14_gram2507_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2507_run0_eq : (box17503_14_gram2506_left.bind (run row17503Orientation.signs 5 0x51a454a195a851a8a285)) = box17503_14_gram2507_run0 := by decide +kernel

private theorem box17503_14_gram2507_run : box17503_14_gram2506_left.bind (run row17503Orientation.signs 5 0x51a454a195a851a8a285) = box17503_14_gram2507_run0 :=
  box17503_14_gram2507_run0_eq

private def box17503_14_gram2507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2507_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2507_left : Option (Grid 11) := box17503_14_gram2507_leftRows.map Grid.ofRows
private theorem box17503_14_gram2507_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2507_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2507_left := by decide +kernel

private def box17503_14_gram2507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2507_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2507_right : Option (Grid 11) := box17503_14_gram2507_rightRows.map Grid.ofRows
private theorem box17503_14_gram2507_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2507_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2507_right := by decide +kernel

private def box17503_14_gram2508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2507_left.bind (run row17503Orientation.signs 8 0x93a8a981918484a1a3819381438150818031))).map Grid.toRows)
private def box17503_14_gram2508_run0 : Option (Grid 11) := box17503_14_gram2508_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2508_run0_eq : (box17503_14_gram2507_left.bind (run row17503Orientation.signs 8 0x93a8a981918484a1a3819381438150818031)) = box17503_14_gram2508_run0 := by decide +kernel

private def box17503_14_gram2508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2508_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_14_gram2508_run8 : Option (Grid 11) := box17503_14_gram2508_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2508_run8_eq : (box17503_14_gram2508_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_14_gram2508_run8 := by decide +kernel

private theorem box17503_14_gram2508_run : box17503_14_gram2507_left.bind (run row17503Orientation.signs 9 0x93a8a981918484a1a3819381438150818031) = box17503_14_gram2508_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a981918484a1a3819381438150818031 box17503_14_gram2508_run0_eq (box17503_14_gram2508_run8_eq)

private def box17503_14_gram2508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2508_run8 0 0 1 10 (169844946527899) false).map Grid.toRows)
private def box17503_14_gram2508_left : Option (Grid 11) := box17503_14_gram2508_leftRows.map Grid.ofRows
private theorem box17503_14_gram2508_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2508_run8 0 0 1 10 (169844946527899) false = box17503_14_gram2508_left := by decide +kernel

private def box17503_14_gram2508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2508_run8 0 0 1 10 (169844946527899) true).map Grid.toRows)
private def box17503_14_gram2508_right : Option (Grid 11) := box17503_14_gram2508_rightRows.map Grid.ofRows
private theorem box17503_14_gram2508_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2508_run8 0 0 1 10 (169844946527899) true = box17503_14_gram2508_right := by decide +kernel

private def box17503_14_gram2509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2508_left.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a285918354a182a093a8a285a943438182a093a853a851a850a8a94384a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2509_run0 : Option (Grid 11) := box17503_14_gram2509_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2509_run0_eq : (box17503_14_gram2508_left.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a285918354a182a093a8a285a943438182a093a853a851a850a8a94384a1a381a081a251)) = box17503_14_gram2509_run0 := by decide +kernel

private def box17503_14_gram2509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2509_run0.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a285918354a182a093a8a285a943438182a093a8))).map Grid.toRows)
private def box17503_14_gram2509_run8 : Option (Grid 11) := box17503_14_gram2509_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2509_run8_eq : (box17503_14_gram2509_run0.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a285918354a182a093a8a285a943438182a093a8)) = box17503_14_gram2509_run8 := by decide +kernel

private def box17503_14_gram2509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2509_run8.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a2859183))).map Grid.toRows)
private def box17503_14_gram2509_run16 : Option (Grid 11) := box17503_14_gram2509_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2509_run16_eq : (box17503_14_gram2509_run8.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a2859183)) = box17503_14_gram2509_run16 := by decide +kernel

private def box17503_14_gram2509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2509_run16.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2509_run24 : Option (Grid 11) := box17503_14_gram2509_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2509_run24_eq : (box17503_14_gram2509_run16.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a285)) = box17503_14_gram2509_run24 := by decide +kernel

private def box17503_14_gram2509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2509_run24.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2509_run32 : Option (Grid 11) := box17503_14_gram2509_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2509_run32_eq : (box17503_14_gram2509_run24.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2509_run32 := by decide +kernel

private def box17503_14_gram2509_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2509_run32.bind (run row17503Orientation.signs 5 0x92a8a285905282a092a8))).map Grid.toRows)
private def box17503_14_gram2509_run40 : Option (Grid 11) := box17503_14_gram2509_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2509_run40_eq : (box17503_14_gram2509_run32.bind (run row17503Orientation.signs 5 0x92a8a285905282a092a8)) = box17503_14_gram2509_run40 := by decide +kernel

private theorem box17503_14_gram2509_run : box17503_14_gram2508_left.bind (run row17503Orientation.signs 45 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a285918354a182a093a8a285a943438182a093a853a851a850a8a94384a1a381a081a251) = box17503_14_gram2509_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a285918354a182a093a8a285a943438182a093a853a851a850a8a94384a1a381a081a251 box17503_14_gram2509_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a285918354a182a093a8a285a943438182a093a8 box17503_14_gram2509_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a2859183 box17503_14_gram2509_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a285 box17503_14_gram2509_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0 box17503_14_gram2509_run32_eq (box17503_14_gram2509_run40_eq)))))

private def box17503_14_gram2509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2509_run40 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2509_left : Option (Grid 11) := box17503_14_gram2509_leftRows.map Grid.ofRows
private theorem box17503_14_gram2509_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2509_run40 0 0 8 10 (-21905282244464) false = box17503_14_gram2509_left := by decide +kernel

private def box17503_14_gram2509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2509_run40 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2509_right : Option (Grid 11) := box17503_14_gram2509_rightRows.map Grid.ofRows
private theorem box17503_14_gram2509_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2509_run40 0 0 8 10 (-21905282244464) true = box17503_14_gram2509_right := by decide +kernel

private def box17503_14_gram2510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2509_left.bind (run row17503Orientation.signs 8 0x40988094905295a892a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2510_run0 : Option (Grid 11) := box17503_14_gram2510_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2510_run0_eq : (box17503_14_gram2509_left.bind (run row17503Orientation.signs 8 0x40988094905295a892a850a8a285a94384a140a1a381a081)) = box17503_14_gram2510_run0 := by decide +kernel

private def box17503_14_gram2510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2510_run0.bind (run row17503Orientation.signs 4 0x40988094905295a8))).map Grid.toRows)
private def box17503_14_gram2510_run8 : Option (Grid 11) := box17503_14_gram2510_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2510_run8_eq : (box17503_14_gram2510_run0.bind (run row17503Orientation.signs 4 0x40988094905295a8)) = box17503_14_gram2510_run8 := by decide +kernel

private theorem box17503_14_gram2510_run : box17503_14_gram2509_left.bind (run row17503Orientation.signs 12 0x40988094905295a892a850a8a285a94384a140a1a381a081) = box17503_14_gram2510_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x40988094905295a892a850a8a285a94384a140a1a381a081 box17503_14_gram2510_run0_eq (box17503_14_gram2510_run8_eq)

def box17503_14_gram2510 : Tree 11 := .close 12 0x40988094905295a892a850a8a285a94384a140a1a381a081
private theorem box17503_14_gram2510_checked : box17503_14_gram2510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2509_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2510_run (by decide +kernel)

private def box17503_14_gram2511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2509_right.bind (run row17503Orientation.signs 8 0x431040989052438140519541918095a892a851a890a850a8a28591a4a943905284a1a381a08182a0a980))).map Grid.toRows)
private def box17503_14_gram2511_run0 : Option (Grid 11) := box17503_14_gram2511_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2511_run0_eq : (box17503_14_gram2509_right.bind (run row17503Orientation.signs 8 0x431040989052438140519541918095a892a851a890a850a8a28591a4a943905284a1a381a08182a0a980)) = box17503_14_gram2511_run0 := by decide +kernel

private def box17503_14_gram2511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2511_run0.bind (run row17503Orientation.signs 8 0x431040989052438140519541918095a892a851a890a850a8a285))).map Grid.toRows)
private def box17503_14_gram2511_run8 : Option (Grid 11) := box17503_14_gram2511_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2511_run8_eq : (box17503_14_gram2511_run0.bind (run row17503Orientation.signs 8 0x431040989052438140519541918095a892a851a890a850a8a285)) = box17503_14_gram2511_run8 := by decide +kernel

private def box17503_14_gram2511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2511_run8.bind (run row17503Orientation.signs 5 0x43104098905243814051))).map Grid.toRows)
private def box17503_14_gram2511_run16 : Option (Grid 11) := box17503_14_gram2511_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2511_run16_eq : (box17503_14_gram2511_run8.bind (run row17503Orientation.signs 5 0x43104098905243814051)) = box17503_14_gram2511_run16 := by decide +kernel

private theorem box17503_14_gram2511_run : box17503_14_gram2509_right.bind (run row17503Orientation.signs 21 0x431040989052438140519541918095a892a851a890a850a8a28591a4a943905284a1a381a08182a0a980) = box17503_14_gram2511_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x431040989052438140519541918095a892a851a890a850a8a28591a4a943905284a1a381a08182a0a980 box17503_14_gram2511_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x431040989052438140519541918095a892a851a890a850a8a285 box17503_14_gram2511_run8_eq (box17503_14_gram2511_run16_eq))

def box17503_14_gram2511 : Tree 11 := .close 21 0x431040989052438140519541918095a892a851a890a850a8a28591a4a943905284a1a381a08182a0a980
private theorem box17503_14_gram2511_checked : box17503_14_gram2511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2509_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2511_run (by decide +kernel)

def box17503_14_gram2509 : Tree 11 := .split 45 0x92a8a285905282a092a8a28582a0a28582a0a28582a0a28582a0a2859285954354a182a0a28582a0a28551a454a182a0a28551a482a0a285918354a182a093a8a285a943438182a093a853a851a850a8a94384a1a381a081a251 8 10 (-21905282244464) box17503_14_gram2510 box17503_14_gram2511
private theorem box17503_14_gram2509_checked : box17503_14_gram2509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2508_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2509_run box17503_14_gram2509_left_eq box17503_14_gram2509_right_eq box17503_14_gram2510_checked box17503_14_gram2511_checked

private def box17503_14_gram2512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2508_right.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4a94354a14381a25193a853a851a850a851a49184a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2512_run0 : Option (Grid 11) := box17503_14_gram2512_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2512_run0_eq : (box17503_14_gram2508_right.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4a94354a14381a25193a853a851a850a851a49184a94384a154a140a1a381a081)) = box17503_14_gram2512_run0 := by decide +kernel

private def box17503_14_gram2512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2512_run0.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4a94354a14381a25193a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram2512_run8 : Option (Grid 11) := box17503_14_gram2512_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2512_run8_eq : (box17503_14_gram2512_run0.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4a94354a14381a25193a853a851a850a8)) = box17503_14_gram2512_run8 := by decide +kernel

private def box17503_14_gram2512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2512_run8.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4))).map Grid.toRows)
private def box17503_14_gram2512_run16 : Option (Grid 11) := box17503_14_gram2512_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2512_run16_eq : (box17503_14_gram2512_run8.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4)) = box17503_14_gram2512_run16 := by decide +kernel

private def box17503_14_gram2512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2512_run16.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a1))).map Grid.toRows)
private def box17503_14_gram2512_run24 : Option (Grid 11) := box17503_14_gram2512_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2512_run24_eq : (box17503_14_gram2512_run16.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a1)) = box17503_14_gram2512_run24 := by decide +kernel

private def box17503_14_gram2512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2512_run24.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0))).map Grid.toRows)
private def box17503_14_gram2512_run32 : Option (Grid 11) := box17503_14_gram2512_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2512_run32_eq : (box17503_14_gram2512_run24.bind (run row17503Orientation.signs 8 0x84104098905295418490918091309285905282a0)) = box17503_14_gram2512_run32 := by decide +kernel

private def box17503_14_gram2512_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2512_run32.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_14_gram2512_run40 : Option (Grid 11) := box17503_14_gram2512_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2512_run40_eq : (box17503_14_gram2512_run32.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_14_gram2512_run40 := by decide +kernel

private theorem box17503_14_gram2512_run : box17503_14_gram2508_right.bind (run row17503Orientation.signs 42 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4a94354a14381a25193a853a851a850a851a49184a94384a154a140a1a381a081) = box17503_14_gram2512_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4a94354a14381a25193a853a851a850a851a49184a94384a154a140a1a381a081 box17503_14_gram2512_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4a94354a14381a25193a853a851a850a8 box17503_14_gram2512_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4 box17503_14_gram2512_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a1 box17503_14_gram2512_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x84104098905295418490918091309285905282a0 box17503_14_gram2512_run32_eq (box17503_14_gram2512_run40_eq)))))

def box17503_14_gram2512 : Tree 11 := .close 42 0x84104098905295418490918091309285905282a0a2859285954354a182a0a28551a454a182a0a28551a454a182a093a890a851a4a94354a14381a25193a853a851a850a851a49184a94384a154a140a1a381a081
private theorem box17503_14_gram2512_checked : box17503_14_gram2512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2508_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2512_run (by decide +kernel)

def box17503_14_gram2508 : Tree 11 := .split 9 0x93a8a981918484a1a3819381438150818031 1 10 (169844946527899) box17503_14_gram2509 box17503_14_gram2512
private theorem box17503_14_gram2508_checked : box17503_14_gram2508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2507_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2508_run box17503_14_gram2508_left_eq box17503_14_gram2508_right_eq box17503_14_gram2509_checked box17503_14_gram2512_checked

private def box17503_14_gram2513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2507_right.bind (run row17503Orientation.signs 8 0x21505081503151a454a193a851a454a14381a94153a891a851a891a4a38193818031))).map Grid.toRows)
private def box17503_14_gram2513_run0 : Option (Grid 11) := box17503_14_gram2513_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2513_run0_eq : (box17503_14_gram2507_right.bind (run row17503Orientation.signs 8 0x21505081503151a454a193a851a454a14381a94153a891a851a891a4a38193818031)) = box17503_14_gram2513_run0 := by decide +kernel

private def box17503_14_gram2513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2513_run0.bind (run row17503Orientation.signs 8 0x21505081503151a454a193a851a454a14381))).map Grid.toRows)
private def box17503_14_gram2513_run8 : Option (Grid 11) := box17503_14_gram2513_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2513_run8_eq : (box17503_14_gram2513_run0.bind (run row17503Orientation.signs 8 0x21505081503151a454a193a851a454a14381)) = box17503_14_gram2513_run8 := by decide +kernel

private def box17503_14_gram2513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2513_run8.bind (run row17503Orientation.signs 1 0x2150))).map Grid.toRows)
private def box17503_14_gram2513_run16 : Option (Grid 11) := box17503_14_gram2513_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2513_run16_eq : (box17503_14_gram2513_run8.bind (run row17503Orientation.signs 1 0x2150)) = box17503_14_gram2513_run16 := by decide +kernel

private theorem box17503_14_gram2513_run : box17503_14_gram2507_right.bind (run row17503Orientation.signs 17 0x21505081503151a454a193a851a454a14381a94153a891a851a891a4a38193818031) = box17503_14_gram2513_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21505081503151a454a193a851a454a14381a94153a891a851a891a4a38193818031 box17503_14_gram2513_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21505081503151a454a193a851a454a14381 box17503_14_gram2513_run8_eq (box17503_14_gram2513_run16_eq))

private def box17503_14_gram2513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2513_run16 0 0 1 10 (169844946527899) false).map Grid.toRows)
private def box17503_14_gram2513_left : Option (Grid 11) := box17503_14_gram2513_leftRows.map Grid.ofRows
private theorem box17503_14_gram2513_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2513_run16 0 0 1 10 (169844946527899) false = box17503_14_gram2513_left := by decide +kernel

private def box17503_14_gram2513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2513_run16 0 0 1 10 (169844946527899) true).map Grid.toRows)
private def box17503_14_gram2513_right : Option (Grid 11) := box17503_14_gram2513_rightRows.map Grid.ofRows
private theorem box17503_14_gram2513_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2513_run16 0 0 1 10 (169844946527899) true = box17503_14_gram2513_right := by decide +kernel

private def box17503_14_gram2514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2513_left.bind (run row17503Orientation.signs 8 0x809440939052438195418490918091309052508193a891a890a8928551a4a943954354a15381438182a093a851a851a4a94384a154a140a1a081a251))).map Grid.toRows)
private def box17503_14_gram2514_run0 : Option (Grid 11) := box17503_14_gram2514_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2514_run0_eq : (box17503_14_gram2513_left.bind (run row17503Orientation.signs 8 0x809440939052438195418490918091309052508193a891a890a8928551a4a943954354a15381438182a093a851a851a4a94384a154a140a1a081a251)) = box17503_14_gram2514_run0 := by decide +kernel

private def box17503_14_gram2514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2514_run0.bind (run row17503Orientation.signs 8 0x809440939052438195418490918091309052508193a891a890a8928551a4a943954354a15381438182a093a8))).map Grid.toRows)
private def box17503_14_gram2514_run8 : Option (Grid 11) := box17503_14_gram2514_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2514_run8_eq : (box17503_14_gram2514_run0.bind (run row17503Orientation.signs 8 0x809440939052438195418490918091309052508193a891a890a8928551a4a943954354a15381438182a093a8)) = box17503_14_gram2514_run8 := by decide +kernel

private def box17503_14_gram2514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2514_run8.bind (run row17503Orientation.signs 8 0x809440939052438195418490918091309052508193a891a890a89285))).map Grid.toRows)
private def box17503_14_gram2514_run16 : Option (Grid 11) := box17503_14_gram2514_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2514_run16_eq : (box17503_14_gram2514_run8.bind (run row17503Orientation.signs 8 0x809440939052438195418490918091309052508193a891a890a89285)) = box17503_14_gram2514_run16 := by decide +kernel

private def box17503_14_gram2514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2514_run16.bind (run row17503Orientation.signs 6 0x809440939052438195418490))).map Grid.toRows)
private def box17503_14_gram2514_run24 : Option (Grid 11) := box17503_14_gram2514_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2514_run24_eq : (box17503_14_gram2514_run16.bind (run row17503Orientation.signs 6 0x809440939052438195418490)) = box17503_14_gram2514_run24 := by decide +kernel

private theorem box17503_14_gram2514_run : box17503_14_gram2513_left.bind (run row17503Orientation.signs 30 0x809440939052438195418490918091309052508193a891a890a8928551a4a943954354a15381438182a093a851a851a4a94384a154a140a1a081a251) = box17503_14_gram2514_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x809440939052438195418490918091309052508193a891a890a8928551a4a943954354a15381438182a093a851a851a4a94384a154a140a1a081a251 box17503_14_gram2514_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x809440939052438195418490918091309052508193a891a890a8928551a4a943954354a15381438182a093a8 box17503_14_gram2514_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x809440939052438195418490918091309052508193a891a890a89285 box17503_14_gram2514_run16_eq (box17503_14_gram2514_run24_eq)))

def box17503_14_gram2514 : Tree 11 := .close 30 0x809440939052438195418490918091309052508193a891a890a8928551a4a943954354a15381438182a093a851a851a4a94384a154a140a1a081a251
private theorem box17503_14_gram2514_checked : box17503_14_gram2514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2513_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2514_run (by decide +kernel)

private def box17503_14_gram2515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2513_right.bind (run row17503Orientation.signs 8 0x40939052508143514051503195a893a890a851a492a3a943954354a15381438193a851a4a94384a154a1a381a251))).map Grid.toRows)
private def box17503_14_gram2515_run0 : Option (Grid 11) := box17503_14_gram2515_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2515_run0_eq : (box17503_14_gram2513_right.bind (run row17503Orientation.signs 8 0x40939052508143514051503195a893a890a851a492a3a943954354a15381438193a851a4a94384a154a1a381a251)) = box17503_14_gram2515_run0 := by decide +kernel

private def box17503_14_gram2515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2515_run0.bind (run row17503Orientation.signs 8 0x40939052508143514051503195a893a890a851a492a3a943954354a15381))).map Grid.toRows)
private def box17503_14_gram2515_run8 : Option (Grid 11) := box17503_14_gram2515_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2515_run8_eq : (box17503_14_gram2515_run0.bind (run row17503Orientation.signs 8 0x40939052508143514051503195a893a890a851a492a3a943954354a15381)) = box17503_14_gram2515_run8 := by decide +kernel

private def box17503_14_gram2515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2515_run8.bind (run row17503Orientation.signs 7 0x40939052508143514051503195a8))).map Grid.toRows)
private def box17503_14_gram2515_run16 : Option (Grid 11) := box17503_14_gram2515_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2515_run16_eq : (box17503_14_gram2515_run8.bind (run row17503Orientation.signs 7 0x40939052508143514051503195a8)) = box17503_14_gram2515_run16 := by decide +kernel

private theorem box17503_14_gram2515_run : box17503_14_gram2513_right.bind (run row17503Orientation.signs 23 0x40939052508143514051503195a893a890a851a492a3a943954354a15381438193a851a4a94384a154a1a381a251) = box17503_14_gram2515_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x40939052508143514051503195a893a890a851a492a3a943954354a15381438193a851a4a94384a154a1a381a251 box17503_14_gram2515_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x40939052508143514051503195a893a890a851a492a3a943954354a15381 box17503_14_gram2515_run8_eq (box17503_14_gram2515_run16_eq))

def box17503_14_gram2515 : Tree 11 := .close 23 0x40939052508143514051503195a893a890a851a492a3a943954354a15381438193a851a4a94384a154a1a381a251
private theorem box17503_14_gram2515_checked : box17503_14_gram2515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2513_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2515_run (by decide +kernel)

def box17503_14_gram2513 : Tree 11 := .split 17 0x21505081503151a454a193a851a454a14381a94153a891a851a891a4a38193818031 1 10 (169844946527899) box17503_14_gram2514 box17503_14_gram2515
private theorem box17503_14_gram2513_checked : box17503_14_gram2513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2507_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2513_run box17503_14_gram2513_left_eq box17503_14_gram2513_right_eq box17503_14_gram2514_checked box17503_14_gram2515_checked

def box17503_14_gram2507 : Tree 11 := .split 5 0x51a454a195a851a8a285 1 8 (164730420639040) box17503_14_gram2508 box17503_14_gram2513
private theorem box17503_14_gram2507_checked : box17503_14_gram2507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2506_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2507_run box17503_14_gram2507_left_eq box17503_14_gram2507_right_eq box17503_14_gram2508_checked box17503_14_gram2513_checked

private def box17503_14_gram2516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2506_right.bind (run row17503Orientation.signs 8 0x32544251a94151a4918354a1938151a4918354a1938153a851a8a285918487a384a1))).map Grid.toRows)
private def box17503_14_gram2516_run0 : Option (Grid 11) := box17503_14_gram2516_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2516_run0_eq : (box17503_14_gram2506_right.bind (run row17503Orientation.signs 8 0x32544251a94151a4918354a1938151a4918354a1938153a851a8a285918487a384a1)) = box17503_14_gram2516_run0 := by decide +kernel

private def box17503_14_gram2516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2516_run0.bind (run row17503Orientation.signs 8 0x32544251a94151a4918354a1938151a49183))).map Grid.toRows)
private def box17503_14_gram2516_run8 : Option (Grid 11) := box17503_14_gram2516_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2516_run8_eq : (box17503_14_gram2516_run0.bind (run row17503Orientation.signs 8 0x32544251a94151a4918354a1938151a49183)) = box17503_14_gram2516_run8 := by decide +kernel

private def box17503_14_gram2516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2516_run8.bind (run row17503Orientation.signs 1 0x3254))).map Grid.toRows)
private def box17503_14_gram2516_run16 : Option (Grid 11) := box17503_14_gram2516_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2516_run16_eq : (box17503_14_gram2516_run8.bind (run row17503Orientation.signs 1 0x3254)) = box17503_14_gram2516_run16 := by decide +kernel

private theorem box17503_14_gram2516_run : box17503_14_gram2506_right.bind (run row17503Orientation.signs 17 0x32544251a94151a4918354a1938151a4918354a1938153a851a8a285918487a384a1) = box17503_14_gram2516_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x32544251a94151a4918354a1938151a4918354a1938153a851a8a285918487a384a1 box17503_14_gram2516_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x32544251a94151a4918354a1938151a49183 box17503_14_gram2516_run8_eq (box17503_14_gram2516_run16_eq))

private def box17503_14_gram2516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2516_run16 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2516_left : Option (Grid 11) := box17503_14_gram2516_leftRows.map Grid.ofRows
private theorem box17503_14_gram2516_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2516_run16 0 0 1 8 (164730420639040) false = box17503_14_gram2516_left := by decide +kernel

private def box17503_14_gram2516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2516_run16 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2516_right : Option (Grid 11) := box17503_14_gram2516_rightRows.map Grid.ofRows
private theorem box17503_14_gram2516_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2516_run16 0 0 1 8 (164730420639040) true = box17503_14_gram2516_right := by decide +kernel

private def box17503_14_gram2517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2516_left.bind (run row17503Orientation.signs 8 0x2130612093a851a4325454a143814251a941213051a89184325484a1a3814381a0815081425180312130))).map Grid.toRows)
private def box17503_14_gram2517_run0 : Option (Grid 11) := box17503_14_gram2517_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2517_run0_eq : (box17503_14_gram2516_left.bind (run row17503Orientation.signs 8 0x2130612093a851a4325454a143814251a941213051a89184325484a1a3814381a0815081425180312130)) = box17503_14_gram2517_run0 := by decide +kernel

private def box17503_14_gram2517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2517_run0.bind (run row17503Orientation.signs 8 0x2130612093a851a4325454a143814251a941213051a891843254))).map Grid.toRows)
private def box17503_14_gram2517_run8 : Option (Grid 11) := box17503_14_gram2517_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2517_run8_eq : (box17503_14_gram2517_run0.bind (run row17503Orientation.signs 8 0x2130612093a851a4325454a143814251a941213051a891843254)) = box17503_14_gram2517_run8 := by decide +kernel

private def box17503_14_gram2517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2517_run8.bind (run row17503Orientation.signs 5 0x2130612093a851a43254))).map Grid.toRows)
private def box17503_14_gram2517_run16 : Option (Grid 11) := box17503_14_gram2517_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2517_run16_eq : (box17503_14_gram2517_run8.bind (run row17503Orientation.signs 5 0x2130612093a851a43254)) = box17503_14_gram2517_run16 := by decide +kernel

private theorem box17503_14_gram2517_run : box17503_14_gram2516_left.bind (run row17503Orientation.signs 21 0x2130612093a851a4325454a143814251a941213051a89184325484a1a3814381a0815081425180312130) = box17503_14_gram2517_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x2130612093a851a4325454a143814251a941213051a89184325484a1a3814381a0815081425180312130 box17503_14_gram2517_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x2130612093a851a4325454a143814251a941213051a891843254 box17503_14_gram2517_run8_eq (box17503_14_gram2517_run16_eq))

private def box17503_14_gram2517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2517_run16 0 0 1 10 (169844946527899) false).map Grid.toRows)
private def box17503_14_gram2517_left : Option (Grid 11) := box17503_14_gram2517_leftRows.map Grid.ofRows
private theorem box17503_14_gram2517_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2517_run16 0 0 1 10 (169844946527899) false = box17503_14_gram2517_left := by decide +kernel

private def box17503_14_gram2517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2517_run16 0 0 1 10 (169844946527899) true).map Grid.toRows)
private def box17503_14_gram2517_right : Option (Grid 11) := box17503_14_gram2517_rightRows.map Grid.ofRows
private theorem box17503_14_gram2517_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2517_run16 0 0 1 10 (169844946527899) true = box17503_14_gram2517_right := by decide +kernel

private def box17503_14_gram2518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2517_left.bind (run row17503Orientation.signs 8 0x80949062923121306054918354a16571405132a075a851a850a851a454a1a081a251))).map Grid.toRows)
private def box17503_14_gram2518_run0 : Option (Grid 11) := box17503_14_gram2518_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2518_run0_eq : (box17503_14_gram2517_left.bind (run row17503Orientation.signs 8 0x80949062923121306054918354a16571405132a075a851a850a851a454a1a081a251)) = box17503_14_gram2518_run0 := by decide +kernel

private def box17503_14_gram2518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2518_run0.bind (run row17503Orientation.signs 8 0x80949062923121306054918354a165714051))).map Grid.toRows)
private def box17503_14_gram2518_run8 : Option (Grid 11) := box17503_14_gram2518_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2518_run8_eq : (box17503_14_gram2518_run0.bind (run row17503Orientation.signs 8 0x80949062923121306054918354a165714051)) = box17503_14_gram2518_run8 := by decide +kernel

private def box17503_14_gram2518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2518_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram2518_run16 : Option (Grid 11) := box17503_14_gram2518_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2518_run16_eq : (box17503_14_gram2518_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram2518_run16 := by decide +kernel

private theorem box17503_14_gram2518_run : box17503_14_gram2517_left.bind (run row17503Orientation.signs 17 0x80949062923121306054918354a16571405132a075a851a850a851a454a1a081a251) = box17503_14_gram2518_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80949062923121306054918354a16571405132a075a851a850a851a454a1a081a251 box17503_14_gram2518_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80949062923121306054918354a165714051 box17503_14_gram2518_run8_eq (box17503_14_gram2518_run16_eq))

def box17503_14_gram2518 : Tree 11 := .close 17 0x80949062923121306054918354a16571405132a075a851a850a851a454a1a081a251
private theorem box17503_14_gram2518_checked : box17503_14_gram2518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2517_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2518_run (by decide +kernel)

private def box17503_14_gram2519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2517_right.bind (run row17503Orientation.signs 8 0x906292312150321090a851a4605421939183a94354a1438150816571405132a0213075a893a851a850a851a491843254a94387a184a154a1a381a251a041))).map Grid.toRows)
private def box17503_14_gram2519_run0 : Option (Grid 11) := box17503_14_gram2519_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2519_run0_eq : (box17503_14_gram2517_right.bind (run row17503Orientation.signs 8 0x906292312150321090a851a4605421939183a94354a1438150816571405132a0213075a893a851a850a851a491843254a94387a184a154a1a381a251a041)) = box17503_14_gram2519_run0 := by decide +kernel

private def box17503_14_gram2519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2519_run0.bind (run row17503Orientation.signs 8 0x906292312150321090a851a4605421939183a94354a1438150816571405132a0213075a893a851a850a851a49184))).map Grid.toRows)
private def box17503_14_gram2519_run8 : Option (Grid 11) := box17503_14_gram2519_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2519_run8_eq : (box17503_14_gram2519_run0.bind (run row17503Orientation.signs 8 0x906292312150321090a851a4605421939183a94354a1438150816571405132a0213075a893a851a850a851a49184)) = box17503_14_gram2519_run8 := by decide +kernel

private def box17503_14_gram2519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2519_run8.bind (run row17503Orientation.signs 8 0x906292312150321090a851a4605421939183a94354a14381508165714051))).map Grid.toRows)
private def box17503_14_gram2519_run16 : Option (Grid 11) := box17503_14_gram2519_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2519_run16_eq : (box17503_14_gram2519_run8.bind (run row17503Orientation.signs 8 0x906292312150321090a851a4605421939183a94354a14381508165714051)) = box17503_14_gram2519_run16 := by decide +kernel

private def box17503_14_gram2519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2519_run16.bind (run row17503Orientation.signs 7 0x906292312150321090a851a46054))).map Grid.toRows)
private def box17503_14_gram2519_run24 : Option (Grid 11) := box17503_14_gram2519_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2519_run24_eq : (box17503_14_gram2519_run16.bind (run row17503Orientation.signs 7 0x906292312150321090a851a46054)) = box17503_14_gram2519_run24 := by decide +kernel

private theorem box17503_14_gram2519_run : box17503_14_gram2517_right.bind (run row17503Orientation.signs 31 0x906292312150321090a851a4605421939183a94354a1438150816571405132a0213075a893a851a850a851a491843254a94387a184a154a1a381a251a041) = box17503_14_gram2519_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x906292312150321090a851a4605421939183a94354a1438150816571405132a0213075a893a851a850a851a491843254a94387a184a154a1a381a251a041 box17503_14_gram2519_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x906292312150321090a851a4605421939183a94354a1438150816571405132a0213075a893a851a850a851a49184 box17503_14_gram2519_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x906292312150321090a851a4605421939183a94354a14381508165714051 box17503_14_gram2519_run16_eq (box17503_14_gram2519_run24_eq)))

def box17503_14_gram2519 : Tree 11 := .close 31 0x906292312150321090a851a4605421939183a94354a1438150816571405132a0213075a893a851a850a851a491843254a94387a184a154a1a381a251a041
private theorem box17503_14_gram2519_checked : box17503_14_gram2519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2517_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2519_run (by decide +kernel)

def box17503_14_gram2517 : Tree 11 := .split 21 0x2130612093a851a4325454a143814251a941213051a89184325484a1a3814381a0815081425180312130 1 10 (169844946527899) box17503_14_gram2518 box17503_14_gram2519
private theorem box17503_14_gram2517_checked : box17503_14_gram2517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2516_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2517_run box17503_14_gram2517_left_eq box17503_14_gram2517_right_eq box17503_14_gram2518_checked box17503_14_gram2519_checked

private def box17503_14_gram2520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2516_right.bind (run row17503Orientation.signs 8 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a94150312150612075a893a851a850a882a5918487a184a1a381a0815081a25180312130))).map Grid.toRows)
private def box17503_14_gram2520_run0 : Option (Grid 11) := box17503_14_gram2520_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2520_run0_eq : (box17503_14_gram2516_right.bind (run row17503Orientation.signs 8 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a94150312150612075a893a851a850a882a5918487a184a1a381a0815081a25180312130)) = box17503_14_gram2520_run0 := by decide +kernel

private def box17503_14_gram2520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2520_run0.bind (run row17503Orientation.signs 8 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a94150312150612075a893a851a850a882a59184))).map Grid.toRows)
private def box17503_14_gram2520_run8 : Option (Grid 11) := box17503_14_gram2520_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2520_run8_eq : (box17503_14_gram2520_run0.bind (run row17503Orientation.signs 8 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a94150312150612075a893a851a850a882a59184)) = box17503_14_gram2520_run8 := by decide +kernel

private def box17503_14_gram2520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2520_run8.bind (run row17503Orientation.signs 8 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a9415031))).map Grid.toRows)
private def box17503_14_gram2520_run16 : Option (Grid 11) := box17503_14_gram2520_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2520_run16_eq : (box17503_14_gram2520_run8.bind (run row17503Orientation.signs 8 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a9415031)) = box17503_14_gram2520_run16 := by decide +kernel

private def box17503_14_gram2520_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2520_run16.bind (run row17503Orientation.signs 8 0x80944093906243514051503193a892a890a882a5928551a46054a9439543))).map Grid.toRows)
private def box17503_14_gram2520_run24 : Option (Grid 11) := box17503_14_gram2520_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2520_run24_eq : (box17503_14_gram2520_run16.bind (run row17503Orientation.signs 8 0x80944093906243514051503193a892a890a882a5928551a46054a9439543)) = box17503_14_gram2520_run24 := by decide +kernel

private def box17503_14_gram2520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2520_run24.bind (run row17503Orientation.signs 7 0x80944093906243514051503193a8))).map Grid.toRows)
private def box17503_14_gram2520_run32 : Option (Grid 11) := box17503_14_gram2520_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2520_run32_eq : (box17503_14_gram2520_run24.bind (run row17503Orientation.signs 7 0x80944093906243514051503193a8)) = box17503_14_gram2520_run32 := by decide +kernel

private theorem box17503_14_gram2520_run : box17503_14_gram2516_right.bind (run row17503Orientation.signs 39 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a94150312150612075a893a851a850a882a5918487a184a1a381a0815081a25180312130) = box17503_14_gram2520_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a94150312150612075a893a851a850a882a5918487a184a1a381a0815081a25180312130 box17503_14_gram2520_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a94150312150612075a893a851a850a882a59184 box17503_14_gram2520_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a9415031 box17503_14_gram2520_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093906243514051503193a892a890a882a5928551a46054a9439543 box17503_14_gram2520_run24_eq (box17503_14_gram2520_run32_eq))))

def box17503_14_gram2520 : Tree 11 := .close 39 0x80944093906243514051503193a892a890a882a5928551a46054a943954354a1538143816571a2514051a94150312150612075a893a851a850a882a5918487a184a1a381a0815081a25180312130
private theorem box17503_14_gram2520_checked : box17503_14_gram2520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2516_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2520_run (by decide +kernel)

def box17503_14_gram2516 : Tree 11 := .split 17 0x32544251a94151a4918354a1938151a4918354a1938153a851a8a285918487a384a1 1 8 (164730420639040) box17503_14_gram2517 box17503_14_gram2520
private theorem box17503_14_gram2516_checked : box17503_14_gram2516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2506_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2516_run box17503_14_gram2516_left_eq box17503_14_gram2516_right_eq box17503_14_gram2517_checked box17503_14_gram2520_checked

def box17503_14_gram2506 : Tree 11 := .split 3 0x904140a1a041 8 10 (-15741129565987) box17503_14_gram2507 box17503_14_gram2516
theorem box17503_14_gram2506_checked : box17503_14_gram2506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2482_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2506_run box17503_14_gram2506_left_eq box17503_14_gram2506_right_eq box17503_14_gram2507_checked box17503_14_gram2516_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
