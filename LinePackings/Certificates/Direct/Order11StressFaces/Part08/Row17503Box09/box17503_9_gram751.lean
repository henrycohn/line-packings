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
private theorem box17503_9_gram751_run : box17503_9_gram721_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram721_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram721_right

private def box17503_9_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram721_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram751_left : Option (Grid 11) := box17503_9_gram751_leftRows.map Grid.ofRows
private theorem box17503_9_gram751_left_eq : splitChild? row17503Orientation.signs box17503_9_gram721_right 0 0 1 8 (125347651575098) false = box17503_9_gram751_left := by decide +kernel

private def box17503_9_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram721_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram751_right : Option (Grid 11) := box17503_9_gram751_rightRows.map Grid.ofRows
private theorem box17503_9_gram751_right_eq : splitChild? row17503Orientation.signs box17503_9_gram721_right 0 0 1 8 (125347651575098) true = box17503_9_gram751_right := by decide +kernel

private def box17503_9_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram751_left.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_9_gram752_run0 : Option (Grid 11) := box17503_9_gram752_run0Rows.map Grid.ofRows
private theorem box17503_9_gram752_run0_eq : (box17503_9_gram751_left.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_9_gram752_run0 := by decide +kernel

private theorem box17503_9_gram752_run : box17503_9_gram751_left.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_9_gram752_run0 :=
  box17503_9_gram752_run0_eq

private def box17503_9_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram752_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram752_left : Option (Grid 11) := box17503_9_gram752_leftRows.map Grid.ofRows
private theorem box17503_9_gram752_left_eq : splitChild? row17503Orientation.signs box17503_9_gram752_run0 0 0 1 10 (135645544046627) false = box17503_9_gram752_left := by decide +kernel

private def box17503_9_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram752_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram752_right : Option (Grid 11) := box17503_9_gram752_rightRows.map Grid.ofRows
private theorem box17503_9_gram752_right_eq : splitChild? row17503Orientation.signs box17503_9_gram752_run0 0 0 1 10 (135645544046627) true = box17503_9_gram752_right := by decide +kernel

private def box17503_9_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram752_left.bind (run row17503Orientation.signs 2 0x904184a1))).map Grid.toRows)
private def box17503_9_gram753_run0 : Option (Grid 11) := box17503_9_gram753_run0Rows.map Grid.ofRows
private theorem box17503_9_gram753_run0_eq : (box17503_9_gram752_left.bind (run row17503Orientation.signs 2 0x904184a1)) = box17503_9_gram753_run0 := by decide +kernel

private theorem box17503_9_gram753_run : box17503_9_gram752_left.bind (run row17503Orientation.signs 2 0x904184a1) = box17503_9_gram753_run0 :=
  box17503_9_gram753_run0_eq

private def box17503_9_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram753_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram753_left : Option (Grid 11) := box17503_9_gram753_leftRows.map Grid.ofRows
private theorem box17503_9_gram753_left_eq : splitChild? row17503Orientation.signs box17503_9_gram753_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram753_left := by decide +kernel

private def box17503_9_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram753_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram753_right : Option (Grid 11) := box17503_9_gram753_rightRows.map Grid.ofRows
private theorem box17503_9_gram753_right_eq : splitChild? row17503Orientation.signs box17503_9_gram753_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram753_right := by decide +kernel

private def box17503_9_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram753_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285918484a082a0a980a285954393814381408184a082a054a1a25153a851a850a8a381a081))).map Grid.toRows)
private def box17503_9_gram754_run0 : Option (Grid 11) := box17503_9_gram754_run0Rows.map Grid.ofRows
private theorem box17503_9_gram754_run0_eq : (box17503_9_gram753_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285918484a082a0a980a285954393814381408184a082a054a1a25153a851a850a8a381a081)) = box17503_9_gram754_run0 := by decide +kernel

private def box17503_9_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram754_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285918484a082a0a980a285954393814381408184a0))).map Grid.toRows)
private def box17503_9_gram754_run8 : Option (Grid 11) := box17503_9_gram754_run8Rows.map Grid.ofRows
private theorem box17503_9_gram754_run8_eq : (box17503_9_gram754_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285918484a082a0a980a285954393814381408184a0)) = box17503_9_gram754_run8 := by decide +kernel

private def box17503_9_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram754_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285918484a0))).map Grid.toRows)
private def box17503_9_gram754_run16 : Option (Grid 11) := box17503_9_gram754_run16Rows.map Grid.ofRows
private theorem box17503_9_gram754_run16_eq : (box17503_9_gram754_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285918484a0)) = box17503_9_gram754_run16 := by decide +kernel

private theorem box17503_9_gram754_run : box17503_9_gram753_left.bind (run row17503Orientation.signs 24 0x809490a2905292a121a0a285918484a082a0a980a285954393814381408184a082a054a1a25153a851a850a8a381a081) = box17503_9_gram754_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a121a0a285918484a082a0a980a285954393814381408184a082a054a1a25153a851a850a8a381a081 box17503_9_gram754_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a121a0a285918484a082a0a980a285954393814381408184a0 box17503_9_gram754_run8_eq (box17503_9_gram754_run16_eq))

def box17503_9_gram754 : Tree 11 := .close 24 0x809490a2905292a121a0a285918484a082a0a980a285954393814381408184a082a054a1a25153a851a850a8a381a081
private theorem box17503_9_gram754_checked : box17503_9_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram753_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram754_run (by decide +kernel)

private def box17503_9_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram753_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a0a285918495439381438184a082a054a14081a25184a053a851a850a8a381a0814081))).map Grid.toRows)
private def box17503_9_gram755_run0 : Option (Grid 11) := box17503_9_gram755_run0Rows.map Grid.ofRows
private theorem box17503_9_gram755_run0_eq : (box17503_9_gram753_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a0a285918495439381438184a082a054a14081a25184a053a851a850a8a381a0814081)) = box17503_9_gram755_run0 := by decide +kernel

private def box17503_9_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram755_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a0a285918495439381438184a082a054a14081))).map Grid.toRows)
private def box17503_9_gram755_run8 : Option (Grid 11) := box17503_9_gram755_run8Rows.map Grid.ofRows
private theorem box17503_9_gram755_run8_eq : (box17503_9_gram755_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a0a285918495439381438184a082a054a14081)) = box17503_9_gram755_run8 := by decide +kernel

private def box17503_9_gram755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram755_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a0a285))).map Grid.toRows)
private def box17503_9_gram755_run16 : Option (Grid 11) := box17503_9_gram755_run16Rows.map Grid.ofRows
private theorem box17503_9_gram755_run16_eq : (box17503_9_gram755_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a0a285)) = box17503_9_gram755_run16 := by decide +kernel

private def box17503_9_gram755_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram755_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_9_gram755_run24 : Option (Grid 11) := box17503_9_gram755_run24Rows.map Grid.ofRows
private theorem box17503_9_gram755_run24_eq : (box17503_9_gram755_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_9_gram755_run24 := by decide +kernel

private theorem box17503_9_gram755_run : box17503_9_gram753_right.bind (run row17503Orientation.signs 25 0x4098809490a2905292a1a981408121a0a285918495439381438184a082a054a14081a25184a053a851a850a8a381a0814081) = box17503_9_gram755_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4098809490a2905292a1a981408121a0a285918495439381438184a082a054a14081a25184a053a851a850a8a381a0814081 box17503_9_gram755_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4098809490a2905292a1a981408121a0a285918495439381438184a082a054a14081 box17503_9_gram755_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809490a2905292a1a981408121a0a285 box17503_9_gram755_run16_eq (box17503_9_gram755_run24_eq)))

def box17503_9_gram755 : Tree 11 := .close 25 0x4098809490a2905292a1a981408121a0a285918495439381438184a082a054a14081a25184a053a851a850a8a381a0814081
private theorem box17503_9_gram755_checked : box17503_9_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram753_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram755_run (by decide +kernel)

def box17503_9_gram753 : Tree 11 := .split 2 0x904184a1 8 10 (-110497207829158) box17503_9_gram754 box17503_9_gram755
private theorem box17503_9_gram753_checked : box17503_9_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram752_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram753_run box17503_9_gram753_left_eq box17503_9_gram753_right_eq box17503_9_gram754_checked box17503_9_gram755_checked

private def box17503_9_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram752_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_9_gram756_run0 : Option (Grid 11) := box17503_9_gram756_run0Rows.map Grid.ofRows
private theorem box17503_9_gram756_run0_eq : (box17503_9_gram752_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_9_gram756_run0 := by decide +kernel

private theorem box17503_9_gram756_run : box17503_9_gram752_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_9_gram756_run0 :=
  box17503_9_gram756_run0_eq

private def box17503_9_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram756_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram756_left : Option (Grid 11) := box17503_9_gram756_leftRows.map Grid.ofRows
private theorem box17503_9_gram756_left_eq : splitChild? row17503Orientation.signs box17503_9_gram756_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram756_left := by decide +kernel

private def box17503_9_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram756_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram756_right : Option (Grid 11) := box17503_9_gram756_rightRows.map Grid.ofRows
private theorem box17503_9_gram756_right_eq : splitChild? row17503Orientation.signs box17503_9_gram756_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram756_right := by decide +kernel

private def box17503_9_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram756_left.bind (run row17503Orientation.signs 5 0xa251904151a882a584a1))).map Grid.toRows)
private def box17503_9_gram757_run0 : Option (Grid 11) := box17503_9_gram757_run0Rows.map Grid.ofRows
private theorem box17503_9_gram757_run0_eq : (box17503_9_gram756_left.bind (run row17503Orientation.signs 5 0xa251904151a882a584a1)) = box17503_9_gram757_run0 := by decide +kernel

private theorem box17503_9_gram757_run : box17503_9_gram756_left.bind (run row17503Orientation.signs 5 0xa251904151a882a584a1) = box17503_9_gram757_run0 :=
  box17503_9_gram757_run0_eq

private def box17503_9_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram757_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram757_left : Option (Grid 11) := box17503_9_gram757_leftRows.map Grid.ofRows
private theorem box17503_9_gram757_left_eq : splitChild? row17503Orientation.signs box17503_9_gram757_run0 0 0 1 8 (113152862739230) false = box17503_9_gram757_left := by decide +kernel

private def box17503_9_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram757_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram757_right : Option (Grid 11) := box17503_9_gram757_rightRows.map Grid.ofRows
private theorem box17503_9_gram757_right_eq : splitChild? row17503Orientation.signs box17503_9_gram757_run0 0 0 1 8 (113152862739230) true = box17503_9_gram757_right := by decide +kernel

private def box17503_9_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram757_left.bind (run row17503Orientation.signs 8 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a193814381a25184a082a0a980215053a851a850a8918484a1a381a08140818031))).map Grid.toRows)
private def box17503_9_gram758_run0 : Option (Grid 11) := box17503_9_gram758_run0Rows.map Grid.ofRows
private theorem box17503_9_gram758_run0_eq : (box17503_9_gram757_left.bind (run row17503Orientation.signs 8 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a193814381a25184a082a0a980215053a851a850a8918484a1a381a08140818031)) = box17503_9_gram758_run0 := by decide +kernel

private def box17503_9_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram758_run0.bind (run row17503Orientation.signs 8 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a193814381a25184a082a0a980215053a8))).map Grid.toRows)
private def box17503_9_gram758_run8 : Option (Grid 11) := box17503_9_gram758_run8Rows.map Grid.ofRows
private theorem box17503_9_gram758_run8_eq : (box17503_9_gram758_run0.bind (run row17503Orientation.signs 8 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a193814381a25184a082a0a980215053a8)) = box17503_9_gram758_run8 := by decide +kernel

private def box17503_9_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram758_run8.bind (run row17503Orientation.signs 8 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a1))).map Grid.toRows)
private def box17503_9_gram758_run16 : Option (Grid 11) := box17503_9_gram758_run16Rows.map Grid.ofRows
private theorem box17503_9_gram758_run16_eq : (box17503_9_gram758_run8.bind (run row17503Orientation.signs 8 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a1)) = box17503_9_gram758_run16 := by decide +kernel

private def box17503_9_gram758_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram758_run16.bind (run row17503Orientation.signs 8 0x5092958292a19081a92182a0a9802180a920a285))).map Grid.toRows)
private def box17503_9_gram758_run24 : Option (Grid 11) := box17503_9_gram758_run24Rows.map Grid.ofRows
private theorem box17503_9_gram758_run24_eq : (box17503_9_gram758_run16.bind (run row17503Orientation.signs 8 0x5092958292a19081a92182a0a9802180a920a285)) = box17503_9_gram758_run24 := by decide +kernel

private def box17503_9_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram758_run24.bind (run row17503Orientation.signs 2 0x50929582))).map Grid.toRows)
private def box17503_9_gram758_run32 : Option (Grid 11) := box17503_9_gram758_run32Rows.map Grid.ofRows
private theorem box17503_9_gram758_run32_eq : (box17503_9_gram758_run24.bind (run row17503Orientation.signs 2 0x50929582)) = box17503_9_gram758_run32 := by decide +kernel

private theorem box17503_9_gram758_run : box17503_9_gram757_left.bind (run row17503Orientation.signs 34 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a193814381a25184a082a0a980215053a851a850a8918484a1a381a08140818031) = box17503_9_gram758_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a193814381a25184a082a0a980215053a851a850a8918484a1a381a08140818031 box17503_9_gram758_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a193814381a25184a082a0a980215053a8 box17503_9_gram758_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a1 box17503_9_gram758_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5092958292a19081a92182a0a9802180a920a285 box17503_9_gram758_run24_eq (box17503_9_gram758_run32_eq))))

def box17503_9_gram758 : Tree 11 := .close 34 0x5092958292a19081a92182a0a9802180a920a28592859184908495439062605254a192a193814381a25184a082a0a980215053a851a850a8918484a1a381a08140818031
private theorem box17503_9_gram758_checked : box17503_9_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram757_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram758_run (by decide +kernel)

private def box17503_9_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram757_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954354a19381438182a0a98053a891a850a884a1a381a08140818031))).map Grid.toRows)
private def box17503_9_gram759_run0 : Option (Grid 11) := box17503_9_gram759_run0Rows.map Grid.ofRows
private theorem box17503_9_gram759_run0_eq : (box17503_9_gram757_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954354a19381438182a0a98053a891a850a884a1a381a08140818031)) = box17503_9_gram759_run0 := by decide +kernel

private def box17503_9_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram759_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954354a19381438182a0a980))).map Grid.toRows)
private def box17503_9_gram759_run8 : Option (Grid 11) := box17503_9_gram759_run8Rows.map Grid.ofRows
private theorem box17503_9_gram759_run8_eq : (box17503_9_gram759_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954354a19381438182a0a980)) = box17503_9_gram759_run8 := by decide +kernel

private def box17503_9_gram759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram759_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_9_gram759_run16 : Option (Grid 11) := box17503_9_gram759_run16Rows.map Grid.ofRows
private theorem box17503_9_gram759_run16_eq : (box17503_9_gram759_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_9_gram759_run16 := by decide +kernel

private theorem box17503_9_gram759_run : box17503_9_gram757_right.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a285a943954354a19381438182a0a98053a891a850a884a1a381a08140818031) = box17503_9_gram759_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a285a943954354a19381438182a0a98053a891a850a884a1a381a08140818031 box17503_9_gram759_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a285a943954354a19381438182a0a980 box17503_9_gram759_run8_eq (box17503_9_gram759_run16_eq))

def box17503_9_gram759 : Tree 11 := .close 21 0x809490a2905292a121a0a285a943954354a19381438182a0a98053a891a850a884a1a381a08140818031
private theorem box17503_9_gram759_checked : box17503_9_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram757_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram759_run (by decide +kernel)

def box17503_9_gram757 : Tree 11 := .split 5 0xa251904151a882a584a1 1 8 (113152862739230) box17503_9_gram758 box17503_9_gram759
private theorem box17503_9_gram757_checked : box17503_9_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram756_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram757_run box17503_9_gram757_left_eq box17503_9_gram757_right_eq box17503_9_gram758_checked box17503_9_gram759_checked

private def box17503_9_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram756_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a2854381408184a082a0a28582a054a14081a251904184a053a851a850a8a381a081))).map Grid.toRows)
private def box17503_9_gram760_run0 : Option (Grid 11) := box17503_9_gram760_run0Rows.map Grid.ofRows
private theorem box17503_9_gram760_run0_eq : (box17503_9_gram756_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a2854381408184a082a0a28582a054a14081a251904184a053a851a850a8a381a081)) = box17503_9_gram760_run0 := by decide +kernel

private def box17503_9_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram760_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a2854381408184a082a0a28582a054a14081))).map Grid.toRows)
private def box17503_9_gram760_run8 : Option (Grid 11) := box17503_9_gram760_run8Rows.map Grid.ofRows
private theorem box17503_9_gram760_run8_eq : (box17503_9_gram760_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a2854381408184a082a0a28582a054a14081)) = box17503_9_gram760_run8 := by decide +kernel

private def box17503_9_gram760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram760_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a285))).map Grid.toRows)
private def box17503_9_gram760_run16 : Option (Grid 11) := box17503_9_gram760_run16Rows.map Grid.ofRows
private theorem box17503_9_gram760_run16_eq : (box17503_9_gram760_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a285)) = box17503_9_gram760_run16 := by decide +kernel

private def box17503_9_gram760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram760_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a1a941a2859184))).map Grid.toRows)
private def box17503_9_gram760_run24 : Option (Grid 11) := box17503_9_gram760_run24Rows.map Grid.ofRows
private theorem box17503_9_gram760_run24_eq : (box17503_9_gram760_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a1a941a2859184)) = box17503_9_gram760_run24 := by decide +kernel

private theorem box17503_9_gram760_run : box17503_9_gram756_right.bind (run row17503Orientation.signs 31 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a2854381408184a082a0a28582a054a14081a251904184a053a851a850a8a381a081) = box17503_9_gram760_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a2854381408184a082a0a28582a054a14081a251904184a053a851a850a8a381a081 box17503_9_gram760_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a2854381408184a082a0a28582a054a14081 box17503_9_gram760_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a285 box17503_9_gram760_run16_eq (box17503_9_gram760_run24_eq)))

def box17503_9_gram760 : Tree 11 := .close 31 0x809490a2905292a1a941a2859184954391a2938184a082a021a0a980a2854381408184a082a0a28582a054a14081a251904184a053a851a850a8a381a081
private theorem box17503_9_gram760_checked : box17503_9_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram756_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram760_run (by decide +kernel)

def box17503_9_gram756 : Tree 11 := .split 1 0x51a4 8 10 (-110497207829158) box17503_9_gram757 box17503_9_gram760
private theorem box17503_9_gram756_checked : box17503_9_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram752_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram756_run box17503_9_gram756_left_eq box17503_9_gram756_right_eq box17503_9_gram757_checked box17503_9_gram760_checked

def box17503_9_gram752 : Tree 11 := .split 4 0xa041408184a18031 1 10 (135645544046627) box17503_9_gram753 box17503_9_gram756
private theorem box17503_9_gram752_checked : box17503_9_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram751_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram752_run box17503_9_gram752_left_eq box17503_9_gram752_right_eq box17503_9_gram753_checked box17503_9_gram756_checked

private def box17503_9_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram751_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram761_run0 : Option (Grid 11) := box17503_9_gram761_run0Rows.map Grid.ofRows
private theorem box17503_9_gram761_run0_eq : (box17503_9_gram751_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram761_run0 := by decide +kernel

private theorem box17503_9_gram761_run : box17503_9_gram751_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram761_run0 :=
  box17503_9_gram761_run0_eq

private def box17503_9_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram761_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram761_left : Option (Grid 11) := box17503_9_gram761_leftRows.map Grid.ofRows
private theorem box17503_9_gram761_left_eq : splitChild? row17503Orientation.signs box17503_9_gram761_run0 0 0 1 10 (135645544046627) false = box17503_9_gram761_left := by decide +kernel

private def box17503_9_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram761_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram761_right : Option (Grid 11) := box17503_9_gram761_rightRows.map Grid.ofRows
private theorem box17503_9_gram761_right_eq : splitChild? row17503Orientation.signs box17503_9_gram761_run0 0 0 1 10 (135645544046627) true = box17503_9_gram761_right := by decide +kernel

private def box17503_9_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram761_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_9_gram762_run0 : Option (Grid 11) := box17503_9_gram762_run0Rows.map Grid.ofRows
private theorem box17503_9_gram762_run0_eq : (box17503_9_gram761_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_9_gram762_run0 := by decide +kernel

private theorem box17503_9_gram762_run : box17503_9_gram761_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_9_gram762_run0 :=
  box17503_9_gram762_run0_eq

private def box17503_9_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram762_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram762_left : Option (Grid 11) := box17503_9_gram762_leftRows.map Grid.ofRows
private theorem box17503_9_gram762_left_eq : splitChild? row17503Orientation.signs box17503_9_gram762_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram762_left := by decide +kernel

private def box17503_9_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram762_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram762_right : Option (Grid 11) := box17503_9_gram762_rightRows.map Grid.ofRows
private theorem box17503_9_gram762_right_eq : splitChild? row17503Orientation.signs box17503_9_gram762_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram762_right := by decide +kernel

private def box17503_9_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram762_left.bind (run row17503Orientation.signs 4 0x9031938191a8a285))).map Grid.toRows)
private def box17503_9_gram763_run0 : Option (Grid 11) := box17503_9_gram763_run0Rows.map Grid.ofRows
private theorem box17503_9_gram763_run0_eq : (box17503_9_gram762_left.bind (run row17503Orientation.signs 4 0x9031938191a8a285)) = box17503_9_gram763_run0 := by decide +kernel

private theorem box17503_9_gram763_run : box17503_9_gram762_left.bind (run row17503Orientation.signs 4 0x9031938191a8a285) = box17503_9_gram763_run0 :=
  box17503_9_gram763_run0_eq

private def box17503_9_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram763_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram763_left : Option (Grid 11) := box17503_9_gram763_leftRows.map Grid.ofRows
private theorem box17503_9_gram763_left_eq : splitChild? row17503Orientation.signs box17503_9_gram763_run0 0 0 1 8 (137542440410966) false = box17503_9_gram763_left := by decide +kernel

private def box17503_9_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram763_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram763_right : Option (Grid 11) := box17503_9_gram763_rightRows.map Grid.ofRows
private theorem box17503_9_gram763_right_eq : splitChild? row17503Orientation.signs box17503_9_gram763_run0 0 0 1 8 (137542440410966) true = box17503_9_gram763_right := by decide +kernel

private def box17503_9_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram763_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0a285a943954354a1438182a0a98053a851a850a884a1a3819381a08190818031))).map Grid.toRows)
private def box17503_9_gram764_run0 : Option (Grid 11) := box17503_9_gram764_run0Rows.map Grid.ofRows
private theorem box17503_9_gram764_run0_eq : (box17503_9_gram763_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0a285a943954354a1438182a0a98053a851a850a884a1a3819381a08190818031)) = box17503_9_gram764_run0 := by decide +kernel

private def box17503_9_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram764_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0a285a943954354a1438182a0a98053a8))).map Grid.toRows)
private def box17503_9_gram764_run8 : Option (Grid 11) := box17503_9_gram764_run8Rows.map Grid.ofRows
private theorem box17503_9_gram764_run8_eq : (box17503_9_gram764_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0a285a943954354a1438182a0a98053a8)) = box17503_9_gram764_run8 := by decide +kernel

private def box17503_9_gram764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram764_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0))).map Grid.toRows)
private def box17503_9_gram764_run16 : Option (Grid 11) := box17503_9_gram764_run16Rows.map Grid.ofRows
private theorem box17503_9_gram764_run16_eq : (box17503_9_gram764_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0)) = box17503_9_gram764_run16 := by decide +kernel

private def box17503_9_gram764_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram764_run16.bind (run row17503Orientation.signs 5 0x90a2a092905292a1a941))).map Grid.toRows)
private def box17503_9_gram764_run24 : Option (Grid 11) := box17503_9_gram764_run24Rows.map Grid.ofRows
private theorem box17503_9_gram764_run24_eq : (box17503_9_gram764_run16.bind (run row17503Orientation.signs 5 0x90a2a092905292a1a941)) = box17503_9_gram764_run24 := by decide +kernel

private theorem box17503_9_gram764_run : box17503_9_gram763_left.bind (run row17503Orientation.signs 29 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0a285a943954354a1438182a0a98053a851a850a884a1a3819381a08190818031) = box17503_9_gram764_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0a285a943954354a1438182a0a98053a851a850a884a1a3819381a08190818031 box17503_9_gram764_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0a285a943954354a1438182a0a98053a8 box17503_9_gram764_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0 box17503_9_gram764_run16_eq (box17503_9_gram764_run24_eq)))

def box17503_9_gram764 : Tree 11 := .close 29 0x90a2a092905292a1a94121a09180a920a285905292a182a021a0a285a943954354a1438182a0a98053a851a850a884a1a3819381a08190818031
private theorem box17503_9_gram764_checked : box17503_9_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram763_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram764_run (by decide +kernel)

private def box17503_9_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram763_right.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a17481938143819081a251215075a853a891a851a850a8718387a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram765_run0 : Option (Grid 11) := box17503_9_gram765_run0Rows.map Grid.ofRows
private theorem box17503_9_gram765_run0_eq : (box17503_9_gram763_right.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a17481938143819081a251215075a853a891a851a850a8718387a184a1a981a381a0818031)) = box17503_9_gram765_run0 := by decide +kernel

private def box17503_9_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram765_run0.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a17481938143819081a251215075a853a891a851a8))).map Grid.toRows)
private def box17503_9_gram765_run8 : Option (Grid 11) := box17503_9_gram765_run8Rows.map Grid.ofRows
private theorem box17503_9_gram765_run8_eq : (box17503_9_gram765_run0.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a17481938143819081a251215075a853a891a851a8)) = box17503_9_gram765_run8 := by decide +kernel

private def box17503_9_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram765_run8.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a174819381))).map Grid.toRows)
private def box17503_9_gram765_run16 : Option (Grid 11) := box17503_9_gram765_run16Rows.map Grid.ofRows
private theorem box17503_9_gram765_run16_eq : (box17503_9_gram765_run8.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a174819381)) = box17503_9_gram765_run16 := by decide +kernel

private def box17503_9_gram765_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram765_run16.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a285))).map Grid.toRows)
private def box17503_9_gram765_run24 : Option (Grid 11) := box17503_9_gram765_run24Rows.map Grid.ofRows
private theorem box17503_9_gram765_run24_eq : (box17503_9_gram765_run16.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a285)) = box17503_9_gram765_run24 := by decide +kernel

private def box17503_9_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram765_run24.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a1))).map Grid.toRows)
private def box17503_9_gram765_run32 : Option (Grid 11) := box17503_9_gram765_run32Rows.map Grid.ofRows
private theorem box17503_9_gram765_run32_eq : (box17503_9_gram765_run24.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a1)) = box17503_9_gram765_run32 := by decide +kernel

private def box17503_9_gram765_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram765_run32.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a09180))).map Grid.toRows)
private def box17503_9_gram765_run40 : Option (Grid 11) := box17503_9_gram765_run40Rows.map Grid.ofRows
private theorem box17503_9_gram765_run40_eq : (box17503_9_gram765_run32.bind (run row17503Orientation.signs 8 0x321032a92176a285619493817251519864a7a69292a1a94182a09180)) = box17503_9_gram765_run40 := by decide +kernel

private def box17503_9_gram765_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram765_run40.bind (run row17503Orientation.signs 6 0x321032a92176a28561949381))).map Grid.toRows)
private def box17503_9_gram765_run48 : Option (Grid 11) := box17503_9_gram765_run48Rows.map Grid.ofRows
private theorem box17503_9_gram765_run48_eq : (box17503_9_gram765_run40.bind (run row17503Orientation.signs 6 0x321032a92176a28561949381)) = box17503_9_gram765_run48 := by decide +kernel

private theorem box17503_9_gram765_run : box17503_9_gram763_right.bind (run row17503Orientation.signs 54 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a17481938143819081a251215075a853a891a851a850a8718387a184a1a981a381a0818031) = box17503_9_gram765_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a17481938143819081a251215075a853a891a851a850a8718387a184a1a981a381a0818031 box17503_9_gram765_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a17481938143819081a251215075a853a891a851a8 box17503_9_gram765_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a174819381 box17503_9_gram765_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a285 box17503_9_gram765_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a1 box17503_9_gram765_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a92176a285619493817251519864a7a69292a1a94182a09180 box17503_9_gram765_run40_eq (box17503_9_gram765_run48_eq))))))

def box17503_9_gram765 : Tree 11 := .close 54 0x321032a92176a285619493817251519864a7a69292a1a94182a091802130612032a995a8a0929052605292a19381a94191803210905292a121a0a28582a0a943954375a174a154a17481938143819081a251215075a853a891a851a850a8718387a184a1a981a381a0818031
private theorem box17503_9_gram765_checked : box17503_9_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram763_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram765_run (by decide +kernel)

def box17503_9_gram763 : Tree 11 := .split 4 0x9031938191a8a285 1 8 (137542440410966) box17503_9_gram764 box17503_9_gram765
private theorem box17503_9_gram763_checked : box17503_9_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram762_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram763_run box17503_9_gram763_left_eq box17503_9_gram763_right_eq box17503_9_gram764_checked box17503_9_gram765_checked

private def box17503_9_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram762_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a081a25153a891a851a8a08384a1a381))).map Grid.toRows)
private def box17503_9_gram766_run0 : Option (Grid 11) := box17503_9_gram766_run0Rows.map Grid.ofRows
private theorem box17503_9_gram766_run0_eq : (box17503_9_gram762_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a081a25153a891a851a8a08384a1a381)) = box17503_9_gram766_run0 := by decide +kernel

private def box17503_9_gram766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram766_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381))).map Grid.toRows)
private def box17503_9_gram766_run8 : Option (Grid 11) := box17503_9_gram766_run8Rows.map Grid.ofRows
private theorem box17503_9_gram766_run8_eq : (box17503_9_gram766_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381)) = box17503_9_gram766_run8 := by decide +kernel

private def box17503_9_gram766_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram766_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram766_run16 : Option (Grid 11) := box17503_9_gram766_run16Rows.map Grid.ofRows
private theorem box17503_9_gram766_run16_eq : (box17503_9_gram766_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram766_run16 := by decide +kernel

private theorem box17503_9_gram766_run : box17503_9_gram762_right.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a285903182a054a19381a081a25153a891a851a8a08384a1a381) = box17503_9_gram766_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a285903182a054a19381a081a25153a891a851a8a08384a1a381 box17503_9_gram766_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a285903182a054a19381 box17503_9_gram766_run8_eq (box17503_9_gram766_run16_eq))

private def box17503_9_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram766_run16 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram766_left : Option (Grid 11) := box17503_9_gram766_leftRows.map Grid.ofRows
private theorem box17503_9_gram766_left_eq : splitChild? row17503Orientation.signs box17503_9_gram766_run16 0 0 1 8 (137542440410966) false = box17503_9_gram766_left := by decide +kernel

private def box17503_9_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram766_run16 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram766_right : Option (Grid 11) := box17503_9_gram766_rightRows.map Grid.ofRows
private theorem box17503_9_gram766_right_eq : splitChild? row17503Orientation.signs box17503_9_gram766_run16 0 0 1 8 (137542440410966) true = box17503_9_gram766_right := by decide +kernel

private def box17503_9_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram766_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a14381a0818031))).map Grid.toRows)
private def box17503_9_gram767_run0 : Option (Grid 11) := box17503_9_gram767_run0Rows.map Grid.ofRows
private theorem box17503_9_gram767_run0_eq : (box17503_9_gram766_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a14381a0818031)) = box17503_9_gram767_run0 := by decide +kernel

private def box17503_9_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram767_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081))).map Grid.toRows)
private def box17503_9_gram767_run8 : Option (Grid 11) := box17503_9_gram767_run8Rows.map Grid.ofRows
private theorem box17503_9_gram767_run8_eq : (box17503_9_gram767_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9814081)) = box17503_9_gram767_run8 := by decide +kernel

private theorem box17503_9_gram767_run : box17503_9_gram766_left.bind (run row17503Orientation.signs 14 0x809490a2905292a1a981408121a050a89184954384a14381a0818031) = box17503_9_gram767_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a981408121a050a89184954384a14381a0818031 box17503_9_gram767_run0_eq (box17503_9_gram767_run8_eq)

def box17503_9_gram767 : Tree 11 := .close 14 0x809490a2905292a1a981408121a050a89184954384a14381a0818031
private theorem box17503_9_gram767_checked : box17503_9_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram766_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram767_run (by decide +kernel)

private def box17503_9_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram766_right.bind (run row17503Orientation.signs 8 0x9084409390a29381a94184909180a285905292a1408182a021a091a850a89084a943954384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram768_run0 : Option (Grid 11) := box17503_9_gram768_run0Rows.map Grid.ofRows
private theorem box17503_9_gram768_run0_eq : (box17503_9_gram766_right.bind (run row17503Orientation.signs 8 0x9084409390a29381a94184909180a285905292a1408182a021a091a850a89084a943954384a140a1a981a38193814381a0818031)) = box17503_9_gram768_run0 := by decide +kernel

private def box17503_9_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram768_run0.bind (run row17503Orientation.signs 8 0x9084409390a29381a94184909180a285905292a1408182a021a091a850a89084a9439543))).map Grid.toRows)
private def box17503_9_gram768_run8 : Option (Grid 11) := box17503_9_gram768_run8Rows.map Grid.ofRows
private theorem box17503_9_gram768_run8_eq : (box17503_9_gram768_run0.bind (run row17503Orientation.signs 8 0x9084409390a29381a94184909180a285905292a1408182a021a091a850a89084a9439543)) = box17503_9_gram768_run8 := by decide +kernel

private def box17503_9_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram768_run8.bind (run row17503Orientation.signs 8 0x9084409390a29381a94184909180a285905292a1))).map Grid.toRows)
private def box17503_9_gram768_run16 : Option (Grid 11) := box17503_9_gram768_run16Rows.map Grid.ofRows
private theorem box17503_9_gram768_run16_eq : (box17503_9_gram768_run8.bind (run row17503Orientation.signs 8 0x9084409390a29381a94184909180a285905292a1)) = box17503_9_gram768_run16 := by decide +kernel

private def box17503_9_gram768_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram768_run16.bind (run row17503Orientation.signs 2 0x90844093))).map Grid.toRows)
private def box17503_9_gram768_run24 : Option (Grid 11) := box17503_9_gram768_run24Rows.map Grid.ofRows
private theorem box17503_9_gram768_run24_eq : (box17503_9_gram768_run16.bind (run row17503Orientation.signs 2 0x90844093)) = box17503_9_gram768_run24 := by decide +kernel

private theorem box17503_9_gram768_run : box17503_9_gram766_right.bind (run row17503Orientation.signs 26 0x9084409390a29381a94184909180a285905292a1408182a021a091a850a89084a943954384a140a1a981a38193814381a0818031) = box17503_9_gram768_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9084409390a29381a94184909180a285905292a1408182a021a091a850a89084a943954384a140a1a981a38193814381a0818031 box17503_9_gram768_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9084409390a29381a94184909180a285905292a1408182a021a091a850a89084a9439543 box17503_9_gram768_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9084409390a29381a94184909180a285905292a1 box17503_9_gram768_run16_eq (box17503_9_gram768_run24_eq)))

def box17503_9_gram768 : Tree 11 := .close 26 0x9084409390a29381a94184909180a285905292a1408182a021a091a850a89084a943954384a140a1a981a38193814381a0818031
private theorem box17503_9_gram768_checked : box17503_9_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram766_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram768_run (by decide +kernel)

def box17503_9_gram766 : Tree 11 := .split 17 0xa28582a0a28582a0a285903182a054a19381a081a25153a891a851a8a08384a1a381 1 8 (137542440410966) box17503_9_gram767 box17503_9_gram768
private theorem box17503_9_gram766_checked : box17503_9_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram762_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram766_run box17503_9_gram766_left_eq box17503_9_gram766_right_eq box17503_9_gram767_checked box17503_9_gram768_checked

def box17503_9_gram762 : Tree 11 := .split 3 0xa041408184a1 8 10 (-110497207829158) box17503_9_gram763 box17503_9_gram766
private theorem box17503_9_gram762_checked : box17503_9_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram761_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram762_run box17503_9_gram762_left_eq box17503_9_gram762_right_eq box17503_9_gram763_checked box17503_9_gram766_checked

private def box17503_9_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram761_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081))).map Grid.toRows)
private def box17503_9_gram769_run0 : Option (Grid 11) := box17503_9_gram769_run0Rows.map Grid.ofRows
private theorem box17503_9_gram769_run0_eq : (box17503_9_gram761_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081)) = box17503_9_gram769_run0 := by decide +kernel

private theorem box17503_9_gram769_run : box17503_9_gram761_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081) = box17503_9_gram769_run0 :=
  box17503_9_gram769_run0_eq

private def box17503_9_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram769_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram769_left : Option (Grid 11) := box17503_9_gram769_leftRows.map Grid.ofRows
private theorem box17503_9_gram769_left_eq : splitChild? row17503Orientation.signs box17503_9_gram769_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram769_left := by decide +kernel

private def box17503_9_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram769_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram769_right : Option (Grid 11) := box17503_9_gram769_rightRows.map Grid.ofRows
private theorem box17503_9_gram769_right_eq : splitChild? row17503Orientation.signs box17503_9_gram769_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram769_right := by decide +kernel

private def box17503_9_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram769_left.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a884a1a381))).map Grid.toRows)
private def box17503_9_gram770_run0 : Option (Grid 11) := box17503_9_gram770_run0Rows.map Grid.ofRows
private theorem box17503_9_gram770_run0_eq : (box17503_9_gram769_left.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a884a1a381)) = box17503_9_gram770_run0 := by decide +kernel

private def box17503_9_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram770_run0.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_9_gram770_run8 : Option (Grid 11) := box17503_9_gram770_run8Rows.map Grid.ofRows
private theorem box17503_9_gram770_run8_eq : (box17503_9_gram770_run0.bind (run row17503Orientation.signs 1 0x5043)) = box17503_9_gram770_run8 := by decide +kernel

private theorem box17503_9_gram770_run : box17503_9_gram769_left.bind (run row17503Orientation.signs 9 0x504354a14381903153a891a851a884a1a381) = box17503_9_gram770_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x504354a14381903153a891a851a884a1a381 box17503_9_gram770_run0_eq (box17503_9_gram770_run8_eq)

private def box17503_9_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram770_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram770_left : Option (Grid 11) := box17503_9_gram770_leftRows.map Grid.ofRows
private theorem box17503_9_gram770_left_eq : splitChild? row17503Orientation.signs box17503_9_gram770_run8 0 0 1 8 (137542440410966) false = box17503_9_gram770_left := by decide +kernel

private def box17503_9_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram770_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram770_right : Option (Grid 11) := box17503_9_gram770_rightRows.map Grid.ofRows
private theorem box17503_9_gram770_right_eq : splitChild? row17503Orientation.signs box17503_9_gram770_run8 0 0 1 8 (137542440410966) true = box17503_9_gram770_right := by decide +kernel

private def box17503_9_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram770_left.bind (run row17503Orientation.signs 8 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0a28582a050a8a94395434381a081a251a03151a884a1a981a381938190818031))).map Grid.toRows)
private def box17503_9_gram771_run0 : Option (Grid 11) := box17503_9_gram771_run0Rows.map Grid.ofRows
private theorem box17503_9_gram771_run0_eq : (box17503_9_gram770_left.bind (run row17503Orientation.signs 8 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0a28582a050a8a94395434381a081a251a03151a884a1a981a381938190818031)) = box17503_9_gram771_run0 := by decide +kernel

private def box17503_9_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram771_run0.bind (run row17503Orientation.signs 8 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0a28582a050a8a94395434381a081a251))).map Grid.toRows)
private def box17503_9_gram771_run8 : Option (Grid 11) := box17503_9_gram771_run8Rows.map Grid.ofRows
private theorem box17503_9_gram771_run8_eq : (box17503_9_gram771_run0.bind (run row17503Orientation.signs 8 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0a28582a050a8a94395434381a081a251)) = box17503_9_gram771_run8 := by decide +kernel

private def box17503_9_gram771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram771_run8.bind (run row17503Orientation.signs 8 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0))).map Grid.toRows)
private def box17503_9_gram771_run16 : Option (Grid 11) := box17503_9_gram771_run16Rows.map Grid.ofRows
private theorem box17503_9_gram771_run16_eq : (box17503_9_gram771_run8.bind (run row17503Orientation.signs 8 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0)) = box17503_9_gram771_run16 := by decide +kernel

private def box17503_9_gram771_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram771_run16.bind (run row17503Orientation.signs 8 0x93213290938092302130321032a921a990a2905292a19381))).map Grid.toRows)
private def box17503_9_gram771_run24 : Option (Grid 11) := box17503_9_gram771_run24Rows.map Grid.ofRows
private theorem box17503_9_gram771_run24_eq : (box17503_9_gram771_run16.bind (run row17503Orientation.signs 8 0x93213290938092302130321032a921a990a2905292a19381)) = box17503_9_gram771_run24 := by decide +kernel

private def box17503_9_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram771_run24.bind (run row17503Orientation.signs 4 0x9321329093809230))).map Grid.toRows)
private def box17503_9_gram771_run32 : Option (Grid 11) := box17503_9_gram771_run32Rows.map Grid.ofRows
private theorem box17503_9_gram771_run32_eq : (box17503_9_gram771_run24.bind (run row17503Orientation.signs 4 0x9321329093809230)) = box17503_9_gram771_run32 := by decide +kernel

private theorem box17503_9_gram771_run : box17503_9_gram770_left.bind (run row17503Orientation.signs 36 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0a28582a050a8a94395434381a081a251a03151a884a1a981a381938190818031) = box17503_9_gram771_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0a28582a050a8a94395434381a081a251a03151a884a1a981a381938190818031 box17503_9_gram771_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0a28582a050a8a94395434381a081a251 box17503_9_gram771_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0 box17503_9_gram771_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93213290938092302130321032a921a990a2905292a19381 box17503_9_gram771_run24_eq (box17503_9_gram771_run32_eq))))

def box17503_9_gram771 : Tree 11 := .close 36 0x93213290938092302130321032a921a990a2905292a19381a94121a09180a285905292a182a021a0a28582a050a8a94395434381a081a251a03151a884a1a981a381938190818031
private theorem box17503_9_gram771_checked : box17503_9_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram770_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram771_run (by decide +kernel)

private def box17503_9_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram770_right.bind (run row17503Orientation.signs 8 0x512021766194648061206052867165717251619475a12150612064a951986052a94195a891a850a895a3718387a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram772_run0 : Option (Grid 11) := box17503_9_gram772_run0Rows.map Grid.ofRows
private theorem box17503_9_gram772_run0_eq : (box17503_9_gram770_right.bind (run row17503Orientation.signs 8 0x512021766194648061206052867165717251619475a12150612064a951986052a94195a891a850a895a3718387a1a981a3819381a0818031)) = box17503_9_gram772_run0 := by decide +kernel

private def box17503_9_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram772_run0.bind (run row17503Orientation.signs 8 0x512021766194648061206052867165717251619475a12150612064a951986052a94195a891a850a8))).map Grid.toRows)
private def box17503_9_gram772_run8 : Option (Grid 11) := box17503_9_gram772_run8Rows.map Grid.ofRows
private theorem box17503_9_gram772_run8_eq : (box17503_9_gram772_run0.bind (run row17503Orientation.signs 8 0x512021766194648061206052867165717251619475a12150612064a951986052a94195a891a850a8)) = box17503_9_gram772_run8 := by decide +kernel

private def box17503_9_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram772_run8.bind (run row17503Orientation.signs 8 0x512021766194648061206052867165717251619475a12150))).map Grid.toRows)
private def box17503_9_gram772_run16 : Option (Grid 11) := box17503_9_gram772_run16Rows.map Grid.ofRows
private theorem box17503_9_gram772_run16_eq : (box17503_9_gram772_run8.bind (run row17503Orientation.signs 8 0x512021766194648061206052867165717251619475a12150)) = box17503_9_gram772_run16 := by decide +kernel

private def box17503_9_gram772_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram772_run16.bind (run row17503Orientation.signs 4 0x5120217661946480))).map Grid.toRows)
private def box17503_9_gram772_run24 : Option (Grid 11) := box17503_9_gram772_run24Rows.map Grid.ofRows
private theorem box17503_9_gram772_run24_eq : (box17503_9_gram772_run16.bind (run row17503Orientation.signs 4 0x5120217661946480)) = box17503_9_gram772_run24 := by decide +kernel

private theorem box17503_9_gram772_run : box17503_9_gram770_right.bind (run row17503Orientation.signs 28 0x512021766194648061206052867165717251619475a12150612064a951986052a94195a891a850a895a3718387a1a981a3819381a0818031) = box17503_9_gram772_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x512021766194648061206052867165717251619475a12150612064a951986052a94195a891a850a895a3718387a1a981a3819381a0818031 box17503_9_gram772_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x512021766194648061206052867165717251619475a12150612064a951986052a94195a891a850a8 box17503_9_gram772_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x512021766194648061206052867165717251619475a12150 box17503_9_gram772_run16_eq (box17503_9_gram772_run24_eq)))

def box17503_9_gram772 : Tree 11 := .close 28 0x512021766194648061206052867165717251619475a12150612064a951986052a94195a891a850a895a3718387a1a981a3819381a0818031
private theorem box17503_9_gram772_checked : box17503_9_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram770_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram772_run (by decide +kernel)

def box17503_9_gram770 : Tree 11 := .split 9 0x504354a14381903153a891a851a884a1a381 1 8 (137542440410966) box17503_9_gram771 box17503_9_gram772
private theorem box17503_9_gram770_checked : box17503_9_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram769_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram770_run box17503_9_gram770_left_eq box17503_9_gram770_right_eq box17503_9_gram771_checked box17503_9_gram772_checked

private def box17503_9_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram769_right.bind (run row17503Orientation.signs 4 0xa251903191a851a8))).map Grid.toRows)
private def box17503_9_gram773_run0 : Option (Grid 11) := box17503_9_gram773_run0Rows.map Grid.ofRows
private theorem box17503_9_gram773_run0_eq : (box17503_9_gram769_right.bind (run row17503Orientation.signs 4 0xa251903191a851a8)) = box17503_9_gram773_run0 := by decide +kernel

private theorem box17503_9_gram773_run : box17503_9_gram769_right.bind (run row17503Orientation.signs 4 0xa251903191a851a8) = box17503_9_gram773_run0 :=
  box17503_9_gram773_run0_eq

private def box17503_9_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram773_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram773_left : Option (Grid 11) := box17503_9_gram773_leftRows.map Grid.ofRows
private theorem box17503_9_gram773_left_eq : splitChild? row17503Orientation.signs box17503_9_gram773_run0 0 0 1 8 (137542440410966) false = box17503_9_gram773_left := by decide +kernel

private def box17503_9_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram773_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram773_right : Option (Grid 11) := box17503_9_gram773_rightRows.map Grid.ofRows
private theorem box17503_9_gram773_right_eq : splitChild? row17503Orientation.signs box17503_9_gram773_run0 0 0 1 8 (137542440410966) true = box17503_9_gram773_right := by decide +kernel

private def box17503_9_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram773_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031))).map Grid.toRows)
private def box17503_9_gram774_run0 : Option (Grid 11) := box17503_9_gram774_run0Rows.map Grid.ofRows
private theorem box17503_9_gram774_run0_eq : (box17503_9_gram773_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031)) = box17503_9_gram774_run0 := by decide +kernel

private def box17503_9_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram774_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920a285905292a182a021a0a285a943954354a1438182a0))).map Grid.toRows)
private def box17503_9_gram774_run8 : Option (Grid 11) := box17503_9_gram774_run8Rows.map Grid.ofRows
private theorem box17503_9_gram774_run8_eq : (box17503_9_gram774_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920a285905292a182a021a0a285a943954354a1438182a0)) = box17503_9_gram774_run8 := by decide +kernel

private def box17503_9_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram774_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920a285905292a1))).map Grid.toRows)
private def box17503_9_gram774_run16 : Option (Grid 11) := box17503_9_gram774_run16Rows.map Grid.ofRows
private theorem box17503_9_gram774_run16_eq : (box17503_9_gram774_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9419180a920a285905292a1)) = box17503_9_gram774_run16 := by decide +kernel

private def box17503_9_gram774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram774_run16.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_9_gram774_run24 : Option (Grid 11) := box17503_9_gram774_run24Rows.map Grid.ofRows
private theorem box17503_9_gram774_run24_eq : (box17503_9_gram774_run16.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_9_gram774_run24 := by decide +kernel

private theorem box17503_9_gram774_run : box17503_9_gram773_left.bind (run row17503Orientation.signs 26 0x90a2a092905292a1a9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031) = box17503_9_gram774_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90a2a092905292a1a9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031 box17503_9_gram774_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2a092905292a1a9419180a920a285905292a182a021a0a285a943954354a1438182a0 box17503_9_gram774_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a092905292a1a9419180a920a285905292a1 box17503_9_gram774_run16_eq (box17503_9_gram774_run24_eq)))

def box17503_9_gram774 : Tree 11 := .close 26 0x90a2a092905292a1a9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031
private theorem box17503_9_gram774_checked : box17503_9_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram773_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram774_run (by decide +kernel)

private def box17503_9_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram773_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram775_run0 : Option (Grid 11) := box17503_9_gram775_run0Rows.map Grid.ofRows
private theorem box17503_9_gram775_run0_eq : (box17503_9_gram773_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a1a981a381a0818031)) = box17503_9_gram775_run0 := by decide +kernel

private def box17503_9_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram775_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8a285a943954354a193814381908182a0))).map Grid.toRows)
private def box17503_9_gram775_run8 : Option (Grid 11) := box17503_9_gram775_run8Rows.map Grid.ofRows
private theorem box17503_9_gram775_run8_eq : (box17503_9_gram775_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8a285a943954354a193814381908182a0)) = box17503_9_gram775_run8 := by decide +kernel

private def box17503_9_gram775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram775_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8))).map Grid.toRows)
private def box17503_9_gram775_run16 : Option (Grid 11) := box17503_9_gram775_run16Rows.map Grid.ofRows
private theorem box17503_9_gram775_run16_eq : (box17503_9_gram775_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8)) = box17503_9_gram775_run16 := by decide +kernel

private def box17503_9_gram775_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram775_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a1))).map Grid.toRows)
private def box17503_9_gram775_run24 : Option (Grid 11) := box17503_9_gram775_run24Rows.map Grid.ofRows
private theorem box17503_9_gram775_run24_eq : (box17503_9_gram775_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a1)) = box17503_9_gram775_run24 := by decide +kernel

private def box17503_9_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram775_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1))).map Grid.toRows)
private def box17503_9_gram775_run32 : Option (Grid 11) := box17503_9_gram775_run32Rows.map Grid.ofRows
private theorem box17503_9_gram775_run32_eq : (box17503_9_gram775_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231918021303210905292a1)) = box17503_9_gram775_run32 := by decide +kernel

private def box17503_9_gram775_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram775_run32.bind (run row17503Orientation.signs 4 0x312032a921a9a285))).map Grid.toRows)
private def box17503_9_gram775_run40 : Option (Grid 11) := box17503_9_gram775_run40Rows.map Grid.ofRows
private theorem box17503_9_gram775_run40_eq : (box17503_9_gram775_run32.bind (run row17503Orientation.signs 4 0x312032a921a9a285)) = box17503_9_gram775_run40 := by decide +kernel

private theorem box17503_9_gram775_run : box17503_9_gram773_right.bind (run row17503Orientation.signs 44 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a1a981a381a0818031) = box17503_9_gram775_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a1a981a381a0818031 box17503_9_gram775_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8a285a943954354a193814381908182a0 box17503_9_gram775_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8 box17503_9_gram775_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a1 box17503_9_gram775_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9a2859381a9418231918021303210905292a1 box17503_9_gram775_run32_eq (box17503_9_gram775_run40_eq)))))

def box17503_9_gram775 : Tree 11 := .close 44 0x312032a921a9a2859381a9418231918021303210905292a1213032a99381a94191803210905292a121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a1a981a381a0818031
private theorem box17503_9_gram775_checked : box17503_9_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram773_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram775_run (by decide +kernel)

def box17503_9_gram773 : Tree 11 := .split 4 0xa251903191a851a8 1 8 (137542440410966) box17503_9_gram774 box17503_9_gram775
private theorem box17503_9_gram773_checked : box17503_9_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram769_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram773_run box17503_9_gram773_left_eq box17503_9_gram773_right_eq box17503_9_gram774_checked box17503_9_gram775_checked

def box17503_9_gram769 : Tree 11 := .split 5 0x938191a451a440a1a081 8 10 (-110497207829158) box17503_9_gram770 box17503_9_gram773
private theorem box17503_9_gram769_checked : box17503_9_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram761_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram769_run box17503_9_gram769_left_eq box17503_9_gram769_right_eq box17503_9_gram770_checked box17503_9_gram773_checked

def box17503_9_gram761 : Tree 11 := .split 1 0x8031 1 10 (135645544046627) box17503_9_gram762 box17503_9_gram769
private theorem box17503_9_gram761_checked : box17503_9_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram751_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram761_run box17503_9_gram761_left_eq box17503_9_gram761_right_eq box17503_9_gram762_checked box17503_9_gram769_checked

def box17503_9_gram751 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram752 box17503_9_gram761
theorem box17503_9_gram751_checked : box17503_9_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram721_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram751_run box17503_9_gram751_left_eq box17503_9_gram751_right_eq box17503_9_gram752_checked box17503_9_gram761_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
