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
private def box17503_11_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram871_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_11_gram891_run0 : Option (Grid 11) := box17503_11_gram891_run0Rows.map Grid.ofRows
private theorem box17503_11_gram891_run0_eq : (box17503_11_gram871_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_11_gram891_run0 := by decide +kernel

private theorem box17503_11_gram891_run : box17503_11_gram871_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_11_gram891_run0 :=
  box17503_11_gram891_run0_eq

private def box17503_11_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram891_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram891_left : Option (Grid 11) := box17503_11_gram891_leftRows.map Grid.ofRows
private theorem box17503_11_gram891_left_eq : splitChild? row17503Orientation.signs box17503_11_gram891_run0 0 0 1 8 (126722505192529) false = box17503_11_gram891_left := by decide +kernel

private def box17503_11_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram891_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram891_right : Option (Grid 11) := box17503_11_gram891_rightRows.map Grid.ofRows
private theorem box17503_11_gram891_right_eq : splitChild? row17503Orientation.signs box17503_11_gram891_run0 0 0 1 8 (126722505192529) true = box17503_11_gram891_right := by decide +kernel

private def box17503_11_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram891_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram892_run0 : Option (Grid 11) := box17503_11_gram892_run0Rows.map Grid.ofRows
private theorem box17503_11_gram892_run0_eq : (box17503_11_gram891_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram892_run0 := by decide +kernel

private theorem box17503_11_gram892_run : box17503_11_gram891_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram892_run0 :=
  box17503_11_gram892_run0_eq

private def box17503_11_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram892_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram892_left : Option (Grid 11) := box17503_11_gram892_leftRows.map Grid.ofRows
private theorem box17503_11_gram892_left_eq : splitChild? row17503Orientation.signs box17503_11_gram892_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram892_left := by decide +kernel

private def box17503_11_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram892_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram892_right : Option (Grid 11) := box17503_11_gram892_rightRows.map Grid.ofRows
private theorem box17503_11_gram892_right_eq : splitChild? row17503Orientation.signs box17503_11_gram892_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram892_right := by decide +kernel

private def box17503_11_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram892_left.bind (run row17503Orientation.signs 4 0xa0419381408184a1))).map Grid.toRows)
private def box17503_11_gram893_run0 : Option (Grid 11) := box17503_11_gram893_run0Rows.map Grid.ofRows
private theorem box17503_11_gram893_run0_eq : (box17503_11_gram892_left.bind (run row17503Orientation.signs 4 0xa0419381408184a1)) = box17503_11_gram893_run0 := by decide +kernel

private theorem box17503_11_gram893_run : box17503_11_gram892_left.bind (run row17503Orientation.signs 4 0xa0419381408184a1) = box17503_11_gram893_run0 :=
  box17503_11_gram893_run0_eq

private def box17503_11_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram893_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram893_left : Option (Grid 11) := box17503_11_gram893_leftRows.map Grid.ofRows
private theorem box17503_11_gram893_left_eq : splitChild? row17503Orientation.signs box17503_11_gram893_run0 0 0 1 10 (136994537865100) false = box17503_11_gram893_left := by decide +kernel

private def box17503_11_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram893_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram893_right : Option (Grid 11) := box17503_11_gram893_rightRows.map Grid.ofRows
private theorem box17503_11_gram893_right_eq : splitChild? row17503Orientation.signs box17503_11_gram893_run0 0 0 1 10 (136994537865100) true = box17503_11_gram893_right := by decide +kernel

private def box17503_11_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram893_left.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903184a0a285954391a282a021a0a28582a0a285438182a054a14081a25184a053a851a850a8a981a381a081))).map Grid.toRows)
private def box17503_11_gram894_run0 : Option (Grid 11) := box17503_11_gram894_run0Rows.map Grid.ofRows
private theorem box17503_11_gram894_run0_eq : (box17503_11_gram893_left.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903184a0a285954391a282a021a0a28582a0a285438182a054a14081a25184a053a851a850a8a981a381a081)) = box17503_11_gram894_run0 := by decide +kernel

private def box17503_11_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram894_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903184a0a285954391a282a021a0a28582a0a285438182a054a14081))).map Grid.toRows)
private def box17503_11_gram894_run8 : Option (Grid 11) := box17503_11_gram894_run8Rows.map Grid.ofRows
private theorem box17503_11_gram894_run8_eq : (box17503_11_gram894_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903184a0a285954391a282a021a0a28582a0a285438182a054a14081)) = box17503_11_gram894_run8 := by decide +kernel

private def box17503_11_gram894_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram894_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903184a0a285954391a282a0))).map Grid.toRows)
private def box17503_11_gram894_run16 : Option (Grid 11) := box17503_11_gram894_run16Rows.map Grid.ofRows
private theorem box17503_11_gram894_run16_eq : (box17503_11_gram894_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941903184a0a285954391a282a0)) = box17503_11_gram894_run16 := by decide +kernel

private def box17503_11_gram894_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram894_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_11_gram894_run24 : Option (Grid 11) := box17503_11_gram894_run24Rows.map Grid.ofRows
private theorem box17503_11_gram894_run24_eq : (box17503_11_gram894_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_11_gram894_run24 := by decide +kernel

private theorem box17503_11_gram894_run : box17503_11_gram893_left.bind (run row17503Orientation.signs 28 0x809490a2905292a14081a941903184a0a285954391a282a021a0a28582a0a285438182a054a14081a25184a053a851a850a8a981a381a081) = box17503_11_gram894_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a2905292a14081a941903184a0a285954391a282a021a0a28582a0a285438182a054a14081a25184a053a851a850a8a981a381a081 box17503_11_gram894_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a14081a941903184a0a285954391a282a021a0a28582a0a285438182a054a14081 box17503_11_gram894_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a14081a941903184a0a285954391a282a0 box17503_11_gram894_run16_eq (box17503_11_gram894_run24_eq)))

def box17503_11_gram894 : Tree 11 := .close 28 0x809490a2905292a14081a941903184a0a285954391a282a021a0a28582a0a285438182a054a14081a25184a053a851a850a8a981a381a081
private theorem box17503_11_gram894_checked : box17503_11_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram893_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram894_run (by decide +kernel)

private def box17503_11_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram893_right.bind (run row17503Orientation.signs 5 0xa251904151a891a451a4))).map Grid.toRows)
private def box17503_11_gram895_run0 : Option (Grid 11) := box17503_11_gram895_run0Rows.map Grid.ofRows
private theorem box17503_11_gram895_run0_eq : (box17503_11_gram893_right.bind (run row17503Orientation.signs 5 0xa251904151a891a451a4)) = box17503_11_gram895_run0 := by decide +kernel

private theorem box17503_11_gram895_run : box17503_11_gram893_right.bind (run row17503Orientation.signs 5 0xa251904151a891a451a4) = box17503_11_gram895_run0 :=
  box17503_11_gram895_run0_eq

private def box17503_11_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram895_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram895_left : Option (Grid 11) := box17503_11_gram895_leftRows.map Grid.ofRows
private theorem box17503_11_gram895_left_eq : splitChild? row17503Orientation.signs box17503_11_gram895_run0 0 0 1 8 (114613570270901) false = box17503_11_gram895_left := by decide +kernel

private def box17503_11_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram895_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram895_right : Option (Grid 11) := box17503_11_gram895_rightRows.map Grid.ofRows
private theorem box17503_11_gram895_right_eq : splitChild? row17503Orientation.signs box17503_11_gram895_run0 0 0 1 8 (114613570270901) true = box17503_11_gram895_right := by decide +kernel

private def box17503_11_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram895_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a285954354a143819081408182a053a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram896_run0 : Option (Grid 11) := box17503_11_gram896_run0Rows.map Grid.ofRows
private theorem box17503_11_gram896_run0_eq : (box17503_11_gram895_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a285954354a143819081408182a053a850a8918484a1a0818031)) = box17503_11_gram896_run0 := by decide +kernel

private def box17503_11_gram896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram896_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a285954354a143819081))).map Grid.toRows)
private def box17503_11_gram896_run8 : Option (Grid 11) := box17503_11_gram896_run8Rows.map Grid.ofRows
private theorem box17503_11_gram896_run8_eq : (box17503_11_gram896_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a285954354a143819081)) = box17503_11_gram896_run8 := by decide +kernel

private def box17503_11_gram896_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram896_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_11_gram896_run16 : Option (Grid 11) := box17503_11_gram896_run16Rows.map Grid.ofRows
private theorem box17503_11_gram896_run16_eq : (box17503_11_gram896_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_11_gram896_run16 := by decide +kernel

private theorem box17503_11_gram896_run : box17503_11_gram895_left.bind (run row17503Orientation.signs 19 0x809490a2905292a121a0a980a285954354a143819081408182a053a850a8918484a1a0818031) = box17503_11_gram896_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a121a0a980a285954354a143819081408182a053a850a8918484a1a0818031 box17503_11_gram896_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a121a0a980a285954354a143819081 box17503_11_gram896_run8_eq (box17503_11_gram896_run16_eq))

def box17503_11_gram896 : Tree 11 := .close 19 0x809490a2905292a121a0a980a285954354a143819081408182a053a850a8918484a1a0818031
private theorem box17503_11_gram896_checked : box17503_11_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram895_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram896_run (by decide +kernel)

private def box17503_11_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram895_right.bind (run row17503Orientation.signs 8 0x90a2a092a9419180a920a285905292a182a021a0a285954354a193814381908182a053a891a850a8a981a0818031))).map Grid.toRows)
private def box17503_11_gram897_run0 : Option (Grid 11) := box17503_11_gram897_run0Rows.map Grid.ofRows
private theorem box17503_11_gram897_run0_eq : (box17503_11_gram895_right.bind (run row17503Orientation.signs 8 0x90a2a092a9419180a920a285905292a182a021a0a285954354a193814381908182a053a891a850a8a981a0818031)) = box17503_11_gram897_run0 := by decide +kernel

private def box17503_11_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram897_run0.bind (run row17503Orientation.signs 8 0x90a2a092a9419180a920a285905292a182a021a0a285954354a193814381))).map Grid.toRows)
private def box17503_11_gram897_run8 : Option (Grid 11) := box17503_11_gram897_run8Rows.map Grid.ofRows
private theorem box17503_11_gram897_run8_eq : (box17503_11_gram897_run0.bind (run row17503Orientation.signs 8 0x90a2a092a9419180a920a285905292a182a021a0a285954354a193814381)) = box17503_11_gram897_run8 := by decide +kernel

private def box17503_11_gram897_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram897_run8.bind (run row17503Orientation.signs 7 0x90a2a092a9419180a920a2859052))).map Grid.toRows)
private def box17503_11_gram897_run16 : Option (Grid 11) := box17503_11_gram897_run16Rows.map Grid.ofRows
private theorem box17503_11_gram897_run16_eq : (box17503_11_gram897_run8.bind (run row17503Orientation.signs 7 0x90a2a092a9419180a920a2859052)) = box17503_11_gram897_run16 := by decide +kernel

private theorem box17503_11_gram897_run : box17503_11_gram895_right.bind (run row17503Orientation.signs 23 0x90a2a092a9419180a920a285905292a182a021a0a285954354a193814381908182a053a891a850a8a981a0818031) = box17503_11_gram897_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a092a9419180a920a285905292a182a021a0a285954354a193814381908182a053a891a850a8a981a0818031 box17503_11_gram897_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a092a9419180a920a285905292a182a021a0a285954354a193814381 box17503_11_gram897_run8_eq (box17503_11_gram897_run16_eq))

def box17503_11_gram897 : Tree 11 := .close 23 0x90a2a092a9419180a920a285905292a182a021a0a285954354a193814381908182a053a891a850a8a981a0818031
private theorem box17503_11_gram897_checked : box17503_11_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram895_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram897_run (by decide +kernel)

def box17503_11_gram895 : Tree 11 := .split 5 0xa251904151a891a451a4 1 8 (114613570270901) box17503_11_gram896 box17503_11_gram897
private theorem box17503_11_gram895_checked : box17503_11_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram893_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram895_run box17503_11_gram895_left_eq box17503_11_gram895_right_eq box17503_11_gram896_checked box17503_11_gram897_checked

def box17503_11_gram893 : Tree 11 := .split 4 0xa0419381408184a1 1 10 (136994537865100) box17503_11_gram894 box17503_11_gram895
private theorem box17503_11_gram893_checked : box17503_11_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram892_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram893_run box17503_11_gram893_left_eq box17503_11_gram893_right_eq box17503_11_gram894_checked box17503_11_gram895_checked

private def box17503_11_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram892_right.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_11_gram898_run0 : Option (Grid 11) := box17503_11_gram898_run0Rows.map Grid.ofRows
private theorem box17503_11_gram898_run0_eq : (box17503_11_gram892_right.bind (run row17503Orientation.signs 1 0x4081)) = box17503_11_gram898_run0 := by decide +kernel

private theorem box17503_11_gram898_run : box17503_11_gram892_right.bind (run row17503Orientation.signs 1 0x4081) = box17503_11_gram898_run0 :=
  box17503_11_gram898_run0_eq

private def box17503_11_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram898_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram898_left : Option (Grid 11) := box17503_11_gram898_leftRows.map Grid.ofRows
private theorem box17503_11_gram898_left_eq : splitChild? row17503Orientation.signs box17503_11_gram898_run0 0 0 1 10 (136994537865100) false = box17503_11_gram898_left := by decide +kernel

private def box17503_11_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram898_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram898_right : Option (Grid 11) := box17503_11_gram898_rightRows.map Grid.ofRows
private theorem box17503_11_gram898_right_eq : splitChild? row17503Orientation.signs box17503_11_gram898_run0 0 0 1 10 (136994537865100) true = box17503_11_gram898_right := by decide +kernel

private def box17503_11_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram898_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918484a082a0a285408184a082a0954354a1938143814081a251904184a053a851a850a8a381a081))).map Grid.toRows)
private def box17503_11_gram899_run0 : Option (Grid 11) := box17503_11_gram899_run0Rows.map Grid.ofRows
private theorem box17503_11_gram899_run0_eq : (box17503_11_gram898_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918484a082a0a285408184a082a0954354a1938143814081a251904184a053a851a850a8a381a081)) = box17503_11_gram899_run0 := by decide +kernel

private def box17503_11_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram899_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918484a082a0a285408184a082a0954354a1938143814081))).map Grid.toRows)
private def box17503_11_gram899_run8 : Option (Grid 11) := box17503_11_gram899_run8Rows.map Grid.ofRows
private theorem box17503_11_gram899_run8_eq : (box17503_11_gram899_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918484a082a0a285408184a082a0954354a1938143814081)) = box17503_11_gram899_run8 := by decide +kernel

private def box17503_11_gram899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram899_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918484a082a0a285))).map Grid.toRows)
private def box17503_11_gram899_run16 : Option (Grid 11) := box17503_11_gram899_run16Rows.map Grid.ofRows
private theorem box17503_11_gram899_run16_eq : (box17503_11_gram899_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a285918484a082a0a285)) = box17503_11_gram899_run16 := by decide +kernel

private def box17503_11_gram899_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram899_run16.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_11_gram899_run24 : Option (Grid 11) := box17503_11_gram899_run24Rows.map Grid.ofRows
private theorem box17503_11_gram899_run24_eq : (box17503_11_gram899_run16.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_11_gram899_run24 := by decide +kernel

private theorem box17503_11_gram899_run : box17503_11_gram898_left.bind (run row17503Orientation.signs 27 0x809490a2905292a1a98121a0a285918484a082a0a285408184a082a0954354a1938143814081a251904184a053a851a850a8a381a081) = box17503_11_gram899_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a1a98121a0a285918484a082a0a285408184a082a0954354a1938143814081a251904184a053a851a850a8a381a081 box17503_11_gram899_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a98121a0a285918484a082a0a285408184a082a0954354a1938143814081 box17503_11_gram899_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a98121a0a285918484a082a0a285 box17503_11_gram899_run16_eq (box17503_11_gram899_run24_eq)))

def box17503_11_gram899 : Tree 11 := .close 27 0x809490a2905292a1a98121a0a285918484a082a0a285408184a082a0954354a1938143814081a251904184a053a851a850a8a381a081
private theorem box17503_11_gram899_checked : box17503_11_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram898_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram899_run (by decide +kernel)

private def box17503_11_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram898_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a082a021a0a28582a0a28582a054a1a9819381a25153a851a850a891a4a081a371))).map Grid.toRows)
private def box17503_11_gram900_run0 : Option (Grid 11) := box17503_11_gram900_run0Rows.map Grid.ofRows
private theorem box17503_11_gram900_run0_eq : (box17503_11_gram898_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a082a021a0a28582a0a28582a054a1a9819381a25153a851a850a891a4a081a371)) = box17503_11_gram900_run0 := by decide +kernel

private def box17503_11_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram900_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a082a021a0a28582a0a28582a054a1a981))).map Grid.toRows)
private def box17503_11_gram900_run8 : Option (Grid 11) := box17503_11_gram900_run8Rows.map Grid.ofRows
private theorem box17503_11_gram900_run8_eq : (box17503_11_gram900_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a082a021a0a28582a0a28582a054a1a981)) = box17503_11_gram900_run8 := by decide +kernel

private def box17503_11_gram900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram900_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a0))).map Grid.toRows)
private def box17503_11_gram900_run16 : Option (Grid 11) := box17503_11_gram900_run16Rows.map Grid.ofRows
private theorem box17503_11_gram900_run16_eq : (box17503_11_gram900_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a0)) = box17503_11_gram900_run16 := by decide +kernel

private def box17503_11_gram900_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram900_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a2a980a920905292a1))).map Grid.toRows)
private def box17503_11_gram900_run24 : Option (Grid 11) := box17503_11_gram900_run24Rows.map Grid.ofRows
private theorem box17503_11_gram900_run24_eq : (box17503_11_gram900_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a2a980a920905292a1)) = box17503_11_gram900_run24 := by decide +kernel

private def box17503_11_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram900_run24.bind (run row17503Orientation.signs 3 0xa092905292a1))).map Grid.toRows)
private def box17503_11_gram900_run32 : Option (Grid 11) := box17503_11_gram900_run32Rows.map Grid.ofRows
private theorem box17503_11_gram900_run32_eq : (box17503_11_gram900_run24.bind (run row17503Orientation.signs 3 0xa092905292a1)) = box17503_11_gram900_run32 := by decide +kernel

private theorem box17503_11_gram900_run : box17503_11_gram898_right.bind (run row17503Orientation.signs 35 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a082a021a0a28582a0a28582a054a1a9819381a25153a851a850a891a4a081a371) = box17503_11_gram900_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a082a021a0a28582a0a28582a054a1a9819381a25153a851a850a891a4a081a371 box17503_11_gram900_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a082a021a0a28582a0a28582a054a1a981 box17503_11_gram900_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a0 box17503_11_gram900_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa092905292a19081a94191a491a2a980a920905292a1 box17503_11_gram900_run24_eq (box17503_11_gram900_run32_eq))))

def box17503_11_gram900 : Tree 11 := .close 35 0xa092905292a19081a94191a491a2a980a920905292a19081903121a0a285954391a2438184a082a021a0a28582a0a28582a054a1a9819381a25153a851a850a891a4a081a371
private theorem box17503_11_gram900_checked : box17503_11_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram898_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram900_run (by decide +kernel)

def box17503_11_gram898 : Tree 11 := .split 1 0x4081 1 10 (136994537865100) box17503_11_gram899 box17503_11_gram900
private theorem box17503_11_gram898_checked : box17503_11_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram892_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram898_run box17503_11_gram898_left_eq box17503_11_gram898_right_eq box17503_11_gram899_checked box17503_11_gram900_checked

def box17503_11_gram892 : Tree 11 := .split 1 0x8031 8 10 (-112041907122223) box17503_11_gram893 box17503_11_gram898
private theorem box17503_11_gram892_checked : box17503_11_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram891_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram892_run box17503_11_gram892_left_eq box17503_11_gram892_right_eq box17503_11_gram893_checked box17503_11_gram898_checked

private theorem box17503_11_gram901_run : box17503_11_gram891_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram891_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram891_right

private def box17503_11_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram891_right 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram901_left : Option (Grid 11) := box17503_11_gram901_leftRows.map Grid.ofRows
private theorem box17503_11_gram901_left_eq : splitChild? row17503Orientation.signs box17503_11_gram891_right 0 0 8 10 (-112041907122223) false = box17503_11_gram901_left := by decide +kernel

private def box17503_11_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram891_right 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram901_right : Option (Grid 11) := box17503_11_gram901_rightRows.map Grid.ofRows
private theorem box17503_11_gram901_right_eq : splitChild? row17503Orientation.signs box17503_11_gram891_right 0 0 8 10 (-112041907122223) true = box17503_11_gram901_right := by decide +kernel

private def box17503_11_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram901_left.bind (run row17503Orientation.signs 4 0x9031938191a8a285))).map Grid.toRows)
private def box17503_11_gram902_run0 : Option (Grid 11) := box17503_11_gram902_run0Rows.map Grid.ofRows
private theorem box17503_11_gram902_run0_eq : (box17503_11_gram901_left.bind (run row17503Orientation.signs 4 0x9031938191a8a285)) = box17503_11_gram902_run0 := by decide +kernel

private theorem box17503_11_gram902_run : box17503_11_gram901_left.bind (run row17503Orientation.signs 4 0x9031938191a8a285) = box17503_11_gram902_run0 :=
  box17503_11_gram902_run0_eq

private def box17503_11_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram902_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram902_left : Option (Grid 11) := box17503_11_gram902_leftRows.map Grid.ofRows
private theorem box17503_11_gram902_left_eq : splitChild? row17503Orientation.signs box17503_11_gram902_run0 0 0 1 10 (136994537865100) false = box17503_11_gram902_left := by decide +kernel

private def box17503_11_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram902_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram902_right : Option (Grid 11) := box17503_11_gram902_rightRows.map Grid.ofRows
private theorem box17503_11_gram902_right_eq : splitChild? row17503Orientation.signs box17503_11_gram902_run0 0 0 1 10 (136994537865100) true = box17503_11_gram902_right := by decide +kernel

private theorem box17503_11_gram903_run : box17503_11_gram902_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram902_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram902_left

private def box17503_11_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram902_left 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram903_left : Option (Grid 11) := box17503_11_gram903_leftRows.map Grid.ofRows
private theorem box17503_11_gram903_left_eq : splitChild? row17503Orientation.signs box17503_11_gram902_left 0 0 1 8 (138831440114157) false = box17503_11_gram903_left := by decide +kernel

private def box17503_11_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram902_left 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram903_right : Option (Grid 11) := box17503_11_gram903_rightRows.map Grid.ofRows
private theorem box17503_11_gram903_right_eq : splitChild? row17503Orientation.signs box17503_11_gram902_left 0 0 1 8 (138831440114157) true = box17503_11_gram903_right := by decide +kernel

private def box17503_11_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram903_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031))).map Grid.toRows)
private def box17503_11_gram904_run0 : Option (Grid 11) := box17503_11_gram904_run0Rows.map Grid.ofRows
private theorem box17503_11_gram904_run0_eq : (box17503_11_gram903_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031)) = box17503_11_gram904_run0 := by decide +kernel

private def box17503_11_gram904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram904_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a28582a0a2854081))).map Grid.toRows)
private def box17503_11_gram904_run8 : Option (Grid 11) := box17503_11_gram904_run8Rows.map Grid.ofRows
private theorem box17503_11_gram904_run8_eq : (box17503_11_gram904_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a28582a0a2854081)) = box17503_11_gram904_run8 := by decide +kernel

private def box17503_11_gram904_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram904_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_11_gram904_run16 : Option (Grid 11) := box17503_11_gram904_run16Rows.map Grid.ofRows
private theorem box17503_11_gram904_run16_eq : (box17503_11_gram904_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_11_gram904_run16 := by decide +kernel

private theorem box17503_11_gram904_run : box17503_11_gram903_left.bind (run row17503Orientation.signs 18 0x4098809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031) = box17503_11_gram904_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4098809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031 box17503_11_gram904_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809490a2905292a121a0a28582a0a2854081 box17503_11_gram904_run8_eq (box17503_11_gram904_run16_eq))

def box17503_11_gram904 : Tree 11 := .close 18 0x4098809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031
private theorem box17503_11_gram904_checked : box17503_11_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram903_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram904_run (by decide +kernel)

private def box17503_11_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram903_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a081a251a03191a851a8718387a1a3818031))).map Grid.toRows)
private def box17503_11_gram905_run0 : Option (Grid 11) := box17503_11_gram905_run0Rows.map Grid.ofRows
private theorem box17503_11_gram905_run0_eq : (box17503_11_gram903_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a081a251a03191a851a8718387a1a3818031)) = box17503_11_gram905_run0 := by decide +kernel

private def box17503_11_gram905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram905_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a081))).map Grid.toRows)
private def box17503_11_gram905_run8 : Option (Grid 11) := box17503_11_gram905_run8Rows.map Grid.ofRows
private theorem box17503_11_gram905_run8_eq : (box17503_11_gram905_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a081)) = box17503_11_gram905_run8 := by decide +kernel

private theorem box17503_11_gram905_run : box17503_11_gram903_right.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a081a251a03191a851a8718387a1a3818031) = box17503_11_gram905_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a081a251a03191a851a8718387a1a3818031 box17503_11_gram905_run0_eq (box17503_11_gram905_run8_eq)

private def box17503_11_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram905_run8 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram905_left : Option (Grid 11) := box17503_11_gram905_leftRows.map Grid.ofRows
private theorem box17503_11_gram905_left_eq : splitChild? row17503Orientation.signs box17503_11_gram905_run8 0 0 1 10 (130756380179380) false = box17503_11_gram905_left := by decide +kernel

private def box17503_11_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram905_run8 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram905_right : Option (Grid 11) := box17503_11_gram905_rightRows.map Grid.ofRows
private theorem box17503_11_gram905_right_eq : splitChild? row17503Orientation.signs box17503_11_gram905_run8 0 0 1 10 (130756380179380) true = box17503_11_gram905_right := by decide +kernel

private def box17503_11_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram905_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a051a8729697a175a192a1a081a94121a0))).map Grid.toRows)
private def box17503_11_gram906_run0 : Option (Grid 11) := box17503_11_gram906_run0Rows.map Grid.ofRows
private theorem box17503_11_gram906_run0_eq : (box17503_11_gram905_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a051a8729697a175a192a1a081a94121a0)) = box17503_11_gram906_run0 := by decide +kernel

private def box17503_11_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram906_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a0))).map Grid.toRows)
private def box17503_11_gram906_run8 : Option (Grid 11) := box17503_11_gram906_run8Rows.map Grid.ofRows
private theorem box17503_11_gram906_run8_eq : (box17503_11_gram906_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a0)) = box17503_11_gram906_run8 := by decide +kernel

private def box17503_11_gram906_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram906_run8.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_11_gram906_run16 : Option (Grid 11) := box17503_11_gram906_run16Rows.map Grid.ofRows
private theorem box17503_11_gram906_run16_eq : (box17503_11_gram906_run8.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_11_gram906_run16 := by decide +kernel

private theorem box17503_11_gram906_run : box17503_11_gram905_left.bind (run row17503Orientation.signs 19 0x21a7219772969276a285976292a1a251725182a021a051a8729697a175a192a1a081a94121a0) = box17503_11_gram906_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285976292a1a251725182a021a051a8729697a175a192a1a081a94121a0 box17503_11_gram906_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285976292a1a251725182a021a0 box17503_11_gram906_run8_eq (box17503_11_gram906_run16_eq))

def box17503_11_gram906 : Tree 11 := .close 19 0x21a7219772969276a285976292a1a251725182a021a051a8729697a175a192a1a081a94121a0
private theorem box17503_11_gram906_checked : box17503_11_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram905_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram906_run (by decide +kernel)

private def box17503_11_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram905_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a94121a091a851a891a4718387a175a1a081))).map Grid.toRows)
private def box17503_11_gram907_run0 : Option (Grid 11) := box17503_11_gram907_run0Rows.map Grid.ofRows
private theorem box17503_11_gram907_run0_eq : (box17503_11_gram905_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a94121a091a851a891a4718387a175a1a081)) = box17503_11_gram907_run0 := by decide +kernel

private def box17503_11_gram907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram907_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a941))).map Grid.toRows)
private def box17503_11_gram907_run8 : Option (Grid 11) := box17503_11_gram907_run8Rows.map Grid.ofRows
private theorem box17503_11_gram907_run8_eq : (box17503_11_gram907_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a193817251a941)) = box17503_11_gram907_run8 := by decide +kernel

private theorem box17503_11_gram907_run : box17503_11_gram905_right.bind (run row17503Orientation.signs 16 0x321032a921a9927697a193817251a94121a091a851a891a4718387a175a1a081) = box17503_11_gram907_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321032a921a9927697a193817251a94121a091a851a891a4718387a175a1a081 box17503_11_gram907_run0_eq (box17503_11_gram907_run8_eq)

def box17503_11_gram907 : Tree 11 := .close 16 0x321032a921a9927697a193817251a94121a091a851a891a4718387a175a1a081
private theorem box17503_11_gram907_checked : box17503_11_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram905_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram907_run (by decide +kernel)

def box17503_11_gram905 : Tree 11 := .split 13 0xa28582a0a28582a0a081a251a03191a851a8718387a1a3818031 1 10 (130756380179380) box17503_11_gram906 box17503_11_gram907
private theorem box17503_11_gram905_checked : box17503_11_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram903_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram905_run box17503_11_gram905_left_eq box17503_11_gram905_right_eq box17503_11_gram906_checked box17503_11_gram907_checked

def box17503_11_gram903 : Tree 11 := .split 0 0x0 1 8 (138831440114157) box17503_11_gram904 box17503_11_gram905
private theorem box17503_11_gram903_checked : box17503_11_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram902_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram903_run box17503_11_gram903_left_eq box17503_11_gram903_right_eq box17503_11_gram904_checked box17503_11_gram905_checked

private def box17503_11_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram902_right.bind (run row17503Orientation.signs 8 0x504354a14381a94175a853a891a851a891a484a140a1a081a371))).map Grid.toRows)
private def box17503_11_gram908_run0 : Option (Grid 11) := box17503_11_gram908_run0Rows.map Grid.ofRows
private theorem box17503_11_gram908_run0_eq : (box17503_11_gram902_right.bind (run row17503Orientation.signs 8 0x504354a14381a94175a853a891a851a891a484a140a1a081a371)) = box17503_11_gram908_run0 := by decide +kernel

private def box17503_11_gram908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram908_run0.bind (run row17503Orientation.signs 5 0x504354a14381a94175a8))).map Grid.toRows)
private def box17503_11_gram908_run8 : Option (Grid 11) := box17503_11_gram908_run8Rows.map Grid.ofRows
private theorem box17503_11_gram908_run8_eq : (box17503_11_gram908_run0.bind (run row17503Orientation.signs 5 0x504354a14381a94175a8)) = box17503_11_gram908_run8 := by decide +kernel

private theorem box17503_11_gram908_run : box17503_11_gram902_right.bind (run row17503Orientation.signs 13 0x504354a14381a94175a853a891a851a891a484a140a1a081a371) = box17503_11_gram908_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x504354a14381a94175a853a891a851a891a484a140a1a081a371 box17503_11_gram908_run0_eq (box17503_11_gram908_run8_eq)

private def box17503_11_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram908_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram908_left : Option (Grid 11) := box17503_11_gram908_leftRows.map Grid.ofRows
private theorem box17503_11_gram908_left_eq : splitChild? row17503Orientation.signs box17503_11_gram908_run8 0 0 1 8 (138831440114157) false = box17503_11_gram908_left := by decide +kernel

private def box17503_11_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram908_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram908_right : Option (Grid 11) := box17503_11_gram908_rightRows.map Grid.ofRows
private theorem box17503_11_gram908_right_eq : splitChild? row17503Orientation.signs box17503_11_gram908_run8 0 0 1 8 (138831440114157) true = box17503_11_gram908_right := by decide +kernel

private def box17503_11_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram908_left.bind (run row17503Orientation.signs 8 0x5198954354a1612021a05198a285954382a0a285605282a050a84381a081a03153a854a3718387a184a1a381938143818031))).map Grid.toRows)
private def box17503_11_gram909_run0 : Option (Grid 11) := box17503_11_gram909_run0Rows.map Grid.ofRows
private theorem box17503_11_gram909_run0_eq : (box17503_11_gram908_left.bind (run row17503Orientation.signs 8 0x5198954354a1612021a05198a285954382a0a285605282a050a84381a081a03153a854a3718387a184a1a381938143818031)) = box17503_11_gram909_run0 := by decide +kernel

private def box17503_11_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram909_run0.bind (run row17503Orientation.signs 8 0x5198954354a1612021a05198a285954382a0a285605282a050a84381a081a03153a8))).map Grid.toRows)
private def box17503_11_gram909_run8 : Option (Grid 11) := box17503_11_gram909_run8Rows.map Grid.ofRows
private theorem box17503_11_gram909_run8_eq : (box17503_11_gram909_run0.bind (run row17503Orientation.signs 8 0x5198954354a1612021a05198a285954382a0a285605282a050a84381a081a03153a8)) = box17503_11_gram909_run8 := by decide +kernel

private def box17503_11_gram909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram909_run8.bind (run row17503Orientation.signs 8 0x5198954354a1612021a05198a285954382a0))).map Grid.toRows)
private def box17503_11_gram909_run16 : Option (Grid 11) := box17503_11_gram909_run16Rows.map Grid.ofRows
private theorem box17503_11_gram909_run16_eq : (box17503_11_gram909_run8.bind (run row17503Orientation.signs 8 0x5198954354a1612021a05198a285954382a0)) = box17503_11_gram909_run16 := by decide +kernel

private def box17503_11_gram909_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram909_run16.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_11_gram909_run24 : Option (Grid 11) := box17503_11_gram909_run24Rows.map Grid.ofRows
private theorem box17503_11_gram909_run24_eq : (box17503_11_gram909_run16.bind (run row17503Orientation.signs 1 0x5198)) = box17503_11_gram909_run24 := by decide +kernel

private theorem box17503_11_gram909_run : box17503_11_gram908_left.bind (run row17503Orientation.signs 25 0x5198954354a1612021a05198a285954382a0a285605282a050a84381a081a03153a854a3718387a184a1a381938143818031) = box17503_11_gram909_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x5198954354a1612021a05198a285954382a0a285605282a050a84381a081a03153a854a3718387a184a1a381938143818031 box17503_11_gram909_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x5198954354a1612021a05198a285954382a0a285605282a050a84381a081a03153a8 box17503_11_gram909_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x5198954354a1612021a05198a285954382a0 box17503_11_gram909_run16_eq (box17503_11_gram909_run24_eq)))

private def box17503_11_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram909_run24 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram909_left : Option (Grid 11) := box17503_11_gram909_leftRows.map Grid.ofRows
private theorem box17503_11_gram909_left_eq : splitChild? row17503Orientation.signs box17503_11_gram909_run24 0 0 1 10 (143232695550819) false = box17503_11_gram909_left := by decide +kernel

private def box17503_11_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram909_run24 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram909_right : Option (Grid 11) := box17503_11_gram909_rightRows.map Grid.ofRows
private theorem box17503_11_gram909_right_eq : splitChild? row17503Orientation.signs box17503_11_gram909_run24 0 0 1 10 (143232695550819) true = box17503_11_gram909_right := by decide +kernel

private def box17503_11_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram909_left.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285a94397a192a14381725182a021a051a875a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram910_run0 : Option (Grid 11) := box17503_11_gram910_run0Rows.map Grid.ofRows
private theorem box17503_11_gram910_run0_eq : (box17503_11_gram909_left.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285a94397a192a14381725182a021a051a875a184a1a381a081)) = box17503_11_gram910_run0 := by decide +kernel

private def box17503_11_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram910_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285a94397a192a14381))).map Grid.toRows)
private def box17503_11_gram910_run8 : Option (Grid 11) := box17503_11_gram910_run8Rows.map Grid.ofRows
private theorem box17503_11_gram910_run8_eq : (box17503_11_gram910_run0.bind (run row17503Orientation.signs 8 0x321032a921a921a772969276a285a94397a192a14381)) = box17503_11_gram910_run8 := by decide +kernel

private def box17503_11_gram910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram910_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_11_gram910_run16 : Option (Grid 11) := box17503_11_gram910_run16Rows.map Grid.ofRows
private theorem box17503_11_gram910_run16_eq : (box17503_11_gram910_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_11_gram910_run16 := by decide +kernel

private theorem box17503_11_gram910_run : box17503_11_gram909_left.bind (run row17503Orientation.signs 19 0x321032a921a921a772969276a285a94397a192a14381725182a021a051a875a184a1a381a081) = box17503_11_gram910_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a921a772969276a285a94397a192a14381725182a021a051a875a184a1a381a081 box17503_11_gram910_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a921a772969276a285a94397a192a14381 box17503_11_gram910_run8_eq (box17503_11_gram910_run16_eq))

def box17503_11_gram910 : Tree 11 := .close 19 0x321032a921a921a772969276a285a94397a192a14381725182a021a051a875a184a1a381a081
private theorem box17503_11_gram910_checked : box17503_11_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram909_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram910_run (by decide +kernel)

private def box17503_11_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram909_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194a94397a193814381a371725121a0648091a851a8519886a791a4718387a175a184a140a1a081))).map Grid.toRows)
private def box17503_11_gram911_run0 : Option (Grid 11) := box17503_11_gram911_run0Rows.map Grid.ofRows
private theorem box17503_11_gram911_run0_eq : (box17503_11_gram909_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194a94397a193814381a371725121a0648091a851a8519886a791a4718387a175a184a140a1a081)) = box17503_11_gram911_run0 := by decide +kernel

private def box17503_11_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram911_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194a94397a193814381a371725121a0648091a851a85198))).map Grid.toRows)
private def box17503_11_gram911_run8 : Option (Grid 11) := box17503_11_gram911_run8Rows.map Grid.ofRows
private theorem box17503_11_gram911_run8_eq : (box17503_11_gram911_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194a94397a193814381a371725121a0648091a851a85198)) = box17503_11_gram911_run8 := by decide +kernel

private def box17503_11_gram911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram911_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194a94397a19381))).map Grid.toRows)
private def box17503_11_gram911_run16 : Option (Grid 11) := box17503_11_gram911_run16Rows.map Grid.ofRows
private theorem box17503_11_gram911_run16_eq : (box17503_11_gram911_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194a94397a19381)) = box17503_11_gram911_run16 := by decide +kernel

private theorem box17503_11_gram911_run : box17503_11_gram909_right.bind (run row17503Orientation.signs 24 0x321032a9927621766194a94397a193814381a371725121a0648091a851a8519886a791a4718387a175a184a140a1a081) = box17503_11_gram911_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a9927621766194a94397a193814381a371725121a0648091a851a8519886a791a4718387a175a184a140a1a081 box17503_11_gram911_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a9927621766194a94397a193814381a371725121a0648091a851a85198 box17503_11_gram911_run8_eq (box17503_11_gram911_run16_eq))

def box17503_11_gram911 : Tree 11 := .close 24 0x321032a9927621766194a94397a193814381a371725121a0648091a851a8519886a791a4718387a175a184a140a1a081
private theorem box17503_11_gram911_checked : box17503_11_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram909_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram911_run (by decide +kernel)

def box17503_11_gram909 : Tree 11 := .split 25 0x5198954354a1612021a05198a285954382a0a285605282a050a84381a081a03153a854a3718387a184a1a381938143818031 1 10 (143232695550819) box17503_11_gram910 box17503_11_gram911
private theorem box17503_11_gram909_checked : box17503_11_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram908_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram909_run box17503_11_gram909_left_eq box17503_11_gram909_right_eq box17503_11_gram910_checked box17503_11_gram911_checked

private def box17503_11_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram908_right.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941703195a891a8519895a354a3718387a184a1a981a38193814381a08190818031))).map Grid.toRows)
private def box17503_11_gram912_run0 : Option (Grid 11) := box17503_11_gram912_run0Rows.map Grid.ofRows
private theorem box17503_11_gram912_run0_eq : (box17503_11_gram908_right.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941703195a891a8519895a354a3718387a184a1a981a38193814381a08190818031)) = box17503_11_gram912_run0 := by decide +kernel

private def box17503_11_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram912_run0.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941703195a891a8519895a354a3718387a1))).map Grid.toRows)
private def box17503_11_gram912_run8 : Option (Grid 11) := box17503_11_gram912_run8Rows.map Grid.ofRows
private theorem box17503_11_gram912_run8_eq : (box17503_11_gram912_run0.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941703195a891a8519895a354a3718387a1)) = box17503_11_gram912_run8 := by decide +kernel

private def box17503_11_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram912_run8.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941))).map Grid.toRows)
private def box17503_11_gram912_run16 : Option (Grid 11) := box17503_11_gram912_run16Rows.map Grid.ofRows
private theorem box17503_11_gram912_run16_eq : (box17503_11_gram912_run8.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941)) = box17503_11_gram912_run16 := by decide +kernel

private def box17503_11_gram912_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram912_run16.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a1))).map Grid.toRows)
private def box17503_11_gram912_run24 : Option (Grid 11) := box17503_11_gram912_run24Rows.map Grid.ofRows
private theorem box17503_11_gram912_run24_eq : (box17503_11_gram912_run16.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a1)) = box17503_11_gram912_run24 := by decide +kernel

private def box17503_11_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram912_run24.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052))).map Grid.toRows)
private def box17503_11_gram912_run32 : Option (Grid 11) := box17503_11_gram912_run32Rows.map Grid.ofRows
private theorem box17503_11_gram912_run32_eq : (box17503_11_gram912_run24.bind (run row17503Orientation.signs 8 0x421040962176907661946084615260526571725186906480612090766052)) = box17503_11_gram912_run32 := by decide +kernel

private def box17503_11_gram912_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram912_run32.bind (run row17503Orientation.signs 7 0x4210409621769076619460846152))).map Grid.toRows)
private def box17503_11_gram912_run40 : Option (Grid 11) := box17503_11_gram912_run40Rows.map Grid.ofRows
private theorem box17503_11_gram912_run40_eq : (box17503_11_gram912_run32.bind (run row17503Orientation.signs 7 0x4210409621769076619460846152)) = box17503_11_gram912_run40 := by decide +kernel

private theorem box17503_11_gram912_run : box17503_11_gram908_right.bind (run row17503Orientation.signs 47 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941703195a891a8519895a354a3718387a184a1a981a38193814381a08190818031) = box17503_11_gram912_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941703195a891a8519895a354a3718387a184a1a981a38193814381a08190818031 box17503_11_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941703195a891a8519895a354a3718387a1 box17503_11_gram912_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941 box17503_11_gram912_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a1 box17503_11_gram912_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x421040962176907661946084615260526571725186906480612090766052 box17503_11_gram912_run32_eq (box17503_11_gram912_run40_eq)))))

def box17503_11_gram912 : Tree 11 := .close 47 0x421040962176907661946084615260526571725186906480612090766052867165712150612051986194605275a164a995a850a85198a09897a14251a941703195a891a8519895a354a3718387a184a1a981a38193814381a08190818031
private theorem box17503_11_gram912_checked : box17503_11_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram908_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram912_run (by decide +kernel)

def box17503_11_gram908 : Tree 11 := .split 13 0x504354a14381a94175a853a891a851a891a484a140a1a081a371 1 8 (138831440114157) box17503_11_gram909 box17503_11_gram912
private theorem box17503_11_gram908_checked : box17503_11_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram902_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram908_run box17503_11_gram908_left_eq box17503_11_gram908_right_eq box17503_11_gram909_checked box17503_11_gram912_checked

def box17503_11_gram902 : Tree 11 := .split 4 0x9031938191a8a285 1 10 (136994537865100) box17503_11_gram903 box17503_11_gram908
private theorem box17503_11_gram902_checked : box17503_11_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram901_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram902_run box17503_11_gram902_left_eq box17503_11_gram902_right_eq box17503_11_gram903_checked box17503_11_gram908_checked

private def box17503_11_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram901_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_11_gram913_run0 : Option (Grid 11) := box17503_11_gram913_run0Rows.map Grid.ofRows
private theorem box17503_11_gram913_run0_eq : (box17503_11_gram901_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_11_gram913_run0 := by decide +kernel

private theorem box17503_11_gram913_run : box17503_11_gram901_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_11_gram913_run0 :=
  box17503_11_gram913_run0_eq

private def box17503_11_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram913_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram913_left : Option (Grid 11) := box17503_11_gram913_leftRows.map Grid.ofRows
private theorem box17503_11_gram913_left_eq : splitChild? row17503Orientation.signs box17503_11_gram913_run0 0 0 1 10 (136994537865100) false = box17503_11_gram913_left := by decide +kernel

private def box17503_11_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram913_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram913_right : Option (Grid 11) := box17503_11_gram913_rightRows.map Grid.ofRows
private theorem box17503_11_gram913_right_eq : splitChild? row17503Orientation.signs box17503_11_gram913_run0 0 0 1 10 (136994537865100) true = box17503_11_gram913_right := by decide +kernel

private def box17503_11_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram913_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_11_gram914_run0 : Option (Grid 11) := box17503_11_gram914_run0Rows.map Grid.ofRows
private theorem box17503_11_gram914_run0_eq : (box17503_11_gram913_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_11_gram914_run0 := by decide +kernel

private theorem box17503_11_gram914_run : box17503_11_gram913_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_11_gram914_run0 :=
  box17503_11_gram914_run0_eq

private def box17503_11_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram914_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram914_left : Option (Grid 11) := box17503_11_gram914_leftRows.map Grid.ofRows
private theorem box17503_11_gram914_left_eq : splitChild? row17503Orientation.signs box17503_11_gram914_run0 0 0 1 8 (138831440114157) false = box17503_11_gram914_left := by decide +kernel

private def box17503_11_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram914_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram914_right : Option (Grid 11) := box17503_11_gram914_rightRows.map Grid.ofRows
private theorem box17503_11_gram914_right_eq : splitChild? row17503Orientation.signs box17503_11_gram914_run0 0 0 1 8 (138831440114157) true = box17503_11_gram914_right := by decide +kernel

private def box17503_11_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram914_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943954354a1938143819081408182a053a850a8918484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram915_run0 : Option (Grid 11) := box17503_11_gram915_run0Rows.map Grid.ofRows
private theorem box17503_11_gram915_run0_eq : (box17503_11_gram914_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943954354a1938143819081408182a053a850a8918484a190a1a981a381a0818031)) = box17503_11_gram915_run0 := by decide +kernel

private def box17503_11_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram915_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943954354a1938143819081408182a053a8))).map Grid.toRows)
private def box17503_11_gram915_run8 : Option (Grid 11) := box17503_11_gram915_run8Rows.map Grid.ofRows
private theorem box17503_11_gram915_run8_eq : (box17503_11_gram915_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943954354a1938143819081408182a053a8)) = box17503_11_gram915_run8 := by decide +kernel

private def box17503_11_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram915_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943))).map Grid.toRows)
private def box17503_11_gram915_run16 : Option (Grid 11) := box17503_11_gram915_run16Rows.map Grid.ofRows
private theorem box17503_11_gram915_run16_eq : (box17503_11_gram915_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943)) = box17503_11_gram915_run16 := by decide +kernel

private def box17503_11_gram915_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram915_run16.bind (run row17503Orientation.signs 6 0xa092905292a19081a940a920))).map Grid.toRows)
private def box17503_11_gram915_run24 : Option (Grid 11) := box17503_11_gram915_run24Rows.map Grid.ofRows
private theorem box17503_11_gram915_run24_eq : (box17503_11_gram915_run16.bind (run row17503Orientation.signs 6 0xa092905292a19081a940a920)) = box17503_11_gram915_run24 := by decide +kernel

private theorem box17503_11_gram915_run : box17503_11_gram914_left.bind (run row17503Orientation.signs 30 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943954354a1938143819081408182a053a850a8918484a190a1a981a381a0818031) = box17503_11_gram915_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943954354a1938143819081408182a053a850a8918484a190a1a981a381a0818031 box17503_11_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943954354a1938143819081408182a053a8 box17503_11_gram915_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943 box17503_11_gram915_run16_eq (box17503_11_gram915_run24_eq)))

def box17503_11_gram915 : Tree 11 := .close 30 0xa092905292a19081a940a920a28591a2905292a182a021a0a285a943954354a1938143819081408182a053a850a8918484a190a1a981a381a0818031
private theorem box17503_11_gram915_checked : box17503_11_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram914_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram915_run (by decide +kernel)

private def box17503_11_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram914_right.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram916_run0 : Option (Grid 11) := box17503_11_gram916_run0Rows.map Grid.ofRows
private theorem box17503_11_gram916_run0_eq : (box17503_11_gram914_right.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031)) = box17503_11_gram916_run0 := by decide +kernel

private def box17503_11_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram916_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0a285a943954354a19381438182a053a8))).map Grid.toRows)
private def box17503_11_gram916_run8 : Option (Grid 11) := box17503_11_gram916_run8Rows.map Grid.ofRows
private theorem box17503_11_gram916_run8_eq : (box17503_11_gram916_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0a285a943954354a19381438182a053a8)) = box17503_11_gram916_run8 := by decide +kernel

private def box17503_11_gram916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram916_run8.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0))).map Grid.toRows)
private def box17503_11_gram916_run16 : Option (Grid 11) := box17503_11_gram916_run16Rows.map Grid.ofRows
private theorem box17503_11_gram916_run16_eq : (box17503_11_gram916_run8.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a121a0a28582a0)) = box17503_11_gram916_run16 := by decide +kernel

private def box17503_11_gram916_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram916_run16.bind (run row17503Orientation.signs 1 0xa840))).map Grid.toRows)
private def box17503_11_gram916_run24 : Option (Grid 11) := box17503_11_gram916_run24Rows.map Grid.ofRows
private theorem box17503_11_gram916_run24_eq : (box17503_11_gram916_run16.bind (run row17503Orientation.signs 1 0xa840)) = box17503_11_gram916_run24 := by decide +kernel

private theorem box17503_11_gram916_run : box17503_11_gram914_right.bind (run row17503Orientation.signs 25 0xa8408410409890a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031) = box17503_11_gram916_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa8408410409890a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031 box17503_11_gram916_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa8408410409890a2905292a121a0a28582a0a285a943954354a19381438182a053a8 box17503_11_gram916_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa8408410409890a2905292a121a0a28582a0 box17503_11_gram916_run16_eq (box17503_11_gram916_run24_eq)))

def box17503_11_gram916 : Tree 11 := .close 25 0xa8408410409890a2905292a121a0a28582a0a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031
private theorem box17503_11_gram916_checked : box17503_11_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram914_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram916_run (by decide +kernel)

def box17503_11_gram914 : Tree 11 := .split 2 0xa25151a8 1 8 (138831440114157) box17503_11_gram915 box17503_11_gram916
private theorem box17503_11_gram914_checked : box17503_11_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram913_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram914_run box17503_11_gram914_left_eq box17503_11_gram914_right_eq box17503_11_gram915_checked box17503_11_gram916_checked

private def box17503_11_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram913_right.bind (run row17503Orientation.signs 4 0x54a151a891a451a4))).map Grid.toRows)
private def box17503_11_gram917_run0 : Option (Grid 11) := box17503_11_gram917_run0Rows.map Grid.ofRows
private theorem box17503_11_gram917_run0_eq : (box17503_11_gram913_right.bind (run row17503Orientation.signs 4 0x54a151a891a451a4)) = box17503_11_gram917_run0 := by decide +kernel

private theorem box17503_11_gram917_run : box17503_11_gram913_right.bind (run row17503Orientation.signs 4 0x54a151a891a451a4) = box17503_11_gram917_run0 :=
  box17503_11_gram917_run0_eq

private def box17503_11_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram917_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram917_left : Option (Grid 11) := box17503_11_gram917_leftRows.map Grid.ofRows
private theorem box17503_11_gram917_left_eq : splitChild? row17503Orientation.signs box17503_11_gram917_run0 0 0 1 8 (138831440114157) false = box17503_11_gram917_left := by decide +kernel

private def box17503_11_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram917_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram917_right : Option (Grid 11) := box17503_11_gram917_rightRows.map Grid.ofRows
private theorem box17503_11_gram917_right_eq : splitChild? row17503Orientation.signs box17503_11_gram917_run0 0 0 1 8 (138831440114157) true = box17503_11_gram917_right := by decide +kernel

private def box17503_11_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram917_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a943954343814081a251215053a851a850a884a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram918_run0 : Option (Grid 11) := box17503_11_gram918_run0Rows.map Grid.ofRows
private theorem box17503_11_gram918_run0_eq : (box17503_11_gram917_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a943954343814081a251215053a851a850a884a1a981a3819381a0818031)) = box17503_11_gram918_run0 := by decide +kernel

private def box17503_11_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram918_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a943954343814081a251215053a8))).map Grid.toRows)
private def box17503_11_gram918_run8 : Option (Grid 11) := box17503_11_gram918_run8Rows.map Grid.ofRows
private theorem box17503_11_gram918_run8_eq : (box17503_11_gram918_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a943954343814081a251215053a8)) = box17503_11_gram918_run8 := by decide +kernel

private def box17503_11_gram918_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram918_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a121a0a285))).map Grid.toRows)
private def box17503_11_gram918_run16 : Option (Grid 11) := box17503_11_gram918_run16Rows.map Grid.ofRows
private theorem box17503_11_gram918_run16_eq : (box17503_11_gram918_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a121a0a285)) = box17503_11_gram918_run16 := by decide +kernel

private theorem box17503_11_gram918_run : box17503_11_gram917_left.bind (run row17503Orientation.signs 22 0x809490a2905292a121a0a28582a0a943954343814081a251215053a851a850a884a1a981a3819381a0818031) = box17503_11_gram918_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a121a0a28582a0a943954343814081a251215053a851a850a884a1a981a3819381a0818031 box17503_11_gram918_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a121a0a28582a0a943954343814081a251215053a8 box17503_11_gram918_run8_eq (box17503_11_gram918_run16_eq))

def box17503_11_gram918 : Tree 11 := .close 22 0x809490a2905292a121a0a28582a0a943954343814081a251215053a851a850a884a1a981a3819381a0818031
private theorem box17503_11_gram918_checked : box17503_11_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram917_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram918_run (by decide +kernel)

private def box17503_11_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram917_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a081a04195439381438140817451a251a94175a853a891a851a8718387a184a18031))).map Grid.toRows)
private def box17503_11_gram919_run0 : Option (Grid 11) := box17503_11_gram919_run0Rows.map Grid.ofRows
private theorem box17503_11_gram919_run0_eq : (box17503_11_gram917_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a081a04195439381438140817451a251a94175a853a891a851a8718387a184a18031)) = box17503_11_gram919_run0 := by decide +kernel

private def box17503_11_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram919_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a081a04195439381438140817451a251a941))).map Grid.toRows)
private def box17503_11_gram919_run8 : Option (Grid 11) := box17503_11_gram919_run8Rows.map Grid.ofRows
private theorem box17503_11_gram919_run8_eq : (box17503_11_gram919_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a081a04195439381438140817451a251a941)) = box17503_11_gram919_run8 := by decide +kernel

private def box17503_11_gram919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram919_run8.bind (run row17503Orientation.signs 4 0x82a0a28582a0a081))).map Grid.toRows)
private def box17503_11_gram919_run16 : Option (Grid 11) := box17503_11_gram919_run16Rows.map Grid.ofRows
private theorem box17503_11_gram919_run16_eq : (box17503_11_gram919_run8.bind (run row17503Orientation.signs 4 0x82a0a28582a0a081)) = box17503_11_gram919_run16 := by decide +kernel

private theorem box17503_11_gram919_run : box17503_11_gram917_right.bind (run row17503Orientation.signs 20 0x82a0a28582a0a081a04195439381438140817451a251a94175a853a891a851a8718387a184a18031) = box17503_11_gram919_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82a0a28582a0a081a04195439381438140817451a251a94175a853a891a851a8718387a184a18031 box17503_11_gram919_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82a0a28582a0a081a04195439381438140817451a251a941 box17503_11_gram919_run8_eq (box17503_11_gram919_run16_eq))

private def box17503_11_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram919_run16 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram919_left : Option (Grid 11) := box17503_11_gram919_leftRows.map Grid.ofRows
private theorem box17503_11_gram919_left_eq : splitChild? row17503Orientation.signs box17503_11_gram919_run16 0 0 8 10 (-105803749436503) false = box17503_11_gram919_left := by decide +kernel

private def box17503_11_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram919_run16 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram919_right : Option (Grid 11) := box17503_11_gram919_rightRows.map Grid.ofRows
private theorem box17503_11_gram919_right_eq : splitChild? row17503Orientation.signs box17503_11_gram919_run16 0 0 8 10 (-105803749436503) true = box17503_11_gram919_right := by decide +kernel

private def box17503_11_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram919_left.bind (run row17503Orientation.signs 8 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1438190814251215053a891a851a850a886a7a2857183a94387a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram920_run0 : Option (Grid 11) := box17503_11_gram920_run0Rows.map Grid.ofRows
private theorem box17503_11_gram920_run0_eq : (box17503_11_gram919_left.bind (run row17503Orientation.signs 8 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1438190814251215053a891a851a850a886a7a2857183a94387a184a1a381a081)) = box17503_11_gram920_run0 := by decide +kernel

private def box17503_11_gram920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram920_run0.bind (run row17503Orientation.signs 8 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1438190814251215053a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram920_run8 : Option (Grid 11) := box17503_11_gram920_run8Rows.map Grid.ofRows
private theorem box17503_11_gram920_run8_eq : (box17503_11_gram920_run0.bind (run row17503Orientation.signs 8 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1438190814251215053a891a851a850a8)) = box17503_11_gram920_run8 := by decide +kernel

private def box17503_11_gram920_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram920_run8.bind (run row17503Orientation.signs 8 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1))).map Grid.toRows)
private def box17503_11_gram920_run16 : Option (Grid 11) := box17503_11_gram920_run16Rows.map Grid.ofRows
private theorem box17503_11_gram920_run16_eq : (box17503_11_gram920_run8.bind (run row17503Orientation.signs 8 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1)) = box17503_11_gram920_run16 := by decide +kernel

private def box17503_11_gram920_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram920_run16.bind (run row17503Orientation.signs 8 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a8))).map Grid.toRows)
private def box17503_11_gram920_run24 : Option (Grid 11) := box17503_11_gram920_run24Rows.map Grid.ofRows
private theorem box17503_11_gram920_run24_eq : (box17503_11_gram920_run16.bind (run row17503Orientation.signs 8 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a8)) = box17503_11_gram920_run24 := by decide +kernel

private def box17503_11_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram920_run24.bind (run row17503Orientation.signs 8 0x6094608464828652905260524052504286716571824042768295))).map Grid.toRows)
private def box17503_11_gram920_run32 : Option (Grid 11) := box17503_11_gram920_run32Rows.map Grid.ofRows
private theorem box17503_11_gram920_run32_eq : (box17503_11_gram920_run24.bind (run row17503Orientation.signs 8 0x6094608464828652905260524052504286716571824042768295)) = box17503_11_gram920_run32 := by decide +kernel

private def box17503_11_gram920_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram920_run32.bind (run row17503Orientation.signs 5 0x60946084648286529052))).map Grid.toRows)
private def box17503_11_gram920_run40 : Option (Grid 11) := box17503_11_gram920_run40Rows.map Grid.ofRows
private theorem box17503_11_gram920_run40_eq : (box17503_11_gram920_run32.bind (run row17503Orientation.signs 5 0x60946084648286529052)) = box17503_11_gram920_run40 := by decide +kernel

private theorem box17503_11_gram920_run : box17503_11_gram919_left.bind (run row17503Orientation.signs 45 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1438190814251215053a891a851a850a886a7a2857183a94387a184a1a381a081) = box17503_11_gram920_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1438190814251215053a891a851a850a886a7a2857183a94387a184a1a381a081 box17503_11_gram920_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1438190814251215053a891a851a850a8 box17503_11_gram920_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1 box17503_11_gram920_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a8 box17503_11_gram920_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x6094608464828652905260524052504286716571824042768295 box17503_11_gram920_run32_eq (box17503_11_gram920_run40_eq)))))

def box17503_11_gram920 : Tree 11 := .close 45 0x609460846482865290526052405250428671657182404276829561944253725164806120321064a995a87296a943605297a175a174a154a192a1438190814251215053a891a851a850a886a7a2857183a94387a184a1a381a081
private theorem box17503_11_gram920_checked : box17503_11_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram919_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram920_run (by decide +kernel)

private def box17503_11_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram919_right.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943905292a1938143819081a25182a0215095a891a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_11_gram921_run0 : Option (Grid 11) := box17503_11_gram921_run0Rows.map Grid.ofRows
private theorem box17503_11_gram921_run0_eq : (box17503_11_gram919_right.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943905292a1938143819081a25182a0215095a891a851a850a8a94384a1a381a081)) = box17503_11_gram921_run0 := by decide +kernel

private def box17503_11_gram921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram921_run0.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943905292a1938143819081a25182a02150))).map Grid.toRows)
private def box17503_11_gram921_run8 : Option (Grid 11) := box17503_11_gram921_run8Rows.map Grid.ofRows
private theorem box17503_11_gram921_run8_eq : (box17503_11_gram921_run0.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943905292a1938143819081a25182a02150)) = box17503_11_gram921_run8 := by decide +kernel

private def box17503_11_gram921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram921_run8.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943))).map Grid.toRows)
private def box17503_11_gram921_run16 : Option (Grid 11) := box17503_11_gram921_run16Rows.map Grid.ofRows
private theorem box17503_11_gram921_run16_eq : (box17503_11_gram921_run8.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943)) = box17503_11_gram921_run16 := by decide +kernel

private def box17503_11_gram921_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram921_run16.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a193819180))).map Grid.toRows)
private def box17503_11_gram921_run24 : Option (Grid 11) := box17503_11_gram921_run24Rows.map Grid.ofRows
private theorem box17503_11_gram921_run24_eq : (box17503_11_gram921_run16.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a193819180)) = box17503_11_gram921_run24 := by decide +kernel

private def box17503_11_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram921_run24.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130))).map Grid.toRows)
private def box17503_11_gram921_run32 : Option (Grid 11) := box17503_11_gram921_run32Rows.map Grid.ofRows
private theorem box17503_11_gram921_run32_eq : (box17503_11_gram921_run24.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130)) = box17503_11_gram921_run32 := by decide +kernel

private def box17503_11_gram921_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram921_run32.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a96194))).map Grid.toRows)
private def box17503_11_gram921_run40 : Option (Grid 11) := box17503_11_gram921_run40Rows.map Grid.ofRows
private theorem box17503_11_gram921_run40_eq : (box17503_11_gram921_run32.bind (run row17503Orientation.signs 8 0xa392a37292a172a1a29193817261a941a98091802130321032a96194)) = box17503_11_gram921_run40 := by decide +kernel

private def box17503_11_gram921_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram921_run40.bind (run row17503Orientation.signs 6 0xa392a37292a172a1a2919381))).map Grid.toRows)
private def box17503_11_gram921_run48 : Option (Grid 11) := box17503_11_gram921_run48Rows.map Grid.ofRows
private theorem box17503_11_gram921_run48_eq : (box17503_11_gram921_run40.bind (run row17503Orientation.signs 6 0xa392a37292a172a1a2919381)) = box17503_11_gram921_run48 := by decide +kernel

private theorem box17503_11_gram921_run : box17503_11_gram919_right.bind (run row17503Orientation.signs 54 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943905292a1938143819081a25182a0215095a891a851a850a8a94384a1a381a081) = box17503_11_gram921_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943905292a1938143819081a25182a0215095a891a851a850a8a94384a1a381a081 box17503_11_gram921_run0_eq (run_from_eq row17503Orientation.signs 8 38 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943905292a1938143819081a25182a02150 box17503_11_gram921_run8_eq (run_from_eq row17503Orientation.signs 8 30 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943 box17503_11_gram921_run16_eq (run_from_eq row17503Orientation.signs 8 22 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a193819180 box17503_11_gram921_run24_eq (run_from_eq row17503Orientation.signs 8 14 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130 box17503_11_gram921_run32_eq (run_from_eq row17503Orientation.signs 8 6 0xa392a37292a172a1a29193817261a941a98091802130321032a96194 box17503_11_gram921_run40_eq (box17503_11_gram921_run48_eq))))))

def box17503_11_gram921 : Tree 11 := .close 54 0xa392a37292a172a1a29193817261a941a98091802130321032a9619490a26152905292a19381a94191802130321064a932a9a943905292a1938191802130321032a995a87296a2859285a943905292a1938143819081a25182a0215095a891a851a850a8a94384a1a381a081
private theorem box17503_11_gram921_checked : box17503_11_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram919_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram921_run (by decide +kernel)

def box17503_11_gram919 : Tree 11 := .split 20 0x82a0a28582a0a081a04195439381438140817451a251a94175a853a891a851a8718387a184a18031 8 10 (-105803749436503) box17503_11_gram920 box17503_11_gram921
private theorem box17503_11_gram919_checked : box17503_11_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram917_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram919_run box17503_11_gram919_left_eq box17503_11_gram919_right_eq box17503_11_gram920_checked box17503_11_gram921_checked

def box17503_11_gram917 : Tree 11 := .split 4 0x54a151a891a451a4 1 8 (138831440114157) box17503_11_gram918 box17503_11_gram919
private theorem box17503_11_gram917_checked : box17503_11_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram913_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram917_run box17503_11_gram917_left_eq box17503_11_gram917_right_eq box17503_11_gram918_checked box17503_11_gram919_checked

def box17503_11_gram913 : Tree 11 := .split 3 0x9031938191a8 1 10 (136994537865100) box17503_11_gram914 box17503_11_gram917
private theorem box17503_11_gram913_checked : box17503_11_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram901_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram913_run box17503_11_gram913_left_eq box17503_11_gram913_right_eq box17503_11_gram914_checked box17503_11_gram917_checked

def box17503_11_gram901 : Tree 11 := .split 0 0x0 8 10 (-112041907122223) box17503_11_gram902 box17503_11_gram913
private theorem box17503_11_gram901_checked : box17503_11_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram891_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram901_run box17503_11_gram901_left_eq box17503_11_gram901_right_eq box17503_11_gram902_checked box17503_11_gram913_checked

def box17503_11_gram891 : Tree 11 := .split 2 0x91a451a4 1 8 (126722505192529) box17503_11_gram892 box17503_11_gram901
theorem box17503_11_gram891_checked : box17503_11_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram871_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram891_run box17503_11_gram891_left_eq box17503_11_gram891_right_eq box17503_11_gram892_checked box17503_11_gram901_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
