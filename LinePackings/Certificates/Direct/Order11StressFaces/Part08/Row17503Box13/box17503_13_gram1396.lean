module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1395_left.bind (run row17503Orientation.signs 8 0x90a1a041403175a154a14381a941903175a891a851a884a1a081))).map Grid.toRows)
private def box17503_13_gram1396_run0 : Option (Grid 11) := box17503_13_gram1396_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1396_run0_eq : (box17503_13_gram1395_left.bind (run row17503Orientation.signs 8 0x90a1a041403175a154a14381a941903175a891a851a884a1a081)) = box17503_13_gram1396_run0 := by decide +kernel

private def box17503_13_gram1396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1396_run0.bind (run row17503Orientation.signs 5 0x90a1a041403175a154a1))).map Grid.toRows)
private def box17503_13_gram1396_run8 : Option (Grid 11) := box17503_13_gram1396_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1396_run8_eq : (box17503_13_gram1396_run0.bind (run row17503Orientation.signs 5 0x90a1a041403175a154a1)) = box17503_13_gram1396_run8 := by decide +kernel

private theorem box17503_13_gram1396_run : box17503_13_gram1395_left.bind (run row17503Orientation.signs 13 0x90a1a041403175a154a14381a941903175a891a851a884a1a081) = box17503_13_gram1396_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a1a041403175a154a14381a941903175a891a851a884a1a081 box17503_13_gram1396_run0_eq (box17503_13_gram1396_run8_eq)

private def box17503_13_gram1396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1396_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1396_left : Option (Grid 11) := box17503_13_gram1396_leftRows.map Grid.ofRows
private theorem box17503_13_gram1396_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1396_run8 0 0 1 8 (188213684013902) false = box17503_13_gram1396_left := by decide +kernel

private def box17503_13_gram1396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1396_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1396_right : Option (Grid 11) := box17503_13_gram1396_rightRows.map Grid.ofRows
private theorem box17503_13_gram1396_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1396_run8 0 0 1 8 (188213684013902) true = box17503_13_gram1396_right := by decide +kernel

private def box17503_13_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1396_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_13_gram1397_run0 : Option (Grid 11) := box17503_13_gram1397_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1397_run0_eq : (box17503_13_gram1396_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_13_gram1397_run0 := by decide +kernel

private theorem box17503_13_gram1397_run : box17503_13_gram1396_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_13_gram1397_run0 :=
  box17503_13_gram1397_run0_eq

private def box17503_13_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1397_run0 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1397_left : Option (Grid 11) := box17503_13_gram1397_leftRows.map Grid.ofRows
private theorem box17503_13_gram1397_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1397_run0 0 0 1 10 (107402298732381) false = box17503_13_gram1397_left := by decide +kernel

private def box17503_13_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1397_run0 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1397_right : Option (Grid 11) := box17503_13_gram1397_rightRows.map Grid.ofRows
private theorem box17503_13_gram1397_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1397_run0 0 0 1 10 (107402298732381) true = box17503_13_gram1397_right := by decide +kernel

private def box17503_13_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1397_left.bind (run row17503Orientation.signs 8 0xa25121a09276a251725121a0a25121a0954397a175a1a2514251a94153a851a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram1398_run0 : Option (Grid 11) := box17503_13_gram1398_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1398_run0_eq : (box17503_13_gram1397_left.bind (run row17503Orientation.signs 8 0xa25121a09276a251725121a0a25121a0954397a175a1a2514251a94153a851a8918484a1a081)) = box17503_13_gram1398_run0 := by decide +kernel

private def box17503_13_gram1398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1398_run0.bind (run row17503Orientation.signs 8 0xa25121a09276a251725121a0a25121a0954397a175a1))).map Grid.toRows)
private def box17503_13_gram1398_run8 : Option (Grid 11) := box17503_13_gram1398_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1398_run8_eq : (box17503_13_gram1398_run0.bind (run row17503Orientation.signs 8 0xa25121a09276a251725121a0a25121a0954397a175a1)) = box17503_13_gram1398_run8 := by decide +kernel

private def box17503_13_gram1398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1398_run8.bind (run row17503Orientation.signs 3 0xa25121a09276))).map Grid.toRows)
private def box17503_13_gram1398_run16 : Option (Grid 11) := box17503_13_gram1398_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1398_run16_eq : (box17503_13_gram1398_run8.bind (run row17503Orientation.signs 3 0xa25121a09276)) = box17503_13_gram1398_run16 := by decide +kernel

private theorem box17503_13_gram1398_run : box17503_13_gram1397_left.bind (run row17503Orientation.signs 19 0xa25121a09276a251725121a0a25121a0954397a175a1a2514251a94153a851a8918484a1a081) = box17503_13_gram1398_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa25121a09276a251725121a0a25121a0954397a175a1a2514251a94153a851a8918484a1a081 box17503_13_gram1398_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a09276a251725121a0a25121a0954397a175a1 box17503_13_gram1398_run8_eq (box17503_13_gram1398_run16_eq))

private def box17503_13_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1398_run16 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1398_left : Option (Grid 11) := box17503_13_gram1398_leftRows.map Grid.ofRows
private theorem box17503_13_gram1398_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1398_run16 0 0 8 10 (-95024492582796) false = box17503_13_gram1398_left := by decide +kernel

private def box17503_13_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1398_run16 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1398_right : Option (Grid 11) := box17503_13_gram1398_rightRows.map Grid.ofRows
private theorem box17503_13_gram1398_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1398_run16 0 0 8 10 (-95024492582796) true = box17503_13_gram1398_right := by decide +kernel

private def box17503_13_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1398_left.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a2517251a941502121a091a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram1399_run0 : Option (Grid 11) := box17503_13_gram1399_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1399_run0_eq : (box17503_13_gram1398_left.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a2517251a941502121a091a851a850a8918484a1a081)) = box17503_13_gram1399_run0 := by decide +kernel

private def box17503_13_gram1399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1399_run0.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a2517251a941))).map Grid.toRows)
private def box17503_13_gram1399_run8 : Option (Grid 11) := box17503_13_gram1399_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1399_run8_eq : (box17503_13_gram1399_run0.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905297a192a142a1a2517251a941)) = box17503_13_gram1399_run8 := by decide +kernel

private def box17503_13_gram1399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1399_run8.bind (run row17503Orientation.signs 4 0x421021a940989276))).map Grid.toRows)
private def box17503_13_gram1399_run16 : Option (Grid 11) := box17503_13_gram1399_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1399_run16_eq : (box17503_13_gram1399_run8.bind (run row17503Orientation.signs 4 0x421021a940989276)) = box17503_13_gram1399_run16 := by decide +kernel

private theorem box17503_13_gram1399_run : box17503_13_gram1398_left.bind (run row17503Orientation.signs 20 0x421021a94098927690a2905297a192a142a1a2517251a941502121a091a851a850a8918484a1a081) = box17503_13_gram1399_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x421021a94098927690a2905297a192a142a1a2517251a941502121a091a851a850a8918484a1a081 box17503_13_gram1399_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x421021a94098927690a2905297a192a142a1a2517251a941 box17503_13_gram1399_run8_eq (box17503_13_gram1399_run16_eq))

def box17503_13_gram1399 : Tree 11 := .close 20 0x421021a94098927690a2905297a192a142a1a2517251a941502121a091a851a850a8918484a1a081
private theorem box17503_13_gram1399_checked : box17503_13_gram1399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1398_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1399_run (by decide +kernel)

private def box17503_13_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1398_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram1400_run0 : Option (Grid 11) := box17503_13_gram1400_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1400_run0_eq : (box17503_13_gram1398_right.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918484a1a081)) = box17503_13_gram1400_run0 := by decide +kernel

private def box17503_13_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1400_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_13_gram1400_run8 : Option (Grid 11) := box17503_13_gram1400_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1400_run8_eq : (box17503_13_gram1400_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_13_gram1400_run8 := by decide +kernel

private theorem box17503_13_gram1400_run : box17503_13_gram1398_right.bind (run row17503Orientation.signs 11 0x927697a192a1a2517251a94121a051a8918484a1a081) = box17503_13_gram1400_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a2517251a94121a051a8918484a1a081 box17503_13_gram1400_run0_eq (box17503_13_gram1400_run8_eq)

def box17503_13_gram1400 : Tree 11 := .close 11 0x927697a192a1a2517251a94121a051a8918484a1a081
private theorem box17503_13_gram1400_checked : box17503_13_gram1400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1398_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1400_run (by decide +kernel)

def box17503_13_gram1398 : Tree 11 := .split 19 0xa25121a09276a251725121a0a25121a0954397a175a1a2514251a94153a851a8918484a1a081 8 10 (-95024492582796) box17503_13_gram1399 box17503_13_gram1400
private theorem box17503_13_gram1398_checked : box17503_13_gram1398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1397_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1398_run box17503_13_gram1398_left_eq box17503_13_gram1398_right_eq box17503_13_gram1399_checked box17503_13_gram1400_checked

private def box17503_13_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1397_right.bind (run row17503Orientation.signs 7 0xa25121a075a1a25151a891a4a081))).map Grid.toRows)
private def box17503_13_gram1401_run0 : Option (Grid 11) := box17503_13_gram1401_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1401_run0_eq : (box17503_13_gram1397_right.bind (run row17503Orientation.signs 7 0xa25121a075a1a25151a891a4a081)) = box17503_13_gram1401_run0 := by decide +kernel

private theorem box17503_13_gram1401_run : box17503_13_gram1397_right.bind (run row17503Orientation.signs 7 0xa25121a075a1a25151a891a4a081) = box17503_13_gram1401_run0 :=
  box17503_13_gram1401_run0_eq

private def box17503_13_gram1401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1401_run0 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1401_left : Option (Grid 11) := box17503_13_gram1401_leftRows.map Grid.ofRows
private theorem box17503_13_gram1401_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1401_run0 0 0 8 10 (-95024492582796) false = box17503_13_gram1401_left := by decide +kernel

private def box17503_13_gram1401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1401_run0 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1401_right : Option (Grid 11) := box17503_13_gram1401_rightRows.map Grid.ofRows
private theorem box17503_13_gram1401_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1401_run0 0 0 8 10 (-95024492582796) true = box17503_13_gram1401_right := by decide +kernel

private def box17503_13_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1401_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a154a143813251a94121a053a891a851a8908487a384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1402_run0 : Option (Grid 11) := box17503_13_gram1402_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1402_run0_eq : (box17503_13_gram1401_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a154a143813251a94121a053a891a851a8908487a384a140a1a381a081a25121a0)) = box17503_13_gram1402_run0 := by decide +kernel

private def box17503_13_gram1402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1402_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a154a143813251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_13_gram1402_run8 : Option (Grid 11) := box17503_13_gram1402_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1402_run8_eq : (box17503_13_gram1402_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a154a143813251a94121a053a891a851a8)) = box17503_13_gram1402_run8 := by decide +kernel

private def box17503_13_gram1402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1402_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a1))).map Grid.toRows)
private def box17503_13_gram1402_run16 : Option (Grid 11) := box17503_13_gram1402_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1402_run16_eq : (box17503_13_gram1402_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a1)) = box17503_13_gram1402_run16 := by decide +kernel

private def box17503_13_gram1402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1402_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130))).map Grid.toRows)
private def box17503_13_gram1402_run24 : Option (Grid 11) := box17503_13_gram1402_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1402_run24_eq : (box17503_13_gram1402_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130)) = box17503_13_gram1402_run24 := by decide +kernel

private def box17503_13_gram1402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1402_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762))).map Grid.toRows)
private def box17503_13_gram1402_run32 : Option (Grid 11) := box17503_13_gram1402_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1402_run32_eq : (box17503_13_gram1402_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762)) = box17503_13_gram1402_run32 := by decide +kernel

private def box17503_13_gram1402_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1402_run32.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251))).map Grid.toRows)
private def box17503_13_gram1402_run40 : Option (Grid 11) := box17503_13_gram1402_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1402_run40_eq : (box17503_13_gram1402_run32.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251)) = box17503_13_gram1402_run40 := by decide +kernel

private theorem box17503_13_gram1402_run : box17503_13_gram1401_left.bind (run row17503Orientation.signs 48 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a154a143813251a94121a053a891a851a8908487a384a140a1a381a081a25121a0) = box17503_13_gram1402_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a154a143813251a94121a053a891a851a8908487a384a140a1a381a081a25121a0 box17503_13_gram1402_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a154a143813251a94121a053a891a851a8 box17503_13_gram1402_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a1 box17503_13_gram1402_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130 box17503_13_gram1402_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619464536592637292a1a25172513251a941918021306120321072969762 box17503_13_gram1402_run32_eq (box17503_13_gram1402_run40_eq)))))

def box17503_13_gram1402 : Tree 11 := .close 48 0x2176619464536592637292a1a25172513251a941918021306120321072969762905275a192a1a2517251325150212130321032512130321071839543504387a154a143813251a94121a053a891a851a8908487a384a140a1a381a081a25121a0
private theorem box17503_13_gram1402_checked : box17503_13_gram1402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1401_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1402_run (by decide +kernel)

private def box17503_13_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1401_right.bind (run row17503Orientation.signs 8 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a175a154a14381a2517251a94121a053a891a851a8918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1403_run0 : Option (Grid 11) := box17503_13_gram1403_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1403_run0_eq : (box17503_13_gram1401_right.bind (run row17503Orientation.signs 8 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a175a154a14381a2517251a94121a053a891a851a8918484a1a381a081a25121a0)) = box17503_13_gram1403_run0 := by decide +kernel

private def box17503_13_gram1403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1403_run0.bind (run row17503Orientation.signs 8 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a175a154a14381a2517251a94121a053a8))).map Grid.toRows)
private def box17503_13_gram1403_run8 : Option (Grid 11) := box17503_13_gram1403_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1403_run8_eq : (box17503_13_gram1403_run0.bind (run row17503Orientation.signs 8 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a175a154a14381a2517251a94121a053a8)) = box17503_13_gram1403_run8 := by decide +kernel

private def box17503_13_gram1403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1403_run8.bind (run row17503Orientation.signs 8 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a1))).map Grid.toRows)
private def box17503_13_gram1403_run16 : Option (Grid 11) := box17503_13_gram1403_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1403_run16_eq : (box17503_13_gram1403_run8.bind (run row17503Orientation.signs 8 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a1)) = box17503_13_gram1403_run16 := by decide +kernel

private def box17503_13_gram1403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1403_run16.bind (run row17503Orientation.signs 8 0x321032a821a482948254429392a142a121a03210429892768295954392a1))).map Grid.toRows)
private def box17503_13_gram1403_run24 : Option (Grid 11) := box17503_13_gram1403_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1403_run24_eq : (box17503_13_gram1403_run16.bind (run row17503Orientation.signs 8 0x321032a821a482948254429392a142a121a03210429892768295954392a1)) = box17503_13_gram1403_run24 := by decide +kernel

private def box17503_13_gram1403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1403_run24.bind (run row17503Orientation.signs 7 0x321032a821a482948254429392a1))).map Grid.toRows)
private def box17503_13_gram1403_run32 : Option (Grid 11) := box17503_13_gram1403_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1403_run32_eq : (box17503_13_gram1403_run24.bind (run row17503Orientation.signs 7 0x321032a821a482948254429392a1)) = box17503_13_gram1403_run32 := by decide +kernel

private theorem box17503_13_gram1403_run : box17503_13_gram1401_right.bind (run row17503Orientation.signs 39 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a175a154a14381a2517251a94121a053a891a851a8918484a1a381a081a25121a0) = box17503_13_gram1403_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a175a154a14381a2517251a94121a053a891a851a8918484a1a381a081a25121a0 box17503_13_gram1403_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a175a154a14381a2517251a94121a053a8 box17503_13_gram1403_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a1 box17503_13_gram1403_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a821a482948254429392a142a121a03210429892768295954392a1 box17503_13_gram1403_run24_eq (box17503_13_gram1403_run32_eq))))

def box17503_13_gram1403 : Tree 11 := .close 39 0x321032a821a482948254429392a142a121a03210429892768295954392a1a2517251425121a093a8927682a597a175a154a14381a2517251a94121a053a891a851a8918484a1a381a081a25121a0
private theorem box17503_13_gram1403_checked : box17503_13_gram1403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1401_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1403_run (by decide +kernel)

def box17503_13_gram1401 : Tree 11 := .split 7 0xa25121a075a1a25151a891a4a081 8 10 (-95024492582796) box17503_13_gram1402 box17503_13_gram1403
private theorem box17503_13_gram1401_checked : box17503_13_gram1401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1397_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1401_run box17503_13_gram1401_left_eq box17503_13_gram1401_right_eq box17503_13_gram1402_checked box17503_13_gram1403_checked

def box17503_13_gram1397 : Tree 11 := .split 3 0xa083a3818031 1 10 (107402298732381) box17503_13_gram1398 box17503_13_gram1401
private theorem box17503_13_gram1397_checked : box17503_13_gram1397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1396_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1397_run box17503_13_gram1397_left_eq box17503_13_gram1397_right_eq box17503_13_gram1398_checked box17503_13_gram1401_checked

private def box17503_13_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1396_right.bind (run row17503Orientation.signs 8 0x5198954354a193814381745153a891a851a89084904384a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_13_gram1404_run0 : Option (Grid 11) := box17503_13_gram1404_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1404_run0_eq : (box17503_13_gram1396_right.bind (run row17503Orientation.signs 8 0x5198954354a193814381745153a891a851a89084904384a140a1a38193814381a08184318031)) = box17503_13_gram1404_run0 := by decide +kernel

private def box17503_13_gram1404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1404_run0.bind (run row17503Orientation.signs 8 0x5198954354a193814381745153a891a851a890849043))).map Grid.toRows)
private def box17503_13_gram1404_run8 : Option (Grid 11) := box17503_13_gram1404_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1404_run8_eq : (box17503_13_gram1404_run0.bind (run row17503Orientation.signs 8 0x5198954354a193814381745153a891a851a890849043)) = box17503_13_gram1404_run8 := by decide +kernel

private def box17503_13_gram1404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1404_run8.bind (run row17503Orientation.signs 3 0x5198954354a1))).map Grid.toRows)
private def box17503_13_gram1404_run16 : Option (Grid 11) := box17503_13_gram1404_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1404_run16_eq : (box17503_13_gram1404_run8.bind (run row17503Orientation.signs 3 0x5198954354a1)) = box17503_13_gram1404_run16 := by decide +kernel

private theorem box17503_13_gram1404_run : box17503_13_gram1396_right.bind (run row17503Orientation.signs 19 0x5198954354a193814381745153a891a851a89084904384a140a1a38193814381a08184318031) = box17503_13_gram1404_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x5198954354a193814381745153a891a851a89084904384a140a1a38193814381a08184318031 box17503_13_gram1404_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x5198954354a193814381745153a891a851a890849043 box17503_13_gram1404_run8_eq (box17503_13_gram1404_run16_eq))

private def box17503_13_gram1404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1404_run16 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1404_left : Option (Grid 11) := box17503_13_gram1404_leftRows.map Grid.ofRows
private theorem box17503_13_gram1404_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1404_run16 0 0 1 10 (107402298732381) false = box17503_13_gram1404_left := by decide +kernel

private def box17503_13_gram1404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1404_run16 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1404_right : Option (Grid 11) := box17503_13_gram1404_rightRows.map Grid.ofRows
private theorem box17503_13_gram1404_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1404_run16 0 0 1 10 (107402298732381) true = box17503_13_gram1404_right := by decide +kernel

private def box17503_13_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1404_left.bind (run row17503Orientation.signs 8 0xa25121a0a251a041403151a897a174a1))).map Grid.toRows)
private def box17503_13_gram1405_run0 : Option (Grid 11) := box17503_13_gram1405_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1405_run0_eq : (box17503_13_gram1404_left.bind (run row17503Orientation.signs 8 0xa25121a0a251a041403151a897a174a1)) = box17503_13_gram1405_run0 := by decide +kernel

private theorem box17503_13_gram1405_run : box17503_13_gram1404_left.bind (run row17503Orientation.signs 8 0xa25121a0a251a041403151a897a174a1) = box17503_13_gram1405_run0 :=
  box17503_13_gram1405_run0_eq

private def box17503_13_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1405_run0 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1405_left : Option (Grid 11) := box17503_13_gram1405_leftRows.map Grid.ofRows
private theorem box17503_13_gram1405_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1405_run0 0 0 8 10 (-95024492582796) false = box17503_13_gram1405_left := by decide +kernel

private def box17503_13_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1405_run0 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1405_right : Option (Grid 11) := box17503_13_gram1405_rightRows.map Grid.ofRows
private theorem box17503_13_gram1405_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1405_run0 0 0 8 10 (-95024492582796) true = box17503_13_gram1405_right := by decide +kernel

private def box17503_13_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1405_left.bind (run row17503Orientation.signs 8 0x3210217661946453637272513251652121306120321072966592976292a1a25172513251213032103251213032106194325121a064a997a175a154a14351a251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_13_gram1406_run0 : Option (Grid 11) := box17503_13_gram1406_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1406_run0_eq : (box17503_13_gram1405_left.bind (run row17503Orientation.signs 8 0x3210217661946453637272513251652121306120321072966592976292a1a25172513251213032103251213032106194325121a064a997a175a154a14351a251a94121a053a891a851a8a381a081)) = box17503_13_gram1406_run0 := by decide +kernel

private def box17503_13_gram1406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1406_run0.bind (run row17503Orientation.signs 8 0x3210217661946453637272513251652121306120321072966592976292a1a25172513251213032103251213032106194325121a064a997a175a154a14351))).map Grid.toRows)
private def box17503_13_gram1406_run8 : Option (Grid 11) := box17503_13_gram1406_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1406_run8_eq : (box17503_13_gram1406_run0.bind (run row17503Orientation.signs 8 0x3210217661946453637272513251652121306120321072966592976292a1a25172513251213032103251213032106194325121a064a997a175a154a14351)) = box17503_13_gram1406_run8 := by decide +kernel

private def box17503_13_gram1406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1406_run8.bind (run row17503Orientation.signs 8 0x3210217661946453637272513251652121306120321072966592976292a1a2517251325121303210325121303210))).map Grid.toRows)
private def box17503_13_gram1406_run16 : Option (Grid 11) := box17503_13_gram1406_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1406_run16_eq : (box17503_13_gram1406_run8.bind (run row17503Orientation.signs 8 0x3210217661946453637272513251652121306120321072966592976292a1a2517251325121303210325121303210)) = box17503_13_gram1406_run16 := by decide +kernel

private def box17503_13_gram1406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1406_run16.bind (run row17503Orientation.signs 8 0x3210217661946453637272513251652121306120321072966592976292a1))).map Grid.toRows)
private def box17503_13_gram1406_run24 : Option (Grid 11) := box17503_13_gram1406_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1406_run24_eq : (box17503_13_gram1406_run16.bind (run row17503Orientation.signs 8 0x3210217661946453637272513251652121306120321072966592976292a1)) = box17503_13_gram1406_run24 := by decide +kernel

private def box17503_13_gram1406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1406_run24.bind (run row17503Orientation.signs 7 0x3210217661946453637272513251))).map Grid.toRows)
private def box17503_13_gram1406_run32 : Option (Grid 11) := box17503_13_gram1406_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1406_run32_eq : (box17503_13_gram1406_run24.bind (run row17503Orientation.signs 7 0x3210217661946453637272513251)) = box17503_13_gram1406_run32 := by decide +kernel

private theorem box17503_13_gram1406_run : box17503_13_gram1405_left.bind (run row17503Orientation.signs 39 0x3210217661946453637272513251652121306120321072966592976292a1a25172513251213032103251213032106194325121a064a997a175a154a14351a251a94121a053a891a851a8a381a081) = box17503_13_gram1406_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x3210217661946453637272513251652121306120321072966592976292a1a25172513251213032103251213032106194325121a064a997a175a154a14351a251a94121a053a891a851a8a381a081 box17503_13_gram1406_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x3210217661946453637272513251652121306120321072966592976292a1a25172513251213032103251213032106194325121a064a997a175a154a14351 box17503_13_gram1406_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x3210217661946453637272513251652121306120321072966592976292a1a2517251325121303210325121303210 box17503_13_gram1406_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x3210217661946453637272513251652121306120321072966592976292a1 box17503_13_gram1406_run24_eq (box17503_13_gram1406_run32_eq))))

def box17503_13_gram1406 : Tree 11 := .close 39 0x3210217661946453637272513251652121306120321072966592976292a1a25172513251213032103251213032106194325121a064a997a175a154a14351a251a94121a053a891a851a8a381a081
private theorem box17503_13_gram1406_checked : box17503_13_gram1406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1405_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1406_run (by decide +kernel)

private def box17503_13_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1405_right.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210435132512130321064a993a8605275a154a13251a94121a053a891a851a850a8a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1407_run0 : Option (Grid 11) := box17503_13_gram1407_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1407_run0_eq : (box17503_13_gram1405_right.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210435132512130321064a993a8605275a154a13251a94121a053a891a851a850a8a381a081a25121a0)) = box17503_13_gram1407_run0 := by decide +kernel

private def box17503_13_gram1407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1407_run0.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210435132512130321064a993a8605275a154a13251a94121a0))).map Grid.toRows)
private def box17503_13_gram1407_run8 : Option (Grid 11) := box17503_13_gram1407_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1407_run8_eq : (box17503_13_gram1407_run0.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210435132512130321064a993a8605275a154a13251a94121a0)) = box17503_13_gram1407_run8 := by decide +kernel

private def box17503_13_gram1407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1407_run8.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a2513251213032103251213032104351325121303210))).map Grid.toRows)
private def box17503_13_gram1407_run16 : Option (Grid 11) := box17503_13_gram1407_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1407_run16_eq : (box17503_13_gram1407_run8.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a2513251213032103251213032104351325121303210)) = box17503_13_gram1407_run16 := by decide +kernel

private def box17503_13_gram1407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1407_run16.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a25132512130))).map Grid.toRows)
private def box17503_13_gram1407_run24 : Option (Grid 11) := box17503_13_gram1407_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1407_run24_eq : (box17503_13_gram1407_run16.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a25132512130)) = box17503_13_gram1407_run24 := by decide +kernel

private def box17503_13_gram1407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1407_run24.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251))).map Grid.toRows)
private def box17503_13_gram1407_run32 : Option (Grid 11) := box17503_13_gram1407_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1407_run32_eq : (box17503_13_gram1407_run24.bind (run row17503Orientation.signs 8 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251)) = box17503_13_gram1407_run32 := by decide +kernel

private def box17503_13_gram1407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1407_run32.bind (run row17503Orientation.signs 8 0x21766194643242a17251213061203210325442936372))).map Grid.toRows)
private def box17503_13_gram1407_run40 : Option (Grid 11) := box17503_13_gram1407_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1407_run40_eq : (box17503_13_gram1407_run32.bind (run row17503Orientation.signs 8 0x21766194643242a17251213061203210325442936372)) = box17503_13_gram1407_run40 := by decide +kernel

private def box17503_13_gram1407_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1407_run40.bind (run row17503Orientation.signs 3 0x217661946432))).map Grid.toRows)
private def box17503_13_gram1407_run48 : Option (Grid 11) := box17503_13_gram1407_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1407_run48_eq : (box17503_13_gram1407_run40.bind (run row17503Orientation.signs 3 0x217661946432)) = box17503_13_gram1407_run48 := by decide +kernel

private theorem box17503_13_gram1407_run : box17503_13_gram1405_right.bind (run row17503Orientation.signs 51 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210435132512130321064a993a8605275a154a13251a94121a053a891a851a850a8a381a081a25121a0) = box17503_13_gram1407_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210435132512130321064a993a8605275a154a13251a94121a053a891a851a850a8a381a081a25121a0 box17503_13_gram1407_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210435132512130321064a993a8605275a154a13251a94121a0 box17503_13_gram1407_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a2513251213032103251213032104351325121303210 box17503_13_gram1407_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a25132512130 box17503_13_gram1407_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251 box17503_13_gram1407_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194643242a17251213061203210325442936372 box17503_13_gram1407_run40_eq (box17503_13_gram1407_run48_eq))))))

def box17503_13_gram1407 : Tree 11 := .close 51 0x21766194643242a172512130612032103254429363722130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210435132512130321064a993a8605275a154a13251a94121a053a891a851a850a8a381a081a25121a0
private theorem box17503_13_gram1407_checked : box17503_13_gram1407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1405_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1407_run (by decide +kernel)

def box17503_13_gram1405 : Tree 11 := .split 8 0xa25121a0a251a041403151a897a174a1 8 10 (-95024492582796) box17503_13_gram1406 box17503_13_gram1407
private theorem box17503_13_gram1405_checked : box17503_13_gram1405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1404_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1405_run box17503_13_gram1405_left_eq box17503_13_gram1405_right_eq box17503_13_gram1406_checked box17503_13_gram1407_checked

private def box17503_13_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1404_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a054a1a251a0414031519843819081a94195a891a851a891a484a174a140a1a081a941))).map Grid.toRows)
private def box17503_13_gram1408_run0 : Option (Grid 11) := box17503_13_gram1408_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1408_run0_eq : (box17503_13_gram1404_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a054a1a251a0414031519843819081a94195a891a851a891a484a174a140a1a081a941)) = box17503_13_gram1408_run0 := by decide +kernel

private def box17503_13_gram1408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1408_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a054a1a251a0414031519843819081a94195a8))).map Grid.toRows)
private def box17503_13_gram1408_run8 : Option (Grid 11) := box17503_13_gram1408_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1408_run8_eq : (box17503_13_gram1408_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a054a1a251a0414031519843819081a94195a8)) = box17503_13_gram1408_run8 := by decide +kernel

private def box17503_13_gram1408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1408_run8.bind (run row17503Orientation.signs 5 0xa25121a0a25121a054a1))).map Grid.toRows)
private def box17503_13_gram1408_run16 : Option (Grid 11) := box17503_13_gram1408_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1408_run16_eq : (box17503_13_gram1408_run8.bind (run row17503Orientation.signs 5 0xa25121a0a25121a054a1)) = box17503_13_gram1408_run16 := by decide +kernel

private theorem box17503_13_gram1408_run : box17503_13_gram1404_right.bind (run row17503Orientation.signs 21 0xa25121a0a25121a054a1a251a0414031519843819081a94195a891a851a891a484a174a140a1a081a941) = box17503_13_gram1408_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa25121a0a25121a054a1a251a0414031519843819081a94195a891a851a891a484a174a140a1a081a941 box17503_13_gram1408_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a054a1a251a0414031519843819081a94195a8 box17503_13_gram1408_run8_eq (box17503_13_gram1408_run16_eq))

private def box17503_13_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1408_run16 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1408_left : Option (Grid 11) := box17503_13_gram1408_leftRows.map Grid.ofRows
private theorem box17503_13_gram1408_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1408_run16 0 0 8 10 (-95024492582796) false = box17503_13_gram1408_left := by decide +kernel

private def box17503_13_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1408_run16 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1408_right : Option (Grid 11) := box17503_13_gram1408_rightRows.map Grid.ofRows
private theorem box17503_13_gram1408_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1408_run16 0 0 8 10 (-95024492582796) true = box17503_13_gram1408_right := by decide +kernel

private def box17503_13_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1408_left.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a995a875a154a193814351a2514251a94121a0a21053a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1409_run0 : Option (Grid 11) := box17503_13_gram1409_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1409_run0_eq : (box17503_13_gram1408_left.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a995a875a154a193814351a2514251a94121a0a21053a891a851a884a1a381a081)) = box17503_13_gram1409_run0 := by decide +kernel

private def box17503_13_gram1409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1409_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a995a875a154a193814351a2514251a941))).map Grid.toRows)
private def box17503_13_gram1409_run8 : Option (Grid 11) := box17503_13_gram1409_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1409_run8_eq : (box17503_13_gram1409_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a995a875a154a193814351a2514251a941)) = box17503_13_gram1409_run8 := by decide +kernel

private def box17503_13_gram1409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1409_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a9))).map Grid.toRows)
private def box17503_13_gram1409_run16 : Option (Grid 11) := box17503_13_gram1409_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1409_run16_eq : (box17503_13_gram1409_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a9)) = box17503_13_gram1409_run16 := by decide +kernel

private def box17503_13_gram1409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1409_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a58295619442535043))).map Grid.toRows)
private def box17503_13_gram1409_run24 : Option (Grid 11) := box17503_13_gram1409_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1409_run24_eq : (box17503_13_gram1409_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a58295619442535043)) = box17503_13_gram1409_run24 := by decide +kernel

private def box17503_13_gram1409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1409_run24.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a2859243824360524280))).map Grid.toRows)
private def box17503_13_gram1409_run32 : Option (Grid 11) := box17503_13_gram1409_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1409_run32_eq : (box17503_13_gram1409_run24.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a2859243824360524280)) = box17503_13_gram1409_run32 := by decide +kernel

private def box17503_13_gram1409_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1409_run32.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251))).map Grid.toRows)
private def box17503_13_gram1409_run40 : Option (Grid 11) := box17503_13_gram1409_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1409_run40_eq : (box17503_13_gram1409_run32.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251)) = box17503_13_gram1409_run40 := by decide +kernel

private def box17503_13_gram1409_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1409_run40.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a271))).map Grid.toRows)
private def box17503_13_gram1409_run48 : Option (Grid 11) := box17503_13_gram1409_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1409_run48_eq : (box17503_13_gram1409_run40.bind (run row17503Orientation.signs 8 0x9642643292a142a143214280328082302130321082a932a84276a285a271)) = box17503_13_gram1409_run48 := by decide +kernel

private def box17503_13_gram1409_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1409_run48.bind (run row17503Orientation.signs 7 0x9642643292a142a1432142803280))).map Grid.toRows)
private def box17503_13_gram1409_run56 : Option (Grid 11) := box17503_13_gram1409_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1409_run56_eq : (box17503_13_gram1409_run48.bind (run row17503Orientation.signs 7 0x9642643292a142a1432142803280)) = box17503_13_gram1409_run56 := by decide +kernel

private theorem box17503_13_gram1409_run : box17503_13_gram1408_left.bind (run row17503Orientation.signs 63 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a995a875a154a193814351a2514251a94121a0a21053a891a851a884a1a381a081) = box17503_13_gram1409_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a995a875a154a193814351a2514251a94121a0a21053a891a851a884a1a381a081 box17503_13_gram1409_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a995a875a154a193814351a2514251a941 box17503_13_gram1409_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a9 box17503_13_gram1409_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a58295619442535043 box17503_13_gram1409_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a2859243824360524280 box17503_13_gram1409_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251 box17503_13_gram1409_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x9642643292a142a143214280328082302130321082a932a84276a285a271 box17503_13_gram1409_run48_eq (box17503_13_gram1409_run56_eq)))))))

def box17503_13_gram1409 : Tree 11 := .close 63 0x9642643292a142a143214280328082302130321082a932a84276a285a27172617251a34182312130612032103251213032a87296a285924382436052428032106598429682a5829561944253504392a142a14351a251403121a0321064a995a875a154a193814351a2514251a94121a0a21053a891a851a884a1a381a081
private theorem box17503_13_gram1409_checked : box17503_13_gram1409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1408_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1409_run (by decide +kernel)

private def box17503_13_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1408_right.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a893a8829575a154a192a14351a251a94121a095a853a891a851a8a381a25121a0))).map Grid.toRows)
private def box17503_13_gram1410_run0 : Option (Grid 11) := box17503_13_gram1410_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run0_eq : (box17503_13_gram1408_right.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a893a8829575a154a192a14351a251a94121a095a853a891a851a8a381a25121a0)) = box17503_13_gram1410_run0 := by decide +kernel

private def box17503_13_gram1410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run0.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a893a8829575a154a192a14351a251a941))).map Grid.toRows)
private def box17503_13_gram1410_run8 : Option (Grid 11) := box17503_13_gram1410_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run8_eq : (box17503_13_gram1410_run0.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a893a8829575a154a192a14351a251a941)) = box17503_13_gram1410_run8 := by decide +kernel

private def box17503_13_gram1410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run8.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a8))).map Grid.toRows)
private def box17503_13_gram1410_run16 : Option (Grid 11) := box17503_13_gram1410_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run16_eq : (box17503_13_gram1410_run8.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a8)) = box17503_13_gram1410_run16 := by decide +kernel

private def box17503_13_gram1410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run16.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a285))).map Grid.toRows)
private def box17503_13_gram1410_run24 : Option (Grid 11) := box17503_13_gram1410_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run24_eq : (box17503_13_gram1410_run16.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a285)) = box17503_13_gram1410_run24 := by decide +kernel

private def box17503_13_gram1410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run24.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a251))).map Grid.toRows)
private def box17503_13_gram1410_run32 : Option (Grid 11) := box17503_13_gram1410_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run32_eq : (box17503_13_gram1410_run24.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a251)) = box17503_13_gram1410_run32 := by decide +kernel

private def box17503_13_gram1410_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run32.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a251725142513251))).map Grid.toRows)
private def box17503_13_gram1410_run40 : Option (Grid 11) := box17503_13_gram1410_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run40_eq : (box17503_13_gram1410_run32.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a251725142513251)) = box17503_13_gram1410_run40 := by decide +kernel

private def box17503_13_gram1410_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run40.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a285))).map Grid.toRows)
private def box17503_13_gram1410_run48 : Option (Grid 11) := box17503_13_gram1410_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run48_eq : (box17503_13_gram1410_run40.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a285)) = box17503_13_gram1410_run48 := by decide +kernel

private def box17503_13_gram1410_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run48.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a321))).map Grid.toRows)
private def box17503_13_gram1410_run56 : Option (Grid 11) := box17503_13_gram1410_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run56_eq : (box17503_13_gram1410_run48.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a321)) = box17503_13_gram1410_run56 := by decide +kernel

private def box17503_13_gram1410_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run56.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a1))).map Grid.toRows)
private def box17503_13_gram1410_run64 : Option (Grid 11) := box17503_13_gram1410_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run64_eq : (box17503_13_gram1410_run56.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a1)) = box17503_13_gram1410_run64 := by decide +kernel

private def box17503_13_gram1410_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run64.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a8))).map Grid.toRows)
private def box17503_13_gram1410_run72 : Option (Grid 11) := box17503_13_gram1410_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run72_eq : (box17503_13_gram1410_run64.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a8)) = box17503_13_gram1410_run72 := by decide +kernel

private def box17503_13_gram1410_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run72.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a132816571))).map Grid.toRows)
private def box17503_13_gram1410_run80 : Option (Grid 11) := box17503_13_gram1410_run80Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run80_eq : (box17503_13_gram1410_run72.bind (run row17503Orientation.signs 8 0x21646154426364726372617274626452634272a142a132816571)) = box17503_13_gram1410_run80 := by decide +kernel

private def box17503_13_gram1410_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1410_run80.bind (run row17503Orientation.signs 5 0x21646154426364726372))).map Grid.toRows)
private def box17503_13_gram1410_run88 : Option (Grid 11) := box17503_13_gram1410_run88Rows.map Grid.ofRows
private theorem box17503_13_gram1410_run88_eq : (box17503_13_gram1410_run80.bind (run row17503Orientation.signs 5 0x21646154426364726372)) = box17503_13_gram1410_run88 := by decide +kernel

private theorem box17503_13_gram1410_run : box17503_13_gram1408_right.bind (run row17503Orientation.signs 93 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a893a8829575a154a192a14351a251a94121a095a853a891a851a8a381a25121a0) = box17503_13_gram1410_run88 :=
  run_from_eq row17503Orientation.signs 8 85 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a893a8829575a154a192a14351a251a94121a095a853a891a851a8a381a25121a0 box17503_13_gram1410_run0_eq (run_from_eq row17503Orientation.signs 8 77 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a893a8829575a154a192a14351a251a941 box17503_13_gram1410_run8_eq (run_from_eq row17503Orientation.signs 8 69 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a8 box17503_13_gram1410_run16_eq (run_from_eq row17503Orientation.signs 8 61 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a285 box17503_13_gram1410_run24_eq (run_from_eq row17503Orientation.signs 8 53 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a251 box17503_13_gram1410_run32_eq (run_from_eq row17503Orientation.signs 8 45 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a251725142513251 box17503_13_gram1410_run40_eq (run_from_eq row17503Orientation.signs 8 37 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a285 box17503_13_gram1410_run48_eq (run_from_eq row17503Orientation.signs 8 29 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a321 box17503_13_gram1410_run56_eq (run_from_eq row17503Orientation.signs 8 21 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a1 box17503_13_gram1410_run64_eq (run_from_eq row17503Orientation.signs 8 13 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a8 box17503_13_gram1410_run72_eq (run_from_eq row17503Orientation.signs 8 5 0x21646154426364726372617274626452634272a142a132816571 box17503_13_gram1410_run80_eq (box17503_13_gram1410_run88_eq)))))))))))

def box17503_13_gram1410 : Tree 11 := .close 93 0x21646154426364726372617274626452634272a142a1328165717261a241652121306120321082a932a84276a285829461944293605292a142a16451a25172513251a94182316521a3219180213061203210509872964276a28565929762905292a1a25172514251325182315021213032107296605292a1a25132512130321050433251403121a0a28561944351a251a041403121a064a995a893a8829575a154a192a14351a251a94121a095a853a891a851a8a381a25121a0
private theorem box17503_13_gram1410_checked : box17503_13_gram1410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1408_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1410_run (by decide +kernel)

def box17503_13_gram1408 : Tree 11 := .split 21 0xa25121a0a25121a054a1a251a0414031519843819081a94195a891a851a891a484a174a140a1a081a941 8 10 (-95024492582796) box17503_13_gram1409 box17503_13_gram1410
private theorem box17503_13_gram1408_checked : box17503_13_gram1408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1404_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1408_run box17503_13_gram1408_left_eq box17503_13_gram1408_right_eq box17503_13_gram1409_checked box17503_13_gram1410_checked

def box17503_13_gram1404 : Tree 11 := .split 19 0x5198954354a193814381745153a891a851a89084904384a140a1a38193814381a08184318031 1 10 (107402298732381) box17503_13_gram1405 box17503_13_gram1408
private theorem box17503_13_gram1404_checked : box17503_13_gram1404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1396_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1404_run box17503_13_gram1404_left_eq box17503_13_gram1404_right_eq box17503_13_gram1405_checked box17503_13_gram1408_checked

def box17503_13_gram1396 : Tree 11 := .split 13 0x90a1a041403175a154a14381a941903175a891a851a884a1a081 1 8 (188213684013902) box17503_13_gram1397 box17503_13_gram1404
theorem box17503_13_gram1396_checked : box17503_13_gram1396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1395_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1396_run box17503_13_gram1396_left_eq box17503_13_gram1396_right_eq box17503_13_gram1397_checked box17503_13_gram1404_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
