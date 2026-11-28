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
private def box17503_11_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram760_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_11_gram761_run0 : Option (Grid 11) := box17503_11_gram761_run0Rows.map Grid.ofRows
private theorem box17503_11_gram761_run0_eq : (box17503_11_gram760_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_11_gram761_run0 := by decide +kernel

private theorem box17503_11_gram761_run : box17503_11_gram760_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_11_gram761_run0 :=
  box17503_11_gram761_run0_eq

private def box17503_11_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram761_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram761_left : Option (Grid 11) := box17503_11_gram761_leftRows.map Grid.ofRows
private theorem box17503_11_gram761_left_eq : splitChild? row17503Orientation.signs box17503_11_gram761_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram761_left := by decide +kernel

private def box17503_11_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram761_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram761_right : Option (Grid 11) := box17503_11_gram761_rightRows.map Grid.ofRows
private theorem box17503_11_gram761_right_eq : splitChild? row17503Orientation.signs box17503_11_gram761_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram761_right := by decide +kernel

private def box17503_11_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram761_left.bind (run row17503Orientation.signs 6 0x90a1903195a891a8a981a081))).map Grid.toRows)
private def box17503_11_gram762_run0 : Option (Grid 11) := box17503_11_gram762_run0Rows.map Grid.ofRows
private theorem box17503_11_gram762_run0_eq : (box17503_11_gram761_left.bind (run row17503Orientation.signs 6 0x90a1903195a891a8a981a081)) = box17503_11_gram762_run0 := by decide +kernel

private theorem box17503_11_gram762_run : box17503_11_gram761_left.bind (run row17503Orientation.signs 6 0x90a1903195a891a8a981a081) = box17503_11_gram762_run0 :=
  box17503_11_gram762_run0_eq

private def box17503_11_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram762_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram762_left : Option (Grid 11) := box17503_11_gram762_leftRows.map Grid.ofRows
private theorem box17503_11_gram762_left_eq : splitChild? row17503Orientation.signs box17503_11_gram762_run0 0 0 1 8 (126722505192529) false = box17503_11_gram762_left := by decide +kernel

private def box17503_11_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram762_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram762_right : Option (Grid 11) := box17503_11_gram762_rightRows.map Grid.ofRows
private theorem box17503_11_gram762_right_eq : splitChild? row17503Orientation.signs box17503_11_gram762_run0 0 0 1 8 (126722505192529) true = box17503_11_gram762_right := by decide +kernel

private def box17503_11_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram762_left.bind (run row17503Orientation.signs 7 0xa09864a9a980a081908140818031))).map Grid.toRows)
private def box17503_11_gram763_run0 : Option (Grid 11) := box17503_11_gram763_run0Rows.map Grid.ofRows
private theorem box17503_11_gram763_run0_eq : (box17503_11_gram762_left.bind (run row17503Orientation.signs 7 0xa09864a9a980a081908140818031)) = box17503_11_gram763_run0 := by decide +kernel

private theorem box17503_11_gram763_run : box17503_11_gram762_left.bind (run row17503Orientation.signs 7 0xa09864a9a980a081908140818031) = box17503_11_gram763_run0 :=
  box17503_11_gram763_run0_eq

private def box17503_11_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram763_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram763_left : Option (Grid 11) := box17503_11_gram763_leftRows.map Grid.ofRows
private theorem box17503_11_gram763_left_eq : splitChild? row17503Orientation.signs box17503_11_gram763_run0 0 0 1 10 (112041907122222) false = box17503_11_gram763_left := by decide +kernel

private def box17503_11_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram763_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram763_right : Option (Grid 11) := box17503_11_gram763_rightRows.map Grid.ofRows
private theorem box17503_11_gram763_right_eq : splitChild? row17503Orientation.signs box17503_11_gram763_run0 0 0 1 10 (112041907122222) true = box17503_11_gram763_right := by decide +kernel

private def box17503_11_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram763_left.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a285824392a142818671a271218082404210321072964296619492a1218064a961a997a1438121a0a980718387a184a1a041))).map Grid.toRows)
private def box17503_11_gram764_run0 : Option (Grid 11) := box17503_11_gram764_run0Rows.map Grid.ofRows
private theorem box17503_11_gram764_run0_eq : (box17503_11_gram763_left.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a285824392a142818671a271218082404210321072964296619492a1218064a961a997a1438121a0a980718387a184a1a041)) = box17503_11_gram764_run0 := by decide +kernel

private def box17503_11_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram764_run0.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a285824392a142818671a271218082404210321072964296619492a1218064a961a9))).map Grid.toRows)
private def box17503_11_gram764_run8 : Option (Grid 11) := box17503_11_gram764_run8Rows.map Grid.ofRows
private theorem box17503_11_gram764_run8_eq : (box17503_11_gram764_run0.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a285824392a142818671a271218082404210321072964296619492a1218064a961a9)) = box17503_11_gram764_run8 := by decide +kernel

private def box17503_11_gram764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram764_run8.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a285824392a142818671a271218082404210))).map Grid.toRows)
private def box17503_11_gram764_run16 : Option (Grid 11) := box17503_11_gram764_run16Rows.map Grid.ofRows
private theorem box17503_11_gram764_run16_eq : (box17503_11_gram764_run8.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a285824392a142818671a271218082404210)) = box17503_11_gram764_run16 := by decide +kernel

private def box17503_11_gram764_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram764_run16.bind (run row17503Orientation.signs 6 0x21a721877296928682a5a285))).map Grid.toRows)
private def box17503_11_gram764_run24 : Option (Grid 11) := box17503_11_gram764_run24Rows.map Grid.ofRows
private theorem box17503_11_gram764_run24_eq : (box17503_11_gram764_run16.bind (run row17503Orientation.signs 6 0x21a721877296928682a5a285)) = box17503_11_gram764_run24 := by decide +kernel

private theorem box17503_11_gram764_run : box17503_11_gram763_left.bind (run row17503Orientation.signs 30 0x21a721877296928682a5a285824392a142818671a271218082404210321072964296619492a1218064a961a997a1438121a0a980718387a184a1a041) = box17503_11_gram764_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a721877296928682a5a285824392a142818671a271218082404210321072964296619492a1218064a961a997a1438121a0a980718387a184a1a041 box17503_11_gram764_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a721877296928682a5a285824392a142818671a271218082404210321072964296619492a1218064a961a9 box17503_11_gram764_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a721877296928682a5a285824392a142818671a271218082404210 box17503_11_gram764_run16_eq (box17503_11_gram764_run24_eq)))

def box17503_11_gram764 : Tree 11 := .close 30 0x21a721877296928682a5a285824392a142818671a271218082404210321072964296619492a1218064a961a997a1438121a0a980718387a184a1a041
private theorem box17503_11_gram764_checked : box17503_11_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram763_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram764_run (by decide +kernel)

private def box17503_11_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram763_right.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a28592a18671a27182717261218061a97296619497a192a121a091a891a4718387a1a081))).map Grid.toRows)
private def box17503_11_gram765_run0 : Option (Grid 11) := box17503_11_gram765_run0Rows.map Grid.ofRows
private theorem box17503_11_gram765_run0_eq : (box17503_11_gram763_right.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a28592a18671a27182717261218061a97296619497a192a121a091a891a4718387a1a081)) = box17503_11_gram765_run0 := by decide +kernel

private def box17503_11_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram765_run0.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a28592a18671a27182717261218061a972966194))).map Grid.toRows)
private def box17503_11_gram765_run8 : Option (Grid 11) := box17503_11_gram765_run8Rows.map Grid.ofRows
private theorem box17503_11_gram765_run8_eq : (box17503_11_gram765_run0.bind (run row17503Orientation.signs 8 0x21a721877296928682a5a28592a18671a27182717261218061a972966194)) = box17503_11_gram765_run8 := by decide +kernel

private def box17503_11_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram765_run8.bind (run row17503Orientation.signs 7 0x21a721877296928682a5a28592a1))).map Grid.toRows)
private def box17503_11_gram765_run16 : Option (Grid 11) := box17503_11_gram765_run16Rows.map Grid.ofRows
private theorem box17503_11_gram765_run16_eq : (box17503_11_gram765_run8.bind (run row17503Orientation.signs 7 0x21a721877296928682a5a28592a1)) = box17503_11_gram765_run16 := by decide +kernel

private theorem box17503_11_gram765_run : box17503_11_gram763_right.bind (run row17503Orientation.signs 23 0x21a721877296928682a5a28592a18671a27182717261218061a97296619497a192a121a091a891a4718387a1a081) = box17503_11_gram765_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a721877296928682a5a28592a18671a27182717261218061a97296619497a192a121a091a891a4718387a1a081 box17503_11_gram765_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a721877296928682a5a28592a18671a27182717261218061a972966194 box17503_11_gram765_run8_eq (box17503_11_gram765_run16_eq))

def box17503_11_gram765 : Tree 11 := .close 23 0x21a721877296928682a5a28592a18671a27182717261218061a97296619497a192a121a091a891a4718387a1a081
private theorem box17503_11_gram765_checked : box17503_11_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram763_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram765_run (by decide +kernel)

def box17503_11_gram763 : Tree 11 := .split 7 0xa09864a9a980a081908140818031 1 10 (112041907122222) box17503_11_gram764 box17503_11_gram765
private theorem box17503_11_gram763_checked : box17503_11_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram762_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram763_run box17503_11_gram763_left_eq box17503_11_gram763_right_eq box17503_11_gram764_checked box17503_11_gram765_checked

private def box17503_11_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram762_right.bind (run row17503Orientation.signs 8 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a3985198a098a19495a39381a371a94153a891a8a398718387a19381a08190818031))).map Grid.toRows)
private def box17503_11_gram766_run0 : Option (Grid 11) := box17503_11_gram766_run0Rows.map Grid.ofRows
private theorem box17503_11_gram766_run0_eq : (box17503_11_gram762_right.bind (run row17503Orientation.signs 8 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a3985198a098a19495a39381a371a94153a891a8a398718387a19381a08190818031)) = box17503_11_gram766_run0 := by decide +kernel

private def box17503_11_gram766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram766_run0.bind (run row17503Orientation.signs 8 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a3985198a098a19495a39381a371a94153a8))).map Grid.toRows)
private def box17503_11_gram766_run8 : Option (Grid 11) := box17503_11_gram766_run8Rows.map Grid.ofRows
private theorem box17503_11_gram766_run8_eq : (box17503_11_gram766_run0.bind (run row17503Orientation.signs 8 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a3985198a098a19495a39381a371a94153a8)) = box17503_11_gram766_run8 := by decide +kernel

private def box17503_11_gram766_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram766_run8.bind (run row17503Orientation.signs 8 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a398))).map Grid.toRows)
private def box17503_11_gram766_run16 : Option (Grid 11) := box17503_11_gram766_run16Rows.map Grid.ofRows
private theorem box17503_11_gram766_run16_eq : (box17503_11_gram766_run8.bind (run row17503Orientation.signs 8 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a398)) = box17503_11_gram766_run16 := by decide +kernel

private def box17503_11_gram766_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram766_run16.bind (run row17503Orientation.signs 8 0x507270625062605275a160a1a67165717261725121805198a09850986194))).map Grid.toRows)
private def box17503_11_gram766_run24 : Option (Grid 11) := box17503_11_gram766_run24Rows.map Grid.ofRows
private theorem box17503_11_gram766_run24_eq : (box17503_11_gram766_run16.bind (run row17503Orientation.signs 8 0x507270625062605275a160a1a67165717261725121805198a09850986194)) = box17503_11_gram766_run24 := by decide +kernel

private def box17503_11_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram766_run24.bind (run row17503Orientation.signs 7 0x507270625062605275a160a1a671))).map Grid.toRows)
private def box17503_11_gram766_run32 : Option (Grid 11) := box17503_11_gram766_run32Rows.map Grid.ofRows
private theorem box17503_11_gram766_run32_eq : (box17503_11_gram766_run24.bind (run row17503Orientation.signs 7 0x507270625062605275a160a1a671)) = box17503_11_gram766_run32 := by decide +kernel

private theorem box17503_11_gram766_run : box17503_11_gram762_right.bind (run row17503Orientation.signs 39 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a3985198a098a19495a39381a371a94153a891a8a398718387a19381a08190818031) = box17503_11_gram766_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a3985198a098a19495a39381a371a94153a891a8a398718387a19381a08190818031 box17503_11_gram766_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a3985198a098a19495a39381a371a94153a8 box17503_11_gram766_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a398 box17503_11_gram766_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x507270625062605275a160a1a67165717261725121805198a09850986194 box17503_11_gram766_run24_eq (box17503_11_gram766_run32_eq))))

def box17503_11_gram766 : Tree 11 := .close 39 0x507270625062605275a160a1a67165717261725121805198a0985098619495a375a1a941903121a064a961a9a3985198a098a19495a39381a371a94153a891a8a398718387a19381a08190818031
private theorem box17503_11_gram766_checked : box17503_11_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram762_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram766_run (by decide +kernel)

def box17503_11_gram762 : Tree 11 := .split 6 0x90a1903195a891a8a981a081 1 8 (126722505192529) box17503_11_gram763 box17503_11_gram766
private theorem box17503_11_gram762_checked : box17503_11_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram761_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram762_run box17503_11_gram762_left_eq box17503_11_gram762_right_eq box17503_11_gram763_checked box17503_11_gram766_checked

private def box17503_11_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram761_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_11_gram767_run0 : Option (Grid 11) := box17503_11_gram767_run0Rows.map Grid.ofRows
private theorem box17503_11_gram767_run0_eq : (box17503_11_gram761_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_11_gram767_run0 := by decide +kernel

private theorem box17503_11_gram767_run : box17503_11_gram761_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_11_gram767_run0 :=
  box17503_11_gram767_run0_eq

private def box17503_11_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram767_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram767_left : Option (Grid 11) := box17503_11_gram767_leftRows.map Grid.ofRows
private theorem box17503_11_gram767_left_eq : splitChild? row17503Orientation.signs box17503_11_gram767_run0 0 0 1 8 (126722505192529) false = box17503_11_gram767_left := by decide +kernel

private def box17503_11_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram767_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram767_right : Option (Grid 11) := box17503_11_gram767_rightRows.map Grid.ofRows
private theorem box17503_11_gram767_right_eq : splitChild? row17503Orientation.signs box17503_11_gram767_run0 0 0 1 8 (126722505192529) true = box17503_11_gram767_right := by decide +kernel

private def box17503_11_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram767_left.bind (run row17503Orientation.signs 5 0xa0419041a08140818031))).map Grid.toRows)
private def box17503_11_gram768_run0 : Option (Grid 11) := box17503_11_gram768_run0Rows.map Grid.ofRows
private theorem box17503_11_gram768_run0_eq : (box17503_11_gram767_left.bind (run row17503Orientation.signs 5 0xa0419041a08140818031)) = box17503_11_gram768_run0 := by decide +kernel

private theorem box17503_11_gram768_run : box17503_11_gram767_left.bind (run row17503Orientation.signs 5 0xa0419041a08140818031) = box17503_11_gram768_run0 :=
  box17503_11_gram768_run0_eq

private def box17503_11_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram768_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram768_left : Option (Grid 11) := box17503_11_gram768_leftRows.map Grid.ofRows
private theorem box17503_11_gram768_left_eq : splitChild? row17503Orientation.signs box17503_11_gram768_run0 0 0 1 10 (112041907122222) false = box17503_11_gram768_left := by decide +kernel

private def box17503_11_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram768_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram768_right : Option (Grid 11) := box17503_11_gram768_rightRows.map Grid.ofRows
private theorem box17503_11_gram768_right_eq : splitChild? row17503Orientation.signs box17503_11_gram768_run0 0 0 1 10 (112041907122222) true = box17503_11_gram768_right := by decide +kernel

private def box17503_11_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram768_left.bind (run row17503Orientation.signs 4 0xa38590a1a981a041))).map Grid.toRows)
private def box17503_11_gram769_run0 : Option (Grid 11) := box17503_11_gram769_run0Rows.map Grid.ofRows
private theorem box17503_11_gram769_run0_eq : (box17503_11_gram768_left.bind (run row17503Orientation.signs 4 0xa38590a1a981a041)) = box17503_11_gram769_run0 := by decide +kernel

private theorem box17503_11_gram769_run : box17503_11_gram768_left.bind (run row17503Orientation.signs 4 0xa38590a1a981a041) = box17503_11_gram769_run0 :=
  box17503_11_gram769_run0_eq

private def box17503_11_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram769_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram769_left : Option (Grid 11) := box17503_11_gram769_leftRows.map Grid.ofRows
private theorem box17503_11_gram769_left_eq : splitChild? row17503Orientation.signs box17503_11_gram769_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram769_left := by decide +kernel

private def box17503_11_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram769_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram769_right : Option (Grid 11) := box17503_11_gram769_rightRows.map Grid.ofRows
private theorem box17503_11_gram769_right_eq : splitChild? row17503Orientation.signs box17503_11_gram769_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram769_right := by decide +kernel

private def box17503_11_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram769_left.bind (run row17503Orientation.signs 6 0x53a8a38553a8a38553a891a8))).map Grid.toRows)
private def box17503_11_gram770_run0 : Option (Grid 11) := box17503_11_gram770_run0Rows.map Grid.ofRows
private theorem box17503_11_gram770_run0_eq : (box17503_11_gram769_left.bind (run row17503Orientation.signs 6 0x53a8a38553a8a38553a891a8)) = box17503_11_gram770_run0 := by decide +kernel

private theorem box17503_11_gram770_run : box17503_11_gram769_left.bind (run row17503Orientation.signs 6 0x53a8a38553a8a38553a891a8) = box17503_11_gram770_run0 :=
  box17503_11_gram770_run0_eq

private def box17503_11_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram770_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram770_left : Option (Grid 11) := box17503_11_gram770_leftRows.map Grid.ofRows
private theorem box17503_11_gram770_left_eq : splitChild? row17503Orientation.signs box17503_11_gram770_run0 0 0 1 8 (114613570270901) false = box17503_11_gram770_left := by decide +kernel

private def box17503_11_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram770_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram770_right : Option (Grid 11) := box17503_11_gram770_rightRows.map Grid.ofRows
private theorem box17503_11_gram770_right_eq : splitChild? row17503Orientation.signs box17503_11_gram770_run0 0 0 1 8 (114613570270901) true = box17503_11_gram770_right := by decide +kernel

private def box17503_11_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram770_left.bind (run row17503Orientation.signs 8 0x21766194718391a2615272a1872164802180729682a5a2858692605292a197814081a25182a0a980218051a850a8518387a1a08190818031))).map Grid.toRows)
private def box17503_11_gram771_run0 : Option (Grid 11) := box17503_11_gram771_run0Rows.map Grid.ofRows
private theorem box17503_11_gram771_run0_eq : (box17503_11_gram770_left.bind (run row17503Orientation.signs 8 0x21766194718391a2615272a1872164802180729682a5a2858692605292a197814081a25182a0a980218051a850a8518387a1a08190818031)) = box17503_11_gram771_run0 := by decide +kernel

private def box17503_11_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram771_run0.bind (run row17503Orientation.signs 8 0x21766194718391a2615272a1872164802180729682a5a2858692605292a197814081a25182a0a980))).map Grid.toRows)
private def box17503_11_gram771_run8 : Option (Grid 11) := box17503_11_gram771_run8Rows.map Grid.ofRows
private theorem box17503_11_gram771_run8_eq : (box17503_11_gram771_run0.bind (run row17503Orientation.signs 8 0x21766194718391a2615272a1872164802180729682a5a2858692605292a197814081a25182a0a980)) = box17503_11_gram771_run8 := by decide +kernel

private def box17503_11_gram771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram771_run8.bind (run row17503Orientation.signs 8 0x21766194718391a2615272a1872164802180729682a5a285))).map Grid.toRows)
private def box17503_11_gram771_run16 : Option (Grid 11) := box17503_11_gram771_run16Rows.map Grid.ofRows
private theorem box17503_11_gram771_run16_eq : (box17503_11_gram771_run8.bind (run row17503Orientation.signs 8 0x21766194718391a2615272a1872164802180729682a5a285)) = box17503_11_gram771_run16 := by decide +kernel

private def box17503_11_gram771_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram771_run16.bind (run row17503Orientation.signs 4 0x21766194718391a2))).map Grid.toRows)
private def box17503_11_gram771_run24 : Option (Grid 11) := box17503_11_gram771_run24Rows.map Grid.ofRows
private theorem box17503_11_gram771_run24_eq : (box17503_11_gram771_run16.bind (run row17503Orientation.signs 4 0x21766194718391a2)) = box17503_11_gram771_run24 := by decide +kernel

private theorem box17503_11_gram771_run : box17503_11_gram770_left.bind (run row17503Orientation.signs 28 0x21766194718391a2615272a1872164802180729682a5a2858692605292a197814081a25182a0a980218051a850a8518387a1a08190818031) = box17503_11_gram771_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21766194718391a2615272a1872164802180729682a5a2858692605292a197814081a25182a0a980218051a850a8518387a1a08190818031 box17503_11_gram771_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21766194718391a2615272a1872164802180729682a5a2858692605292a197814081a25182a0a980 box17503_11_gram771_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21766194718391a2615272a1872164802180729682a5a285 box17503_11_gram771_run16_eq (box17503_11_gram771_run24_eq)))

def box17503_11_gram771 : Tree 11 := .close 28 0x21766194718391a2615272a1872164802180729682a5a2858692605292a197814081a25182a0a980218051a850a8518387a1a08190818031
private theorem box17503_11_gram771_checked : box17503_11_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram770_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram771_run (by decide +kernel)

private def box17503_11_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram770_right.bind (run row17503Orientation.signs 8 0xa9212180824084204296927682a592a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a1a381a081908140818031))).map Grid.toRows)
private def box17503_11_gram772_run0 : Option (Grid 11) := box17503_11_gram772_run0Rows.map Grid.ofRows
private theorem box17503_11_gram772_run0_eq : (box17503_11_gram770_right.bind (run row17503Orientation.signs 8 0xa9212180824084204296927682a592a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a1a381a081908140818031)) = box17503_11_gram772_run0 := by decide +kernel

private def box17503_11_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram772_run0.bind (run row17503Orientation.signs 8 0xa9212180824084204296927682a592a172a1a2514280218064a951a8518397a142a021a0a98053a8))).map Grid.toRows)
private def box17503_11_gram772_run8 : Option (Grid 11) := box17503_11_gram772_run8Rows.map Grid.ofRows
private theorem box17503_11_gram772_run8_eq : (box17503_11_gram772_run0.bind (run row17503Orientation.signs 8 0xa9212180824084204296927682a592a172a1a2514280218064a951a8518397a142a021a0a98053a8)) = box17503_11_gram772_run8 := by decide +kernel

private def box17503_11_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram772_run8.bind (run row17503Orientation.signs 8 0xa9212180824084204296927682a592a172a1a25142802180))).map Grid.toRows)
private def box17503_11_gram772_run16 : Option (Grid 11) := box17503_11_gram772_run16Rows.map Grid.ofRows
private theorem box17503_11_gram772_run16_eq : (box17503_11_gram772_run8.bind (run row17503Orientation.signs 8 0xa9212180824084204296927682a592a172a1a25142802180)) = box17503_11_gram772_run16 := by decide +kernel

private def box17503_11_gram772_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram772_run16.bind (run row17503Orientation.signs 4 0xa921218082408420))).map Grid.toRows)
private def box17503_11_gram772_run24 : Option (Grid 11) := box17503_11_gram772_run24Rows.map Grid.ofRows
private theorem box17503_11_gram772_run24_eq : (box17503_11_gram772_run16.bind (run row17503Orientation.signs 4 0xa921218082408420)) = box17503_11_gram772_run24 := by decide +kernel

private theorem box17503_11_gram772_run : box17503_11_gram770_right.bind (run row17503Orientation.signs 28 0xa9212180824084204296927682a592a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a1a381a081908140818031) = box17503_11_gram772_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa9212180824084204296927682a592a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a1a381a081908140818031 box17503_11_gram772_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa9212180824084204296927682a592a172a1a2514280218064a951a8518397a142a021a0a98053a8 box17503_11_gram772_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa9212180824084204296927682a592a172a1a25142802180 box17503_11_gram772_run16_eq (box17503_11_gram772_run24_eq)))

def box17503_11_gram772 : Tree 11 := .close 28 0xa9212180824084204296927682a592a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a1a381a081908140818031
private theorem box17503_11_gram772_checked : box17503_11_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram770_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram772_run (by decide +kernel)

def box17503_11_gram770 : Tree 11 := .split 6 0x53a8a38553a8a38553a891a8 1 8 (114613570270901) box17503_11_gram771 box17503_11_gram772
private theorem box17503_11_gram770_checked : box17503_11_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram769_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram770_run box17503_11_gram770_left_eq box17503_11_gram770_right_eq box17503_11_gram771_checked box17503_11_gram772_checked

private def box17503_11_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram769_right.bind (run row17503Orientation.signs 4 0x51a8518353a8a381))).map Grid.toRows)
private def box17503_11_gram773_run0 : Option (Grid 11) := box17503_11_gram773_run0Rows.map Grid.ofRows
private theorem box17503_11_gram773_run0_eq : (box17503_11_gram769_right.bind (run row17503Orientation.signs 4 0x51a8518353a8a381)) = box17503_11_gram773_run0 := by decide +kernel

private theorem box17503_11_gram773_run : box17503_11_gram769_right.bind (run row17503Orientation.signs 4 0x51a8518353a8a381) = box17503_11_gram773_run0 :=
  box17503_11_gram773_run0_eq

private def box17503_11_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram773_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram773_left : Option (Grid 11) := box17503_11_gram773_leftRows.map Grid.ofRows
private theorem box17503_11_gram773_left_eq : splitChild? row17503Orientation.signs box17503_11_gram773_run0 0 0 1 8 (114613570270901) false = box17503_11_gram773_left := by decide +kernel

private def box17503_11_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram773_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram773_right : Option (Grid 11) := box17503_11_gram773_rightRows.map Grid.ofRows
private theorem box17503_11_gram773_right_eq : splitChild? row17503Orientation.signs box17503_11_gram773_run0 0 0 1 8 (114613570270901) true = box17503_11_gram773_right := by decide +kernel

private def box17503_11_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram773_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a1408184a0a98082a5a28582a1a08190814081a25180312180))).map Grid.toRows)
private def box17503_11_gram774_run0 : Option (Grid 11) := box17503_11_gram774_run0Rows.map Grid.ofRows
private theorem box17503_11_gram774_run0_eq : (box17503_11_gram773_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a1408184a0a98082a5a28582a1a08190814081a25180312180)) = box17503_11_gram774_run0 := by decide +kernel

private def box17503_11_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram774_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292a1408184a0a98082a5))).map Grid.toRows)
private def box17503_11_gram774_run8 : Option (Grid 11) := box17503_11_gram774_run8Rows.map Grid.ofRows
private theorem box17503_11_gram774_run8_eq : (box17503_11_gram774_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292a1408184a0a98082a5)) = box17503_11_gram774_run8 := by decide +kernel

private theorem box17503_11_gram774_run : box17503_11_gram773_left.bind (run row17503Orientation.signs 16 0x809490a2a08292a1408184a0a98082a5a28582a1a08190814081a25180312180) = box17503_11_gram774_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2a08292a1408184a0a98082a5a28582a1a08190814081a25180312180 box17503_11_gram774_run0_eq (box17503_11_gram774_run8_eq)

def box17503_11_gram774 : Tree 11 := .close 16 0x809490a2a08292a1408184a0a98082a5a28582a1a08190814081a25180312180
private theorem box17503_11_gram774_checked : box17503_11_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram773_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram774_run (by decide +kernel)

private def box17503_11_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram773_right.bind (run row17503Orientation.signs 8 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120729682a5a285605292a182a0a9802180215091a850a884a140a1a08190818031))).map Grid.toRows)
private def box17503_11_gram775_run0 : Option (Grid 11) := box17503_11_gram775_run0Rows.map Grid.ofRows
private theorem box17503_11_gram775_run0_eq : (box17503_11_gram773_right.bind (run row17503Orientation.signs 8 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120729682a5a285605292a182a0a9802180215091a850a884a140a1a08190818031)) = box17503_11_gram775_run0 := by decide +kernel

private def box17503_11_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram775_run0.bind (run row17503Orientation.signs 8 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120729682a5a285605292a182a0a9802180))).map Grid.toRows)
private def box17503_11_gram775_run8 : Option (Grid 11) := box17503_11_gram775_run8Rows.map Grid.ofRows
private theorem box17503_11_gram775_run8_eq : (box17503_11_gram775_run0.bind (run row17503Orientation.signs 8 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120729682a5a285605292a182a0a9802180)) = box17503_11_gram775_run8 := by decide +kernel

private def box17503_11_gram775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram775_run8.bind (run row17503Orientation.signs 8 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120))).map Grid.toRows)
private def box17503_11_gram775_run16 : Option (Grid 11) := box17503_11_gram775_run16Rows.map Grid.ofRows
private theorem box17503_11_gram775_run16_eq : (box17503_11_gram775_run8.bind (run row17503Orientation.signs 8 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120)) = box17503_11_gram775_run16 := by decide +kernel

private def box17503_11_gram775_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram775_run16.bind (run row17503Orientation.signs 7 0x821021a77296217682a5a2856194))).map Grid.toRows)
private def box17503_11_gram775_run24 : Option (Grid 11) := box17503_11_gram775_run24Rows.map Grid.ofRows
private theorem box17503_11_gram775_run24_eq : (box17503_11_gram775_run16.bind (run row17503Orientation.signs 7 0x821021a77296217682a5a2856194)) = box17503_11_gram775_run24 := by decide +kernel

private theorem box17503_11_gram775_run : box17503_11_gram773_right.bind (run row17503Orientation.signs 31 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120729682a5a285605292a182a0a9802180215091a850a884a140a1a08190818031) = box17503_11_gram775_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120729682a5a285605292a182a0a9802180215091a850a884a140a1a08190818031 box17503_11_gram775_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120729682a5a285605292a182a0a9802180 box17503_11_gram775_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120 box17503_11_gram775_run16_eq (box17503_11_gram775_run24_eq)))

def box17503_11_gram775 : Tree 11 := .close 31 0x821021a77296217682a5a285619491a2976292a172a182a0648021806120729682a5a285605292a182a0a9802180215091a850a884a140a1a08190818031
private theorem box17503_11_gram775_checked : box17503_11_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram773_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram775_run (by decide +kernel)

def box17503_11_gram773 : Tree 11 := .split 4 0x51a8518353a8a381 1 8 (114613570270901) box17503_11_gram774 box17503_11_gram775
private theorem box17503_11_gram773_checked : box17503_11_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram769_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram773_run box17503_11_gram773_left_eq box17503_11_gram773_right_eq box17503_11_gram774_checked box17503_11_gram775_checked

def box17503_11_gram769 : Tree 11 := .split 4 0xa38590a1a981a041 8 10 (-161947168607979) box17503_11_gram770 box17503_11_gram773
private theorem box17503_11_gram769_checked : box17503_11_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram768_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram769_run box17503_11_gram769_left_eq box17503_11_gram769_right_eq box17503_11_gram770_checked box17503_11_gram773_checked

private def box17503_11_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram768_right.bind (run row17503Orientation.signs 6 0x4381908191a490a1a981a081))).map Grid.toRows)
private def box17503_11_gram776_run0 : Option (Grid 11) := box17503_11_gram776_run0Rows.map Grid.ofRows
private theorem box17503_11_gram776_run0_eq : (box17503_11_gram768_right.bind (run row17503Orientation.signs 6 0x4381908191a490a1a981a081)) = box17503_11_gram776_run0 := by decide +kernel

private theorem box17503_11_gram776_run : box17503_11_gram768_right.bind (run row17503Orientation.signs 6 0x4381908191a490a1a981a081) = box17503_11_gram776_run0 :=
  box17503_11_gram776_run0_eq

private def box17503_11_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram776_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram776_left : Option (Grid 11) := box17503_11_gram776_leftRows.map Grid.ofRows
private theorem box17503_11_gram776_left_eq : splitChild? row17503Orientation.signs box17503_11_gram776_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram776_left := by decide +kernel

private def box17503_11_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram776_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram776_right : Option (Grid 11) := box17503_11_gram776_rightRows.map Grid.ofRows
private theorem box17503_11_gram776_right_eq : splitChild? row17503Orientation.signs box17503_11_gram776_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram776_right := by decide +kernel

private def box17503_11_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram776_left.bind (run row17503Orientation.signs 8 0x53a8a385619497a164a995a891a87483718387a184a1a381a980))).map Grid.toRows)
private def box17503_11_gram777_run0 : Option (Grid 11) := box17503_11_gram777_run0Rows.map Grid.ofRows
private theorem box17503_11_gram777_run0_eq : (box17503_11_gram776_left.bind (run row17503Orientation.signs 8 0x53a8a385619497a164a995a891a87483718387a184a1a381a980)) = box17503_11_gram777_run0 := by decide +kernel

private def box17503_11_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram777_run0.bind (run row17503Orientation.signs 5 0x53a8a385619497a164a9))).map Grid.toRows)
private def box17503_11_gram777_run8 : Option (Grid 11) := box17503_11_gram777_run8Rows.map Grid.ofRows
private theorem box17503_11_gram777_run8_eq : (box17503_11_gram777_run0.bind (run row17503Orientation.signs 5 0x53a8a385619497a164a9)) = box17503_11_gram777_run8 := by decide +kernel

private theorem box17503_11_gram777_run : box17503_11_gram776_left.bind (run row17503Orientation.signs 13 0x53a8a385619497a164a995a891a87483718387a184a1a381a980) = box17503_11_gram777_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x53a8a385619497a164a995a891a87483718387a184a1a381a980 box17503_11_gram777_run0_eq (box17503_11_gram777_run8_eq)

private def box17503_11_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram777_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram777_left : Option (Grid 11) := box17503_11_gram777_leftRows.map Grid.ofRows
private theorem box17503_11_gram777_left_eq : splitChild? row17503Orientation.signs box17503_11_gram777_run8 0 0 1 8 (114613570270901) false = box17503_11_gram777_left := by decide +kernel

private def box17503_11_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram777_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram777_right : Option (Grid 11) := box17503_11_gram777_rightRows.map Grid.ofRows
private theorem box17503_11_gram777_right_eq : splitChild? row17503Orientation.signs box17503_11_gram777_run8 0 0 1 8 (114613570270901) true = box17503_11_gram777_right := by decide +kernel

private def box17503_11_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram777_left.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a392a1a3819381408180312180))).map Grid.toRows)
private def box17503_11_gram778_run0 : Option (Grid 11) := box17503_11_gram778_run0Rows.map Grid.ofRows
private theorem box17503_11_gram778_run0_eq : (box17503_11_gram777_left.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a392a1a3819381408180312180)) = box17503_11_gram778_run0 := by decide +kernel

private def box17503_11_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram778_run0.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296))).map Grid.toRows)
private def box17503_11_gram778_run8 : Option (Grid 11) := box17503_11_gram778_run8Rows.map Grid.ofRows
private theorem box17503_11_gram778_run8_eq : (box17503_11_gram778_run0.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296)) = box17503_11_gram778_run8 := by decide +kernel

private def box17503_11_gram778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram778_run8.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280))).map Grid.toRows)
private def box17503_11_gram778_run16 : Option (Grid 11) := box17503_11_gram778_run16Rows.map Grid.ofRows
private theorem box17503_11_gram778_run16_eq : (box17503_11_gram778_run8.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280)) = box17503_11_gram778_run16 := by decide +kernel

private def box17503_11_gram778_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram778_run16.bind (run row17503Orientation.signs 1 0x4276))).map Grid.toRows)
private def box17503_11_gram778_run24 : Option (Grid 11) := box17503_11_gram778_run24Rows.map Grid.ofRows
private theorem box17503_11_gram778_run24_eq : (box17503_11_gram778_run16.bind (run row17503Orientation.signs 1 0x4276)) = box17503_11_gram778_run24 := by decide +kernel

private theorem box17503_11_gram778_run : box17503_11_gram777_left.bind (run row17503Orientation.signs 25 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a392a1a3819381408180312180) = box17503_11_gram778_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a392a1a3819381408180312180 box17503_11_gram778_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296 box17503_11_gram778_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x427672a5a28575a174a1a271726175214280 box17503_11_gram778_run16_eq (box17503_11_gram778_run24_eq)))

def box17503_11_gram778 : Tree 11 := .close 25 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a392a1a3819381408180312180
private theorem box17503_11_gram778_checked : box17503_11_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram777_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram778_run (by decide +kernel)

private def box17503_11_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram777_right.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a94142a021a075a891a851a85198a09895a3718387a184a1a3819381a08190818031))).map Grid.toRows)
private def box17503_11_gram779_run0 : Option (Grid 11) := box17503_11_gram779_run0Rows.map Grid.ofRows
private theorem box17503_11_gram779_run0_eq : (box17503_11_gram777_right.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a94142a021a075a891a851a85198a09895a3718387a184a1a3819381a08190818031)) = box17503_11_gram779_run0 := by decide +kernel

private def box17503_11_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram779_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a94142a021a075a891a851a85198a09895a3))).map Grid.toRows)
private def box17503_11_gram779_run8 : Option (Grid 11) := box17503_11_gram779_run8Rows.map Grid.ofRows
private theorem box17503_11_gram779_run8_eq : (box17503_11_gram779_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a94142a021a075a891a851a85198a09895a3)) = box17503_11_gram779_run8 := by decide +kernel

private def box17503_11_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram779_run8.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a941))).map Grid.toRows)
private def box17503_11_gram779_run16 : Option (Grid 11) := box17503_11_gram779_run16Rows.map Grid.ofRows
private theorem box17503_11_gram779_run16_eq : (box17503_11_gram779_run8.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a941)) = box17503_11_gram779_run16 := by decide +kernel

private def box17503_11_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram779_run16.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824061a9519842969276))).map Grid.toRows)
private def box17503_11_gram779_run24 : Option (Grid 11) := box17503_11_gram779_run24Rows.map Grid.ofRows
private theorem box17503_11_gram779_run24_eq : (box17503_11_gram779_run16.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824061a9519842969276)) = box17503_11_gram779_run24 := by decide +kernel

private def box17503_11_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram779_run24.bind (run row17503Orientation.signs 2 0xa852a271))).map Grid.toRows)
private def box17503_11_gram779_run32 : Option (Grid 11) := box17503_11_gram779_run32Rows.map Grid.ofRows
private theorem box17503_11_gram779_run32_eq : (box17503_11_gram779_run24.bind (run row17503Orientation.signs 2 0xa852a271)) = box17503_11_gram779_run32 := by decide +kernel

private theorem box17503_11_gram779_run : box17503_11_gram777_right.bind (run row17503Orientation.signs 34 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a94142a021a075a891a851a85198a09895a3718387a184a1a3819381a08190818031) = box17503_11_gram779_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a94142a021a075a891a851a85198a09895a3718387a184a1a3819381a08190818031 box17503_11_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a94142a021a075a891a851a85198a09895a3 box17503_11_gram779_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a941 box17503_11_gram779_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a2717261a2512180824061a9519842969276 box17503_11_gram779_run24_eq (box17503_11_gram779_run32_eq))))

def box17503_11_gram779 : Tree 11 := .close 34 0xa852a2717261a2512180824061a951984296927697a195a192a142a14081a2517251a94142a021a075a891a851a85198a09895a3718387a184a1a3819381a08190818031
private theorem box17503_11_gram779_checked : box17503_11_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram777_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram779_run (by decide +kernel)

def box17503_11_gram777 : Tree 11 := .split 13 0x53a8a385619497a164a995a891a87483718387a184a1a381a980 1 8 (114613570270901) box17503_11_gram778 box17503_11_gram779
private theorem box17503_11_gram777_checked : box17503_11_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram776_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram777_run box17503_11_gram777_left_eq box17503_11_gram777_right_eq box17503_11_gram778_checked box17503_11_gram779_checked

private theorem box17503_11_gram780_run : box17503_11_gram776_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram776_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram776_right

private def box17503_11_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram776_right 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram780_left : Option (Grid 11) := box17503_11_gram780_leftRows.map Grid.ofRows
private theorem box17503_11_gram780_left_eq : splitChild? row17503Orientation.signs box17503_11_gram776_right 0 0 1 8 (114613570270901) false = box17503_11_gram780_left := by decide +kernel

private def box17503_11_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram776_right 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram780_right : Option (Grid 11) := box17503_11_gram780_rightRows.map Grid.ofRows
private theorem box17503_11_gram780_right_eq : splitChild? row17503Orientation.signs box17503_11_gram776_right 0 0 1 8 (114613570270901) true = box17503_11_gram780_right := by decide +kernel

private def box17503_11_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram780_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806120a285605282a050a884a1a081408180312180))).map Grid.toRows)
private def box17503_11_gram781_run0 : Option (Grid 11) := box17503_11_gram781_run0Rows.map Grid.ofRows
private theorem box17503_11_gram781_run0_eq : (box17503_11_gram780_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806120a285605282a050a884a1a081408180312180)) = box17503_11_gram781_run0 := by decide +kernel

private def box17503_11_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram781_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806120a285))).map Grid.toRows)
private def box17503_11_gram781_run8 : Option (Grid 11) := box17503_11_gram781_run8Rows.map Grid.ofRows
private theorem box17503_11_gram781_run8_eq : (box17503_11_gram781_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021806120a285)) = box17503_11_gram781_run8 := by decide +kernel

private def box17503_11_gram781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram781_run8.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_11_gram781_run16 : Option (Grid 11) := box17503_11_gram781_run16Rows.map Grid.ofRows
private theorem box17503_11_gram781_run16_eq : (box17503_11_gram781_run8.bind (run row17503Orientation.signs 1 0x2176)) = box17503_11_gram781_run16 := by decide +kernel

private theorem box17503_11_gram781_run : box17503_11_gram780_left.bind (run row17503Orientation.signs 17 0x2176619491a272a1a980648021806120a285605282a050a884a1a081408180312180) = box17503_11_gram781_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x2176619491a272a1a980648021806120a285605282a050a884a1a081408180312180 box17503_11_gram781_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x2176619491a272a1a980648021806120a285 box17503_11_gram781_run8_eq (box17503_11_gram781_run16_eq))

def box17503_11_gram781 : Tree 11 := .close 17 0x2176619491a272a1a980648021806120a285605282a050a884a1a081408180312180
private theorem box17503_11_gram781_checked : box17503_11_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram780_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram781_run (by decide +kernel)

private def box17503_11_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram780_right.bind (run row17503Orientation.signs 8 0xa852a271726121808240612042969276619492a172a164804280218082a5a285605297a1408182a042a050a89184718387a184a1a0818031))).map Grid.toRows)
private def box17503_11_gram782_run0 : Option (Grid 11) := box17503_11_gram782_run0Rows.map Grid.ofRows
private theorem box17503_11_gram782_run0_eq : (box17503_11_gram780_right.bind (run row17503Orientation.signs 8 0xa852a271726121808240612042969276619492a172a164804280218082a5a285605297a1408182a042a050a89184718387a184a1a0818031)) = box17503_11_gram782_run0 := by decide +kernel

private def box17503_11_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram782_run0.bind (run row17503Orientation.signs 8 0xa852a271726121808240612042969276619492a172a164804280218082a5a285605297a1408182a0))).map Grid.toRows)
private def box17503_11_gram782_run8 : Option (Grid 11) := box17503_11_gram782_run8Rows.map Grid.ofRows
private theorem box17503_11_gram782_run8_eq : (box17503_11_gram782_run0.bind (run row17503Orientation.signs 8 0xa852a271726121808240612042969276619492a172a164804280218082a5a285605297a1408182a0)) = box17503_11_gram782_run8 := by decide +kernel

private def box17503_11_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram782_run8.bind (run row17503Orientation.signs 8 0xa852a271726121808240612042969276619492a172a16480))).map Grid.toRows)
private def box17503_11_gram782_run16 : Option (Grid 11) := box17503_11_gram782_run16Rows.map Grid.ofRows
private theorem box17503_11_gram782_run16_eq : (box17503_11_gram782_run8.bind (run row17503Orientation.signs 8 0xa852a271726121808240612042969276619492a172a16480)) = box17503_11_gram782_run16 := by decide +kernel

private def box17503_11_gram782_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram782_run16.bind (run row17503Orientation.signs 4 0xa852a27172612180))).map Grid.toRows)
private def box17503_11_gram782_run24 : Option (Grid 11) := box17503_11_gram782_run24Rows.map Grid.ofRows
private theorem box17503_11_gram782_run24_eq : (box17503_11_gram782_run16.bind (run row17503Orientation.signs 4 0xa852a27172612180)) = box17503_11_gram782_run24 := by decide +kernel

private theorem box17503_11_gram782_run : box17503_11_gram780_right.bind (run row17503Orientation.signs 28 0xa852a271726121808240612042969276619492a172a164804280218082a5a285605297a1408182a042a050a89184718387a184a1a0818031) = box17503_11_gram782_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa852a271726121808240612042969276619492a172a164804280218082a5a285605297a1408182a042a050a89184718387a184a1a0818031 box17503_11_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa852a271726121808240612042969276619492a172a164804280218082a5a285605297a1408182a0 box17503_11_gram782_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a271726121808240612042969276619492a172a16480 box17503_11_gram782_run16_eq (box17503_11_gram782_run24_eq)))

def box17503_11_gram782 : Tree 11 := .close 28 0xa852a271726121808240612042969276619492a172a164804280218082a5a285605297a1408182a042a050a89184718387a184a1a0818031
private theorem box17503_11_gram782_checked : box17503_11_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram780_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram782_run (by decide +kernel)

def box17503_11_gram780 : Tree 11 := .split 0 0x0 1 8 (114613570270901) box17503_11_gram781 box17503_11_gram782
private theorem box17503_11_gram780_checked : box17503_11_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram776_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram780_run box17503_11_gram780_left_eq box17503_11_gram780_right_eq box17503_11_gram781_checked box17503_11_gram782_checked

def box17503_11_gram776 : Tree 11 := .split 6 0x4381908191a490a1a981a081 8 10 (-161947168607979) box17503_11_gram777 box17503_11_gram780
private theorem box17503_11_gram776_checked : box17503_11_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram768_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram776_run box17503_11_gram776_left_eq box17503_11_gram776_right_eq box17503_11_gram777_checked box17503_11_gram780_checked

def box17503_11_gram768 : Tree 11 := .split 5 0xa0419041a08140818031 1 10 (112041907122222) box17503_11_gram769 box17503_11_gram776
private theorem box17503_11_gram768_checked : box17503_11_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram767_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram768_run box17503_11_gram768_left_eq box17503_11_gram768_right_eq box17503_11_gram769_checked box17503_11_gram776_checked

private def box17503_11_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram767_right.bind (run row17503Orientation.signs 8 0x91a87483908387a184a193814381a0818031))).map Grid.toRows)
private def box17503_11_gram783_run0 : Option (Grid 11) := box17503_11_gram783_run0Rows.map Grid.ofRows
private theorem box17503_11_gram783_run0_eq : (box17503_11_gram767_right.bind (run row17503Orientation.signs 8 0x91a87483908387a184a193814381a0818031)) = box17503_11_gram783_run0 := by decide +kernel

private def box17503_11_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram783_run0.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_11_gram783_run8 : Option (Grid 11) := box17503_11_gram783_run8Rows.map Grid.ofRows
private theorem box17503_11_gram783_run8_eq : (box17503_11_gram783_run0.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_11_gram783_run8 := by decide +kernel

private theorem box17503_11_gram783_run : box17503_11_gram767_right.bind (run row17503Orientation.signs 9 0x91a87483908387a184a193814381a0818031) = box17503_11_gram783_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a87483908387a184a193814381a0818031 box17503_11_gram783_run0_eq (box17503_11_gram783_run8_eq)

private def box17503_11_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram783_run8 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram783_left : Option (Grid 11) := box17503_11_gram783_leftRows.map Grid.ofRows
private theorem box17503_11_gram783_left_eq : splitChild? row17503Orientation.signs box17503_11_gram783_run8 0 0 1 10 (112041907122222) false = box17503_11_gram783_left := by decide +kernel

private def box17503_11_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram783_run8 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram783_right : Option (Grid 11) := box17503_11_gram783_rightRows.map Grid.ofRows
private theorem box17503_11_gram783_right_eq : splitChild? row17503Orientation.signs box17503_11_gram783_run8 0 0 1 10 (112041907122222) true = box17503_11_gram783_right := by decide +kernel

private def box17503_11_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram783_left.bind (run row17503Orientation.signs 7 0xa38553a840319081a37190a1a941))).map Grid.toRows)
private def box17503_11_gram784_run0 : Option (Grid 11) := box17503_11_gram784_run0Rows.map Grid.ofRows
private theorem box17503_11_gram784_run0_eq : (box17503_11_gram783_left.bind (run row17503Orientation.signs 7 0xa38553a840319081a37190a1a941)) = box17503_11_gram784_run0 := by decide +kernel

private theorem box17503_11_gram784_run : box17503_11_gram783_left.bind (run row17503Orientation.signs 7 0xa38553a840319081a37190a1a941) = box17503_11_gram784_run0 :=
  box17503_11_gram784_run0_eq

private def box17503_11_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram784_run0 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram784_left : Option (Grid 11) := box17503_11_gram784_leftRows.map Grid.ofRows
private theorem box17503_11_gram784_left_eq : splitChild? row17503Orientation.signs box17503_11_gram784_run0 0 0 8 10 (-161947168607979) false = box17503_11_gram784_left := by decide +kernel

private def box17503_11_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram784_run0 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram784_right : Option (Grid 11) := box17503_11_gram784_rightRows.map Grid.ofRows
private theorem box17503_11_gram784_right_eq : splitChild? row17503Orientation.signs box17503_11_gram784_run0 0 0 8 10 (-161947168607979) true = box17503_11_gram784_right := by decide +kernel

private def box17503_11_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram784_left.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a397a193814381a371a941703195a853a891a851a8a385718387a184a140a1a081))).map Grid.toRows)
private def box17503_11_gram785_run0 : Option (Grid 11) := box17503_11_gram785_run0Rows.map Grid.ofRows
private theorem box17503_11_gram785_run0_eq : (box17503_11_gram784_left.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a397a193814381a371a941703195a853a891a851a8a385718387a184a140a1a081)) = box17503_11_gram785_run0 := by decide +kernel

private def box17503_11_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram785_run0.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a397a193814381a371a941703195a853a8))).map Grid.toRows)
private def box17503_11_gram785_run8 : Option (Grid 11) := box17503_11_gram785_run8Rows.map Grid.ofRows
private theorem box17503_11_gram785_run8_eq : (box17503_11_gram785_run0.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a397a193814381a371a941703195a853a8)) = box17503_11_gram785_run8 := by decide +kernel

private def box17503_11_gram785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram785_run8.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a3))).map Grid.toRows)
private def box17503_11_gram785_run16 : Option (Grid 11) := box17503_11_gram785_run16Rows.map Grid.ofRows
private theorem box17503_11_gram785_run16_eq : (box17503_11_gram785_run8.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a3)) = box17503_11_gram785_run16 := by decide +kernel

private def box17503_11_gram785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram785_run16.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041))).map Grid.toRows)
private def box17503_11_gram785_run24 : Option (Grid 11) := box17503_11_gram785_run24Rows.map Grid.ofRows
private theorem box17503_11_gram785_run24_eq : (box17503_11_gram785_run16.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041)) = box17503_11_gram785_run24 := by decide +kernel

private def box17503_11_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram785_run24.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671))).map Grid.toRows)
private def box17503_11_gram785_run32 : Option (Grid 11) := box17503_11_gram785_run32Rows.map Grid.ofRows
private theorem box17503_11_gram785_run32_eq : (box17503_11_gram785_run24.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671)) = box17503_11_gram785_run32 := by decide +kernel

private def box17503_11_gram785_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram785_run32.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a9))).map Grid.toRows)
private def box17503_11_gram785_run40 : Option (Grid 11) := box17503_11_gram785_run40Rows.map Grid.ofRows
private theorem box17503_11_gram785_run40_eq : (box17503_11_gram785_run32.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618086306130631063a961a9)) = box17503_11_gram785_run40 := by decide +kernel

private def box17503_11_gram785_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram785_run40.bind (run row17503Orientation.signs 3 0x605265a16081))).map Grid.toRows)
private def box17503_11_gram785_run48 : Option (Grid 11) := box17503_11_gram785_run48Rows.map Grid.ofRows
private theorem box17503_11_gram785_run48_eq : (box17503_11_gram785_run40.bind (run row17503Orientation.signs 3 0x605265a16081)) = box17503_11_gram785_run48 := by decide +kernel

private theorem box17503_11_gram785_run : box17503_11_gram784_left.bind (run row17503Orientation.signs 51 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a397a193814381a371a941703195a853a891a851a8a385718387a184a140a1a081) = box17503_11_gram785_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a397a193814381a371a941703195a853a891a851a8a385718387a184a140a1a081 box17503_11_gram785_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a397a193814381a371a941703195a853a8 box17503_11_gram785_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a3 box17503_11_gram785_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041 box17503_11_gram785_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671 box17503_11_gram785_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x605265a16081a6718690618086306130631063a961a9 box17503_11_gram785_run40_eq (box17503_11_gram785_run48_eq))))))

def box17503_11_gram785 : Tree 11 := .close 51 0x605265a16081a6718690618086306130631063a961a960a950a8a096907660846052a6718671657161a975a1a6716194504354a1a041403164a961a953a85198a697a38595a397a193814381a371a941703195a853a891a851a8a385718387a184a140a1a081
private theorem box17503_11_gram785_checked : box17503_11_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram784_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram785_run (by decide +kernel)

private def box17503_11_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram784_right.bind (run row17503Orientation.signs 6 0x82a5504354a195a853a851a8))).map Grid.toRows)
private def box17503_11_gram786_run0 : Option (Grid 11) := box17503_11_gram786_run0Rows.map Grid.ofRows
private theorem box17503_11_gram786_run0_eq : (box17503_11_gram784_right.bind (run row17503Orientation.signs 6 0x82a5504354a195a853a851a8)) = box17503_11_gram786_run0 := by decide +kernel

private theorem box17503_11_gram786_run : box17503_11_gram784_right.bind (run row17503Orientation.signs 6 0x82a5504354a195a853a851a8) = box17503_11_gram786_run0 :=
  box17503_11_gram786_run0_eq

private def box17503_11_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram786_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram786_left : Option (Grid 11) := box17503_11_gram786_leftRows.map Grid.ofRows
private theorem box17503_11_gram786_left_eq : splitChild? row17503Orientation.signs box17503_11_gram786_run0 0 0 1 8 (138831440114157) false = box17503_11_gram786_left := by decide +kernel

private def box17503_11_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram786_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram786_right : Option (Grid 11) := box17503_11_gram786_rightRows.map Grid.ofRows
private theorem box17503_11_gram786_right_eq : splitChild? row17503Orientation.signs box17503_11_gram786_run0 0 0 1 8 (138831440114157) true = box17503_11_gram786_right := by decide +kernel

private def box17503_11_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram786_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231321082a5a28582a0a9802180a081a04121a097a14081a041718387a184a1a081908140818031))).map Grid.toRows)
private def box17503_11_gram787_run0 : Option (Grid 11) := box17503_11_gram787_run0Rows.map Grid.ofRows
private theorem box17503_11_gram787_run0_eq : (box17503_11_gram786_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231321082a5a28582a0a9802180a081a04121a097a14081a041718387a184a1a081908140818031)) = box17503_11_gram787_run0 := by decide +kernel

private def box17503_11_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram787_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231321082a5a28582a0a9802180a081a04121a097a14081))).map Grid.toRows)
private def box17503_11_gram787_run8 : Option (Grid 11) := box17503_11_gram787_run8Rows.map Grid.ofRows
private theorem box17503_11_gram787_run8_eq : (box17503_11_gram787_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231321082a5a28582a0a9802180a081a04121a097a14081)) = box17503_11_gram787_run8 := by decide +kernel

private def box17503_11_gram787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram787_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231321082a5a285))).map Grid.toRows)
private def box17503_11_gram787_run16 : Option (Grid 11) := box17503_11_gram787_run16Rows.map Grid.ofRows
private theorem box17503_11_gram787_run16_eq : (box17503_11_gram787_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231321082a5a285)) = box17503_11_gram787_run16 := by decide +kernel

private def box17503_11_gram787_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram787_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_11_gram787_run24 : Option (Grid 11) := box17503_11_gram787_run24Rows.map Grid.ofRows
private theorem box17503_11_gram787_run24_eq : (box17503_11_gram787_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_11_gram787_run24 := by decide +kernel

private theorem box17503_11_gram787_run : box17503_11_gram786_left.bind (run row17503Orientation.signs 26 0x21a772969276a28592a172a18231321082a5a28582a0a9802180a081a04121a097a14081a041718387a184a1a081908140818031) = box17503_11_gram787_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a772969276a28592a172a18231321082a5a28582a0a9802180a081a04121a097a14081a041718387a184a1a081908140818031 box17503_11_gram787_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a772969276a28592a172a18231321082a5a28582a0a9802180a081a04121a097a14081 box17503_11_gram787_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a772969276a28592a172a18231321082a5a285 box17503_11_gram787_run16_eq (box17503_11_gram787_run24_eq)))

def box17503_11_gram787 : Tree 11 := .close 26 0x21a772969276a28592a172a18231321082a5a28582a0a9802180a081a04121a097a14081a041718387a184a1a081908140818031
private theorem box17503_11_gram787_checked : box17503_11_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram786_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram787_run (by decide +kernel)

private def box17503_11_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram786_right.bind (run row17503Orientation.signs 8 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1978193814381a371a941703191a851a850a8a098718387a184a1a08190818031))).map Grid.toRows)
private def box17503_11_gram788_run0 : Option (Grid 11) := box17503_11_gram788_run0Rows.map Grid.ofRows
private theorem box17503_11_gram788_run0_eq : (box17503_11_gram786_right.bind (run row17503Orientation.signs 8 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1978193814381a371a941703191a851a850a8a098718387a184a1a08190818031)) = box17503_11_gram788_run0 := by decide +kernel

private def box17503_11_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram788_run0.bind (run row17503Orientation.signs 8 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1978193814381a371a941703191a851a8))).map Grid.toRows)
private def box17503_11_gram788_run8 : Option (Grid 11) := box17503_11_gram788_run8Rows.map Grid.ofRows
private theorem box17503_11_gram788_run8_eq : (box17503_11_gram788_run0.bind (run row17503Orientation.signs 8 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1978193814381a371a941703191a851a8)) = box17503_11_gram788_run8 := by decide +kernel

private def box17503_11_gram788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram788_run8.bind (run row17503Orientation.signs 8 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1))).map Grid.toRows)
private def box17503_11_gram788_run16 : Option (Grid 11) := box17503_11_gram788_run16Rows.map Grid.ofRows
private theorem box17503_11_gram788_run16_eq : (box17503_11_gram788_run8.bind (run row17503Orientation.signs 8 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1)) = box17503_11_gram788_run16 := by decide +kernel

private def box17503_11_gram788_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram788_run16.bind (run row17503Orientation.signs 8 0x8064605265718690612061a990766052a67186716571619475a1))).map Grid.toRows)
private def box17503_11_gram788_run24 : Option (Grid 11) := box17503_11_gram788_run24Rows.map Grid.ofRows
private theorem box17503_11_gram788_run24_eq : (box17503_11_gram788_run16.bind (run row17503Orientation.signs 8 0x8064605265718690612061a990766052a67186716571619475a1)) = box17503_11_gram788_run24 := by decide +kernel

private def box17503_11_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram788_run24.bind (run row17503Orientation.signs 5 0x80646052657186906120))).map Grid.toRows)
private def box17503_11_gram788_run32 : Option (Grid 11) := box17503_11_gram788_run32Rows.map Grid.ofRows
private theorem box17503_11_gram788_run32_eq : (box17503_11_gram788_run24.bind (run row17503Orientation.signs 5 0x80646052657186906120)) = box17503_11_gram788_run32 := by decide +kernel

private theorem box17503_11_gram788_run : box17503_11_gram786_right.bind (run row17503Orientation.signs 37 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1978193814381a371a941703191a851a850a8a098718387a184a1a08190818031) = box17503_11_gram788_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1978193814381a371a941703191a851a850a8a098718387a184a1a08190818031 box17503_11_gram788_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1978193814381a371a941703191a851a8 box17503_11_gram788_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1 box17503_11_gram788_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8064605265718690612061a990766052a67186716571619475a1 box17503_11_gram788_run24_eq (box17503_11_gram788_run32_eq))))

def box17503_11_gram788 : Tree 11 := .close 37 0x8064605265718690612061a990766052a67186716571619475a1403161a9519864a7a69795a397a174a1978193814381a371a941703191a851a850a8a098718387a184a1a08190818031
private theorem box17503_11_gram788_checked : box17503_11_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram786_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram788_run (by decide +kernel)

def box17503_11_gram786 : Tree 11 := .split 6 0x82a5504354a195a853a851a8 1 8 (138831440114157) box17503_11_gram787 box17503_11_gram788
private theorem box17503_11_gram786_checked : box17503_11_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram784_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram786_run box17503_11_gram786_left_eq box17503_11_gram786_right_eq box17503_11_gram787_checked box17503_11_gram788_checked

def box17503_11_gram784 : Tree 11 := .split 7 0xa38553a840319081a37190a1a941 8 10 (-161947168607979) box17503_11_gram785 box17503_11_gram786
private theorem box17503_11_gram784_checked : box17503_11_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram783_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram784_run box17503_11_gram784_left_eq box17503_11_gram784_right_eq box17503_11_gram785_checked box17503_11_gram786_checked

private def box17503_11_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram783_right.bind (run row17503Orientation.signs 8 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a1938143819081a371a9419031703175a853a891a851a891a4718387a184a140a1a081))).map Grid.toRows)
private def box17503_11_gram789_run0 : Option (Grid 11) := box17503_11_gram789_run0Rows.map Grid.ofRows
private theorem box17503_11_gram789_run0_eq : (box17503_11_gram783_right.bind (run row17503Orientation.signs 8 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a1938143819081a371a9419031703175a853a891a851a891a4718387a184a140a1a081)) = box17503_11_gram789_run0 := by decide +kernel

private def box17503_11_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram789_run0.bind (run row17503Orientation.signs 8 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a1938143819081a371a9419031703175a853a8))).map Grid.toRows)
private def box17503_11_gram789_run8 : Option (Grid 11) := box17503_11_gram789_run8Rows.map Grid.ofRows
private theorem box17503_11_gram789_run8_eq : (box17503_11_gram789_run0.bind (run row17503Orientation.signs 8 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a1938143819081a371a9419031703175a853a8)) = box17503_11_gram789_run8 := by decide +kernel

private def box17503_11_gram789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram789_run8.bind (run row17503Orientation.signs 8 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a19381))).map Grid.toRows)
private def box17503_11_gram789_run16 : Option (Grid 11) := box17503_11_gram789_run16Rows.map Grid.ofRows
private theorem box17503_11_gram789_run16_eq : (box17503_11_gram789_run8.bind (run row17503Orientation.signs 8 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a19381)) = box17503_11_gram789_run16 := by decide +kernel

private def box17503_11_gram789_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram789_run16.bind (run row17503Orientation.signs 8 0x504375a186715198a385619495a354a34031))).map Grid.toRows)
private def box17503_11_gram789_run24 : Option (Grid 11) := box17503_11_gram789_run24Rows.map Grid.ofRows
private theorem box17503_11_gram789_run24_eq : (box17503_11_gram789_run16.bind (run row17503Orientation.signs 8 0x504375a186715198a385619495a354a34031)) = box17503_11_gram789_run24 := by decide +kernel

private def box17503_11_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram789_run24.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_11_gram789_run32 : Option (Grid 11) := box17503_11_gram789_run32Rows.map Grid.ofRows
private theorem box17503_11_gram789_run32_eq : (box17503_11_gram789_run24.bind (run row17503Orientation.signs 1 0x5043)) = box17503_11_gram789_run32 := by decide +kernel

private theorem box17503_11_gram789_run : box17503_11_gram783_right.bind (run row17503Orientation.signs 33 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a1938143819081a371a9419031703175a853a891a851a891a4718387a184a140a1a081) = box17503_11_gram789_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a1938143819081a371a9419031703175a853a891a851a891a4718387a184a140a1a081 box17503_11_gram789_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a1938143819081a371a9419031703175a853a8 box17503_11_gram789_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a19381 box17503_11_gram789_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x504375a186715198a385619495a354a34031 box17503_11_gram789_run24_eq (box17503_11_gram789_run32_eq))))

private def box17503_11_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram789_run32 0 0 8 10 (-161947168607979) false).map Grid.toRows)
private def box17503_11_gram789_left : Option (Grid 11) := box17503_11_gram789_leftRows.map Grid.ofRows
private theorem box17503_11_gram789_left_eq : splitChild? row17503Orientation.signs box17503_11_gram789_run32 0 0 8 10 (-161947168607979) false = box17503_11_gram789_left := by decide +kernel

private def box17503_11_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram789_run32 0 0 8 10 (-161947168607979) true).map Grid.toRows)
private def box17503_11_gram789_right : Option (Grid 11) := box17503_11_gram789_rightRows.map Grid.ofRows
private theorem box17503_11_gram789_right_eq : splitChild? row17503Orientation.signs box17503_11_gram789_run32 0 0 8 10 (-161947168607979) true = box17503_11_gram789_right := by decide +kernel

private def box17503_11_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram789_left.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a9419031703121a061a993a891a851a850a85198a098a69795a3718387a1a981a081))).map Grid.toRows)
private def box17503_11_gram790_run0 : Option (Grid 11) := box17503_11_gram790_run0Rows.map Grid.ofRows
private theorem box17503_11_gram790_run0_eq : (box17503_11_gram789_left.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a9419031703121a061a993a891a851a850a85198a098a69795a3718387a1a981a081)) = box17503_11_gram790_run0 := by decide +kernel

private def box17503_11_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram790_run0.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a9419031703121a061a993a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram790_run8 : Option (Grid 11) := box17503_11_gram790_run8Rows.map Grid.ofRows
private theorem box17503_11_gram790_run8_eq : (box17503_11_gram790_run0.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a9419031703121a061a993a891a851a850a8)) = box17503_11_gram790_run8 := by decide +kernel

private def box17503_11_gram790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram790_run8.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a941))).map Grid.toRows)
private def box17503_11_gram790_run16 : Option (Grid 11) := box17503_11_gram790_run16Rows.map Grid.ofRows
private theorem box17503_11_gram790_run16_eq : (box17503_11_gram790_run8.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a941)) = box17503_11_gram790_run16 := by decide +kernel

private def box17503_11_gram790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram790_run16.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076))).map Grid.toRows)
private def box17503_11_gram790_run24 : Option (Grid 11) := box17503_11_gram790_run24Rows.map Grid.ofRows
private theorem box17503_11_gram790_run24_eq : (box17503_11_gram790_run16.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076)) = box17503_11_gram790_run24 := by decide +kernel

private def box17503_11_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram790_run24.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a9))).map Grid.toRows)
private def box17503_11_gram790_run32 : Option (Grid 11) := box17503_11_gram790_run32Rows.map Grid.ofRows
private theorem box17503_11_gram790_run32_eq : (box17503_11_gram790_run24.bind (run row17503Orientation.signs 8 0xa52121a0a290516065205120a21061a9)) = box17503_11_gram790_run32 := by decide +kernel

private theorem box17503_11_gram790_run : box17503_11_gram789_left.bind (run row17503Orientation.signs 40 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a9419031703121a061a993a891a851a850a85198a098a69795a3718387a1a981a081) = box17503_11_gram790_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a9419031703121a061a993a891a851a850a85198a098a69795a3718387a1a981a081 box17503_11_gram790_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a9419031703121a061a993a891a851a850a8 box17503_11_gram790_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a941 box17503_11_gram790_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076 box17503_11_gram790_run24_eq (box17503_11_gram790_run32_eq))))

def box17503_11_gram790 : Tree 11 := .close 40 0xa52121a0a290516065205120a21061a921a960a9a0985098a296a09692769076605297a195a192a1a67165717251a9419031703121a061a993a891a851a850a85198a098a69795a3718387a1a981a081
private theorem box17503_11_gram790_checked : box17503_11_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram789_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram790_run (by decide +kernel)

private def box17503_11_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram789_right.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a154a165716480612053a85198a3855043605254a1657195a853a851a850a8a098))).map Grid.toRows)
private def box17503_11_gram791_run0 : Option (Grid 11) := box17503_11_gram791_run0Rows.map Grid.ofRows
private theorem box17503_11_gram791_run0_eq : (box17503_11_gram789_right.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a154a165716480612053a85198a3855043605254a1657195a853a851a850a8a098)) = box17503_11_gram791_run0 := by decide +kernel

private def box17503_11_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram791_run0.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a154a165716480612053a85198a3855043))).map Grid.toRows)
private def box17503_11_gram791_run8 : Option (Grid 11) := box17503_11_gram791_run8Rows.map Grid.ofRows
private theorem box17503_11_gram791_run8_eq : (box17503_11_gram791_run0.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a154a165716480612053a85198a3855043)) = box17503_11_gram791_run8 := by decide +kernel

private def box17503_11_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram791_run8.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a1))).map Grid.toRows)
private def box17503_11_gram791_run16 : Option (Grid 11) := box17503_11_gram791_run16Rows.map Grid.ofRows
private theorem box17503_11_gram791_run16_eq : (box17503_11_gram791_run8.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a1)) = box17503_11_gram791_run16 := by decide +kernel

private def box17503_11_gram791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram791_run16.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a671))).map Grid.toRows)
private def box17503_11_gram791_run24 : Option (Grid 11) := box17503_11_gram791_run24Rows.map Grid.ofRows
private theorem box17503_11_gram791_run24_eq : (box17503_11_gram791_run16.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a671)) = box17503_11_gram791_run24 := by decide +kernel

private def box17503_11_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram791_run24.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a210))).map Grid.toRows)
private def box17503_11_gram791_run32 : Option (Grid 11) := box17503_11_gram791_run32Rows.map Grid.ofRows
private theorem box17503_11_gram791_run32_eq : (box17503_11_gram791_run24.bind (run row17503Orientation.signs 8 0x6094405390625062605292a140a16081657121a0869064806130a210)) = box17503_11_gram791_run32 := by decide +kernel

private def box17503_11_gram791_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram791_run32.bind (run row17503Orientation.signs 6 0x6094405390625062605292a1))).map Grid.toRows)
private def box17503_11_gram791_run40 : Option (Grid 11) := box17503_11_gram791_run40Rows.map Grid.ofRows
private theorem box17503_11_gram791_run40_eq : (box17503_11_gram791_run32.bind (run row17503Orientation.signs 6 0x6094405390625062605292a1)) = box17503_11_gram791_run40 := by decide +kernel

private theorem box17503_11_gram791_run : box17503_11_gram789_right.bind (run row17503Orientation.signs 46 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a154a165716480612053a85198a3855043605254a1657195a853a851a850a8a098) = box17503_11_gram791_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a154a165716480612053a85198a3855043605254a1657195a853a851a850a8a098 box17503_11_gram791_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a154a165716480612053a85198a3855043 box17503_11_gram791_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a1 box17503_11_gram791_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a671 box17503_11_gram791_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x6094405390625062605292a140a16081657121a0869064806130a210 box17503_11_gram791_run32_eq (box17503_11_gram791_run40_eq)))))

def box17503_11_gram791 : Tree 11 := .close 46 0x6094405390625062605292a140a16081657121a0869064806130a21063a961a960a950a8a09690766052a6716571638061206194a6745043605275a154a165716480612053a85198a3855043605254a1657195a853a851a850a8a098
private theorem box17503_11_gram791_checked : box17503_11_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram789_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram791_run (by decide +kernel)

def box17503_11_gram789 : Tree 11 := .split 33 0x504375a186715198a385619495a354a3403164a961a953a8a38597a174a154a1938143819081a371a9419031703175a853a891a851a891a4718387a184a140a1a081 8 10 (-161947168607979) box17503_11_gram790 box17503_11_gram791
private theorem box17503_11_gram789_checked : box17503_11_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram783_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram789_run box17503_11_gram789_left_eq box17503_11_gram789_right_eq box17503_11_gram790_checked box17503_11_gram791_checked

def box17503_11_gram783 : Tree 11 := .split 9 0x91a87483908387a184a193814381a0818031 1 10 (112041907122222) box17503_11_gram784 box17503_11_gram789
private theorem box17503_11_gram783_checked : box17503_11_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram767_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram783_run box17503_11_gram783_left_eq box17503_11_gram783_right_eq box17503_11_gram784_checked box17503_11_gram789_checked

def box17503_11_gram767 : Tree 11 := .split 1 0x91a8 1 8 (126722505192529) box17503_11_gram768 box17503_11_gram783
private theorem box17503_11_gram767_checked : box17503_11_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram761_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram767_run box17503_11_gram767_left_eq box17503_11_gram767_right_eq box17503_11_gram768_checked box17503_11_gram783_checked

def box17503_11_gram761 : Tree 11 := .split 1 0x84a1 8 10 (-174423483979418) box17503_11_gram762 box17503_11_gram767
theorem box17503_11_gram761_checked : box17503_11_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram760_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram761_run box17503_11_gram761_left_eq box17503_11_gram761_right_eq box17503_11_gram762_checked box17503_11_gram767_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
