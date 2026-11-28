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
private def box17503_15_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram679_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram695_run0 : Option (Grid 11) := box17503_15_gram695_run0Rows.map Grid.ofRows
private theorem box17503_15_gram695_run0_eq : (box17503_15_gram679_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram695_run0 := by decide +kernel

private theorem box17503_15_gram695_run : box17503_15_gram679_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_15_gram695_run0 :=
  box17503_15_gram695_run0_eq

private def box17503_15_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram695_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram695_left : Option (Grid 11) := box17503_15_gram695_leftRows.map Grid.ofRows
private theorem box17503_15_gram695_left_eq : splitChild? row17503Orientation.signs box17503_15_gram695_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram695_left := by decide +kernel

private def box17503_15_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram695_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram695_right : Option (Grid 11) := box17503_15_gram695_rightRows.map Grid.ofRows
private theorem box17503_15_gram695_right_eq : splitChild? row17503Orientation.signs box17503_15_gram695_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram695_right := by decide +kernel

private def box17503_15_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram695_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1))).map Grid.toRows)
private def box17503_15_gram696_run0 : Option (Grid 11) := box17503_15_gram696_run0Rows.map Grid.ofRows
private theorem box17503_15_gram696_run0_eq : (box17503_15_gram695_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1)) = box17503_15_gram696_run0 := by decide +kernel

private theorem box17503_15_gram696_run : box17503_15_gram695_left.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1) = box17503_15_gram696_run0 :=
  box17503_15_gram696_run0_eq

private def box17503_15_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram696_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram696_left : Option (Grid 11) := box17503_15_gram696_leftRows.map Grid.ofRows
private theorem box17503_15_gram696_left_eq : splitChild? row17503Orientation.signs box17503_15_gram696_run0 0 0 1 8 (189161105121101) false = box17503_15_gram696_left := by decide +kernel

private def box17503_15_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram696_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram696_right : Option (Grid 11) := box17503_15_gram696_rightRows.map Grid.ofRows
private theorem box17503_15_gram696_right_eq : splitChild? row17503Orientation.signs box17503_15_gram696_run0 0 0 1 8 (189161105121101) true = box17503_15_gram696_right := by decide +kernel

private def box17503_15_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram696_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a082a5a25151a8a0818031))).map Grid.toRows)
private def box17503_15_gram697_run0 : Option (Grid 11) := box17503_15_gram697_run0Rows.map Grid.ofRows
private theorem box17503_15_gram697_run0_eq : (box17503_15_gram696_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a082a5a25151a8a0818031)) = box17503_15_gram697_run0 := by decide +kernel

private def box17503_15_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram697_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram697_run8 : Option (Grid 11) := box17503_15_gram697_run8Rows.map Grid.ofRows
private theorem box17503_15_gram697_run8_eq : (box17503_15_gram697_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_15_gram697_run8 := by decide +kernel

private def box17503_15_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram697_run8.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram697_run16 : Option (Grid 11) := box17503_15_gram697_run16Rows.map Grid.ofRows
private theorem box17503_15_gram697_run16_eq : (box17503_15_gram697_run8.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251)) = box17503_15_gram697_run16 := by decide +kernel

private theorem box17503_15_gram697_run : box17503_15_gram696_left.bind (run row17503Orientation.signs 21 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a082a5a25151a8a0818031) = box17503_15_gram697_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a082a5a25151a8a0818031 box17503_15_gram697_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251 box17503_15_gram697_run8_eq (box17503_15_gram697_run16_eq))

private def box17503_15_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram697_run16 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram697_left : Option (Grid 11) := box17503_15_gram697_leftRows.map Grid.ofRows
private theorem box17503_15_gram697_left_eq : splitChild? row17503Orientation.signs box17503_15_gram697_run16 0 0 1 10 (96727131219248) false = box17503_15_gram697_left := by decide +kernel

private def box17503_15_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram697_run16 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram697_right : Option (Grid 11) := box17503_15_gram697_rightRows.map Grid.ofRows
private theorem box17503_15_gram697_right_eq : splitChild? row17503Orientation.signs box17503_15_gram697_run16 0 0 1 10 (96727131219248) true = box17503_15_gram697_right := by decide +kernel

private def box17503_15_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram697_left.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a154a192a14381a2517251a94182a021a051a850a8918475a184a1a081a25121a0))).map Grid.toRows)
private def box17503_15_gram698_run0 : Option (Grid 11) := box17503_15_gram698_run0Rows.map Grid.ofRows
private theorem box17503_15_gram698_run0_eq : (box17503_15_gram697_left.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a154a192a14381a2517251a94182a021a051a850a8918475a184a1a081a25121a0)) = box17503_15_gram698_run0 := by decide +kernel

private def box17503_15_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram698_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a154a192a14381a2517251a94182a021a0))).map Grid.toRows)
private def box17503_15_gram698_run8 : Option (Grid 11) := box17503_15_gram698_run8Rows.map Grid.ofRows
private theorem box17503_15_gram698_run8_eq : (box17503_15_gram698_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a154a192a14381a2517251a94182a021a0)) = box17503_15_gram698_run8 := by decide +kernel

private def box17503_15_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram698_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a1))).map Grid.toRows)
private def box17503_15_gram698_run16 : Option (Grid 11) := box17503_15_gram698_run16Rows.map Grid.ofRows
private theorem box17503_15_gram698_run16_eq : (box17503_15_gram698_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a1)) = box17503_15_gram698_run16 := by decide +kernel

private def box17503_15_gram698_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram698_run16.bind (run row17503Orientation.signs 7 0x943292a142a1a2514251a92121a0))).map Grid.toRows)
private def box17503_15_gram698_run24 : Option (Grid 11) := box17503_15_gram698_run24Rows.map Grid.ofRows
private theorem box17503_15_gram698_run24_eq : (box17503_15_gram698_run16.bind (run row17503Orientation.signs 7 0x943292a142a1a2514251a92121a0)) = box17503_15_gram698_run24 := by decide +kernel

private theorem box17503_15_gram698_run : box17503_15_gram697_left.bind (run row17503Orientation.signs 31 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a154a192a14381a2517251a94182a021a051a850a8918475a184a1a081a25121a0) = box17503_15_gram698_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a154a192a14381a2517251a94182a021a051a850a8918475a184a1a081a25121a0 box17503_15_gram698_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a154a192a14381a2517251a94182a021a0 box17503_15_gram698_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a1 box17503_15_gram698_run16_eq (box17503_15_gram698_run24_eq)))

def box17503_15_gram698 : Tree 11 := .close 31 0x943292a142a1a2514251a92121a05120a210321021a942989276938497a154a192a14381a2517251a94182a021a051a850a8918475a184a1a081a25121a0
private theorem box17503_15_gram698_checked : box17503_15_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram697_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram698_run (by decide +kernel)

private def box17503_15_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram697_right.bind (run row17503Orientation.signs 8 0x9276725121a0a25121a0954397a175a193814381a251a94121a091a851a8918484a154a1a081))).map Grid.toRows)
private def box17503_15_gram699_run0 : Option (Grid 11) := box17503_15_gram699_run0Rows.map Grid.ofRows
private theorem box17503_15_gram699_run0_eq : (box17503_15_gram697_right.bind (run row17503Orientation.signs 8 0x9276725121a0a25121a0954397a175a193814381a251a94121a091a851a8918484a154a1a081)) = box17503_15_gram699_run0 := by decide +kernel

private def box17503_15_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram699_run0.bind (run row17503Orientation.signs 8 0x9276725121a0a25121a0954397a175a193814381a251))).map Grid.toRows)
private def box17503_15_gram699_run8 : Option (Grid 11) := box17503_15_gram699_run8Rows.map Grid.ofRows
private theorem box17503_15_gram699_run8_eq : (box17503_15_gram699_run0.bind (run row17503Orientation.signs 8 0x9276725121a0a25121a0954397a175a193814381a251)) = box17503_15_gram699_run8 := by decide +kernel

private def box17503_15_gram699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram699_run8.bind (run row17503Orientation.signs 3 0x9276725121a0))).map Grid.toRows)
private def box17503_15_gram699_run16 : Option (Grid 11) := box17503_15_gram699_run16Rows.map Grid.ofRows
private theorem box17503_15_gram699_run16_eq : (box17503_15_gram699_run8.bind (run row17503Orientation.signs 3 0x9276725121a0)) = box17503_15_gram699_run16 := by decide +kernel

private theorem box17503_15_gram699_run : box17503_15_gram697_right.bind (run row17503Orientation.signs 19 0x9276725121a0a25121a0954397a175a193814381a251a94121a091a851a8918484a154a1a081) = box17503_15_gram699_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9276725121a0a25121a0954397a175a193814381a251a94121a091a851a8918484a154a1a081 box17503_15_gram699_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9276725121a0a25121a0954397a175a193814381a251 box17503_15_gram699_run8_eq (box17503_15_gram699_run16_eq))

private def box17503_15_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram699_run16 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram699_left : Option (Grid 11) := box17503_15_gram699_leftRows.map Grid.ofRows
private theorem box17503_15_gram699_left_eq : splitChild? row17503Orientation.signs box17503_15_gram699_run16 0 0 8 10 (-96727131219248) false = box17503_15_gram699_left := by decide +kernel

private def box17503_15_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram699_run16 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram699_right : Option (Grid 11) := box17503_15_gram699_rightRows.map Grid.ofRows
private theorem box17503_15_gram699_right_eq : splitChild? row17503Orientation.signs box17503_15_gram699_run16 0 0 8 10 (-96727131219248) true = box17503_15_gram699_right := by decide +kernel

private def box17503_15_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram699_left.bind (run row17503Orientation.signs 8 0x504154215021213051204210321021a94098927690a2905297a154a192a1a25172513251a941502121a095a853a891a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram700_run0 : Option (Grid 11) := box17503_15_gram700_run0Rows.map Grid.ofRows
private theorem box17503_15_gram700_run0_eq : (box17503_15_gram699_left.bind (run row17503Orientation.signs 8 0x504154215021213051204210321021a94098927690a2905297a154a192a1a25172513251a941502121a095a853a891a851a850a8918484a1a381a081)) = box17503_15_gram700_run0 := by decide +kernel

private def box17503_15_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram700_run0.bind (run row17503Orientation.signs 8 0x504154215021213051204210321021a94098927690a2905297a154a192a1a25172513251a941502121a095a8))).map Grid.toRows)
private def box17503_15_gram700_run8 : Option (Grid 11) := box17503_15_gram700_run8Rows.map Grid.ofRows
private theorem box17503_15_gram700_run8_eq : (box17503_15_gram700_run0.bind (run row17503Orientation.signs 8 0x504154215021213051204210321021a94098927690a2905297a154a192a1a25172513251a941502121a095a8)) = box17503_15_gram700_run8 := by decide +kernel

private def box17503_15_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram700_run8.bind (run row17503Orientation.signs 8 0x504154215021213051204210321021a94098927690a2905297a154a1))).map Grid.toRows)
private def box17503_15_gram700_run16 : Option (Grid 11) := box17503_15_gram700_run16Rows.map Grid.ofRows
private theorem box17503_15_gram700_run16_eq : (box17503_15_gram700_run8.bind (run row17503Orientation.signs 8 0x504154215021213051204210321021a94098927690a2905297a154a1)) = box17503_15_gram700_run16 := by decide +kernel

private def box17503_15_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram700_run16.bind (run row17503Orientation.signs 6 0x504154215021213051204210))).map Grid.toRows)
private def box17503_15_gram700_run24 : Option (Grid 11) := box17503_15_gram700_run24Rows.map Grid.ofRows
private theorem box17503_15_gram700_run24_eq : (box17503_15_gram700_run16.bind (run row17503Orientation.signs 6 0x504154215021213051204210)) = box17503_15_gram700_run24 := by decide +kernel

private theorem box17503_15_gram700_run : box17503_15_gram699_left.bind (run row17503Orientation.signs 30 0x504154215021213051204210321021a94098927690a2905297a154a192a1a25172513251a941502121a095a853a891a851a850a8918484a1a381a081) = box17503_15_gram700_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x504154215021213051204210321021a94098927690a2905297a154a192a1a25172513251a941502121a095a853a891a851a850a8918484a1a381a081 box17503_15_gram700_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x504154215021213051204210321021a94098927690a2905297a154a192a1a25172513251a941502121a095a8 box17503_15_gram700_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x504154215021213051204210321021a94098927690a2905297a154a1 box17503_15_gram700_run16_eq (box17503_15_gram700_run24_eq)))

def box17503_15_gram700 : Tree 11 := .close 30 0x504154215021213051204210321021a94098927690a2905297a154a192a1a25172513251a941502121a095a853a891a851a850a8918484a1a381a081
private theorem box17503_15_gram700_checked : box17503_15_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram699_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram700_run (by decide +kernel)

private def box17503_15_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram699_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram701_run0 : Option (Grid 11) := box17503_15_gram701_run0Rows.map Grid.ofRows
private theorem box17503_15_gram701_run0_eq : (box17503_15_gram699_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a081)) = box17503_15_gram701_run0 := by decide +kernel

private def box17503_15_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram701_run0.bind (run row17503Orientation.signs 7 0x21a7219772969276976297a192a1))).map Grid.toRows)
private def box17503_15_gram701_run8 : Option (Grid 11) := box17503_15_gram701_run8Rows.map Grid.ofRows
private theorem box17503_15_gram701_run8_eq : (box17503_15_gram701_run0.bind (run row17503Orientation.signs 7 0x21a7219772969276976297a192a1)) = box17503_15_gram701_run8 := by decide +kernel

private theorem box17503_15_gram701_run : box17503_15_gram699_right.bind (run row17503Orientation.signs 15 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a081) = box17503_15_gram701_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a081 box17503_15_gram701_run0_eq (box17503_15_gram701_run8_eq)

def box17503_15_gram701 : Tree 11 := .close 15 0x21a7219772969276976297a192a1a2517251a94121a051a8918484a1a081
private theorem box17503_15_gram701_checked : box17503_15_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram699_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram701_run (by decide +kernel)

def box17503_15_gram699 : Tree 11 := .split 19 0x9276725121a0a25121a0954397a175a193814381a251a94121a091a851a8918484a154a1a081 8 10 (-96727131219248) box17503_15_gram700 box17503_15_gram701
private theorem box17503_15_gram699_checked : box17503_15_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram697_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram699_run box17503_15_gram699_left_eq box17503_15_gram699_right_eq box17503_15_gram700_checked box17503_15_gram701_checked

def box17503_15_gram697 : Tree 11 := .split 21 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a082a5a25151a8a0818031 1 10 (96727131219248) box17503_15_gram698 box17503_15_gram699
private theorem box17503_15_gram697_checked : box17503_15_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram696_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram697_run box17503_15_gram697_left_eq box17503_15_gram697_right_eq box17503_15_gram698_checked box17503_15_gram699_checked

private def box17503_15_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram696_right.bind (run row17503Orientation.signs 5 0x51a89083938184318031))).map Grid.toRows)
private def box17503_15_gram702_run0 : Option (Grid 11) := box17503_15_gram702_run0Rows.map Grid.ofRows
private theorem box17503_15_gram702_run0_eq : (box17503_15_gram696_right.bind (run row17503Orientation.signs 5 0x51a89083938184318031)) = box17503_15_gram702_run0 := by decide +kernel

private theorem box17503_15_gram702_run : box17503_15_gram696_right.bind (run row17503Orientation.signs 5 0x51a89083938184318031) = box17503_15_gram702_run0 :=
  box17503_15_gram702_run0_eq

private def box17503_15_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram702_run0 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram702_left : Option (Grid 11) := box17503_15_gram702_leftRows.map Grid.ofRows
private theorem box17503_15_gram702_left_eq : splitChild? row17503Orientation.signs box17503_15_gram702_run0 0 0 1 10 (96727131219248) false = box17503_15_gram702_left := by decide +kernel

private def box17503_15_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram702_run0 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram702_right : Option (Grid 11) := box17503_15_gram702_rightRows.map Grid.ofRows
private theorem box17503_15_gram702_right_eq : splitChild? row17503Orientation.signs box17503_15_gram702_run0 0 0 1 10 (96727131219248) true = box17503_15_gram702_right := by decide +kernel

private def box17503_15_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram702_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a8a081))).map Grid.toRows)
private def box17503_15_gram703_run0 : Option (Grid 11) := box17503_15_gram703_run0Rows.map Grid.ofRows
private theorem box17503_15_gram703_run0_eq : (box17503_15_gram702_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a8a081)) = box17503_15_gram703_run0 := by decide +kernel

private theorem box17503_15_gram703_run : box17503_15_gram702_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a8a081) = box17503_15_gram703_run0 :=
  box17503_15_gram703_run0_eq

private def box17503_15_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram703_run0 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram703_left : Option (Grid 11) := box17503_15_gram703_leftRows.map Grid.ofRows
private theorem box17503_15_gram703_left_eq : splitChild? row17503Orientation.signs box17503_15_gram703_run0 0 0 8 10 (-96727131219248) false = box17503_15_gram703_left := by decide +kernel

private def box17503_15_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram703_run0 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram703_right : Option (Grid 11) := box17503_15_gram703_rightRows.map Grid.ofRows
private theorem box17503_15_gram703_right_eq : splitChild? row17503Orientation.signs box17503_15_gram703_run0 0 0 8 10 (-96727131219248) true = box17503_15_gram703_right := by decide +kernel

private def box17503_15_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram703_left.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130321032512130321032512130321087a5954354a13251a94121a053a891a851a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram704_run0 : Option (Grid 11) := box17503_15_gram704_run0Rows.map Grid.ofRows
private theorem box17503_15_gram704_run0_eq : (box17503_15_gram703_left.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130321032512130321032512130321087a5954354a13251a94121a053a891a851a884a1a381a081a25121a0)) = box17503_15_gram704_run0 := by decide +kernel

private def box17503_15_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram704_run0.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130321032512130321032512130321087a5954354a13251a94121a0))).map Grid.toRows)
private def box17503_15_gram704_run8 : Option (Grid 11) := box17503_15_gram704_run8Rows.map Grid.ofRows
private theorem box17503_15_gram704_run8_eq : (box17503_15_gram704_run0.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130321032512130321032512130321087a5954354a13251a94121a0)) = box17503_15_gram704_run8 := by decide +kernel

private def box17503_15_gram704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram704_run8.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251))).map Grid.toRows)
private def box17503_15_gram704_run16 : Option (Grid 11) := box17503_15_gram704_run16Rows.map Grid.ofRows
private theorem box17503_15_gram704_run16_eq : (box17503_15_gram704_run8.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251)) = box17503_15_gram704_run16 := by decide +kernel

private def box17503_15_gram704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram704_run16.bind (run row17503Orientation.signs 5 0x32512130321032512130))).map Grid.toRows)
private def box17503_15_gram704_run24 : Option (Grid 11) := box17503_15_gram704_run24Rows.map Grid.ofRows
private theorem box17503_15_gram704_run24_eq : (box17503_15_gram704_run16.bind (run row17503Orientation.signs 5 0x32512130321032512130)) = box17503_15_gram704_run24 := by decide +kernel

private theorem box17503_15_gram704_run : box17503_15_gram703_left.bind (run row17503Orientation.signs 29 0x32512130321032512130321032512130321032512130321032512130321087a5954354a13251a94121a053a891a851a884a1a381a081a25121a0) = box17503_15_gram704_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x32512130321032512130321032512130321032512130321032512130321087a5954354a13251a94121a053a891a851a884a1a381a081a25121a0 box17503_15_gram704_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x32512130321032512130321032512130321032512130321032512130321087a5954354a13251a94121a0 box17503_15_gram704_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x3251213032103251213032103251213032103251213032103251 box17503_15_gram704_run16_eq (box17503_15_gram704_run24_eq)))

private def box17503_15_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram704_run24 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram704_left : Option (Grid 11) := box17503_15_gram704_leftRows.map Grid.ofRows
private theorem box17503_15_gram704_left_eq : splitChild? row17503Orientation.signs box17503_15_gram704_run24 0 0 1 8 (195128340053689) false = box17503_15_gram704_left := by decide +kernel

private def box17503_15_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram704_run24 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram704_right : Option (Grid 11) := box17503_15_gram704_rightRows.map Grid.ofRows
private theorem box17503_15_gram704_right_eq : splitChild? row17503Orientation.signs box17503_15_gram704_run24 0 0 1 8 (195128340053689) true = box17503_15_gram704_right := by decide +kernel

private def box17503_15_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram704_left.bind (run row17503Orientation.signs 8 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a851a87296a285918487a3718387a184a192a1a381a081a2518231803121303210))).map Grid.toRows)
private def box17503_15_gram705_run0 : Option (Grid 11) := box17503_15_gram705_run0Rows.map Grid.ofRows
private theorem box17503_15_gram705_run0_eq : (box17503_15_gram704_left.bind (run row17503Orientation.signs 8 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a851a87296a285918487a3718387a184a192a1a381a081a2518231803121303210)) = box17503_15_gram705_run0 := by decide +kernel

private def box17503_15_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram705_run0.bind (run row17503Orientation.signs 8 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a851a87296a285918487a3718387a184a1))).map Grid.toRows)
private def box17503_15_gram705_run8 : Option (Grid 11) := box17503_15_gram705_run8Rows.map Grid.ofRows
private theorem box17503_15_gram705_run8_eq : (box17503_15_gram705_run0.bind (run row17503Orientation.signs 8 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a851a87296a285918487a3718387a184a1)) = box17503_15_gram705_run8 := by decide +kernel

private def box17503_15_gram705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram705_run8.bind (run row17503Orientation.signs 8 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a8))).map Grid.toRows)
private def box17503_15_gram705_run16 : Option (Grid 11) := box17503_15_gram705_run16Rows.map Grid.ofRows
private theorem box17503_15_gram705_run16_eq : (box17503_15_gram705_run8.bind (run row17503Orientation.signs 8 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a8)) = box17503_15_gram705_run16 := by decide +kernel

private def box17503_15_gram705_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram705_run16.bind (run row17503Orientation.signs 8 0x217661946453715391a265926372615275a154a192a14381a251))).map Grid.toRows)
private def box17503_15_gram705_run24 : Option (Grid 11) := box17503_15_gram705_run24Rows.map Grid.ofRows
private theorem box17503_15_gram705_run24_eq : (box17503_15_gram705_run16.bind (run row17503Orientation.signs 8 0x217661946453715391a265926372615275a154a192a14381a251)) = box17503_15_gram705_run24 := by decide +kernel

private def box17503_15_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram705_run24.bind (run row17503Orientation.signs 5 0x217661946453715391a2))).map Grid.toRows)
private def box17503_15_gram705_run32 : Option (Grid 11) := box17503_15_gram705_run32Rows.map Grid.ofRows
private theorem box17503_15_gram705_run32_eq : (box17503_15_gram705_run24.bind (run row17503Orientation.signs 5 0x217661946453715391a2)) = box17503_15_gram705_run32 := by decide +kernel

private theorem box17503_15_gram705_run : box17503_15_gram704_left.bind (run row17503Orientation.signs 37 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a851a87296a285918487a3718387a184a192a1a381a081a2518231803121303210) = box17503_15_gram705_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a851a87296a285918487a3718387a184a192a1a381a081a2518231803121303210 box17503_15_gram705_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a851a87296a285918487a3718387a184a1 box17503_15_gram705_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a8 box17503_15_gram705_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x217661946453715391a265926372615275a154a192a14381a251 box17503_15_gram705_run24_eq (box17503_15_gram705_run32_eq))))

def box17503_15_gram705 : Tree 11 := .close 37 0x217661946453715391a265926372615275a154a192a14381a25172513251a94121a0321095a875a853a851a87296a285918487a3718387a184a192a1a381a081a2518231803121303210
private theorem box17503_15_gram705_checked : box17503_15_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram704_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram705_run (by decide +kernel)

private def box17503_15_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram704_right.bind (run row17503Orientation.signs 8 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a853a891a851a8918487a3a94387a184a1a38193814381a081a251843180312130))).map Grid.toRows)
private def box17503_15_gram706_run0 : Option (Grid 11) := box17503_15_gram706_run0Rows.map Grid.ofRows
private theorem box17503_15_gram706_run0_eq : (box17503_15_gram704_right.bind (run row17503Orientation.signs 8 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a853a891a851a8918487a3a94387a184a1a38193814381a081a251843180312130)) = box17503_15_gram706_run0 := by decide +kernel

private def box17503_15_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram706_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a853a891a851a8918487a3a94387a184a1))).map Grid.toRows)
private def box17503_15_gram706_run8 : Option (Grid 11) := box17503_15_gram706_run8Rows.map Grid.ofRows
private theorem box17503_15_gram706_run8_eq : (box17503_15_gram706_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a853a891a851a8918487a3a94387a184a1)) = box17503_15_gram706_run8 := by decide +kernel

private def box17503_15_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram706_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a8))).map Grid.toRows)
private def box17503_15_gram706_run16 : Option (Grid 11) := box17503_15_gram706_run16Rows.map Grid.ofRows
private theorem box17503_15_gram706_run16_eq : (box17503_15_gram706_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a8)) = box17503_15_gram706_run16 := by decide +kernel

private def box17503_15_gram706_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram706_run16.bind (run row17503Orientation.signs 7 0x21a772969276a285715375a192a1))).map Grid.toRows)
private def box17503_15_gram706_run24 : Option (Grid 11) := box17503_15_gram706_run24Rows.map Grid.ofRows
private theorem box17503_15_gram706_run24_eq : (box17503_15_gram706_run16.bind (run row17503Orientation.signs 7 0x21a772969276a285715375a192a1)) = box17503_15_gram706_run24 := by decide +kernel

private theorem box17503_15_gram706_run : box17503_15_gram704_right.bind (run row17503Orientation.signs 31 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a853a891a851a8918487a3a94387a184a1a38193814381a081a251843180312130) = box17503_15_gram706_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a853a891a851a8918487a3a94387a184a1a38193814381a081a251843180312130 box17503_15_gram706_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a853a891a851a8918487a3a94387a184a1 box17503_15_gram706_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a8 box17503_15_gram706_run16_eq (box17503_15_gram706_run24_eq)))

def box17503_15_gram706 : Tree 11 := .close 31 0x21a772969276a285715375a192a1a2517251a941823121a0a210321097a853a891a851a8918487a3a94387a184a1a38193814381a081a251843180312130
private theorem box17503_15_gram706_checked : box17503_15_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram704_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram706_run (by decide +kernel)

def box17503_15_gram704 : Tree 11 := .split 29 0x32512130321032512130321032512130321032512130321032512130321087a5954354a13251a94121a053a891a851a884a1a381a081a25121a0 1 8 (195128340053689) box17503_15_gram705 box17503_15_gram706
private theorem box17503_15_gram704_checked : box17503_15_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram703_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram704_run box17503_15_gram704_left_eq box17503_15_gram704_right_eq box17503_15_gram705_checked box17503_15_gram706_checked

private def box17503_15_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram703_right.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1a271a251725121a093a87296927697a175a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram707_run0 : Option (Grid 11) := box17503_15_gram707_run0Rows.map Grid.ofRows
private theorem box17503_15_gram707_run0_eq : (box17503_15_gram703_right.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1a271a251725121a093a87296927697a175a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0)) = box17503_15_gram707_run0 := by decide +kernel

private def box17503_15_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram707_run0.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1a271a251725121a093a87296927697a175a192a1a2517251a94121a0))).map Grid.toRows)
private def box17503_15_gram707_run8 : Option (Grid 11) := box17503_15_gram707_run8Rows.map Grid.ofRows
private theorem box17503_15_gram707_run8_eq : (box17503_15_gram707_run0.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1a271a251725121a093a87296927697a175a192a1a2517251a94121a0)) = box17503_15_gram707_run8 := by decide +kernel

private def box17503_15_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram707_run8.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1a271a251725121a093a87296))).map Grid.toRows)
private def box17503_15_gram707_run16 : Option (Grid 11) := box17503_15_gram707_run16Rows.map Grid.ofRows
private theorem box17503_15_gram707_run16_eq : (box17503_15_gram707_run8.bind (run row17503Orientation.signs 8 0x312021a9329772969276976292a1a271a251725121a093a87296)) = box17503_15_gram707_run16 := by decide +kernel

private def box17503_15_gram707_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram707_run16.bind (run row17503Orientation.signs 5 0x312021a9329772969276))).map Grid.toRows)
private def box17503_15_gram707_run24 : Option (Grid 11) := box17503_15_gram707_run24Rows.map Grid.ofRows
private theorem box17503_15_gram707_run24_eq : (box17503_15_gram707_run16.bind (run row17503Orientation.signs 5 0x312021a9329772969276)) = box17503_15_gram707_run24 := by decide +kernel

private theorem box17503_15_gram707_run : box17503_15_gram703_right.bind (run row17503Orientation.signs 29 0x312021a9329772969276976292a1a271a251725121a093a87296927697a175a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0) = box17503_15_gram707_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312021a9329772969276976292a1a271a251725121a093a87296927697a175a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0 box17503_15_gram707_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a9329772969276976292a1a271a251725121a093a87296927697a175a192a1a2517251a94121a0 box17503_15_gram707_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a9329772969276976292a1a271a251725121a093a87296 box17503_15_gram707_run16_eq (box17503_15_gram707_run24_eq)))

def box17503_15_gram707 : Tree 11 := .close 29 0x312021a9329772969276976292a1a271a251725121a093a87296927697a175a192a1a2517251a94121a091a851a8918484a1a381a081a25121a0
private theorem box17503_15_gram707_checked : box17503_15_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram703_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram707_run (by decide +kernel)

def box17503_15_gram703 : Tree 11 := .split 8 0xa25121a0a25121a075a1a25151a8a081 8 10 (-96727131219248) box17503_15_gram704 box17503_15_gram707
private theorem box17503_15_gram703_checked : box17503_15_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram702_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram703_run box17503_15_gram703_left_eq box17503_15_gram703_right_eq box17503_15_gram704_checked box17503_15_gram707_checked

private def box17503_15_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram702_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198954374a154a193814381745153a891a851a891a451a475a184a154a1a381a081))).map Grid.toRows)
private def box17503_15_gram708_run0 : Option (Grid 11) := box17503_15_gram708_run0Rows.map Grid.ofRows
private theorem box17503_15_gram708_run0_eq : (box17503_15_gram702_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198954374a154a193814381745153a891a851a891a451a475a184a154a1a381a081)) = box17503_15_gram708_run0 := by decide +kernel

private def box17503_15_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram708_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198954374a154a193814381745153a891a8))).map Grid.toRows)
private def box17503_15_gram708_run8 : Option (Grid 11) := box17503_15_gram708_run8Rows.map Grid.ofRows
private theorem box17503_15_gram708_run8_eq : (box17503_15_gram708_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198954374a154a193814381745153a891a8)) = box17503_15_gram708_run8 := by decide +kernel

private def box17503_15_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram708_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198))).map Grid.toRows)
private def box17503_15_gram708_run16 : Option (Grid 11) := box17503_15_gram708_run16Rows.map Grid.ofRows
private theorem box17503_15_gram708_run16_eq : (box17503_15_gram708_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198)) = box17503_15_gram708_run16 := by decide +kernel

private def box17503_15_gram708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram708_run16.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram708_run24 : Option (Grid 11) := box17503_15_gram708_run24Rows.map Grid.ofRows
private theorem box17503_15_gram708_run24_eq : (box17503_15_gram708_run16.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a251)) = box17503_15_gram708_run24 := by decide +kernel

private theorem box17503_15_gram708_run : box17503_15_gram702_right.bind (run row17503Orientation.signs 31 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198954374a154a193814381745153a891a851a891a451a475a184a154a1a381a081) = box17503_15_gram708_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198954374a154a193814381745153a891a851a891a451a475a184a154a1a381a081 box17503_15_gram708_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198954374a154a193814381745153a891a8 box17503_15_gram708_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198 box17503_15_gram708_run16_eq (box17503_15_gram708_run24_eq)))

private def box17503_15_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram708_run24 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram708_left : Option (Grid 11) := box17503_15_gram708_leftRows.map Grid.ofRows
private theorem box17503_15_gram708_left_eq : splitChild? row17503Orientation.signs box17503_15_gram708_run24 0 0 8 10 (-96727131219248) false = box17503_15_gram708_left := by decide +kernel

private def box17503_15_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram708_run24 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram708_right : Option (Grid 11) := box17503_15_gram708_rightRows.map Grid.ofRows
private theorem box17503_15_gram708_right_eq : splitChild? row17503Orientation.signs box17503_15_gram708_run24 0 0 8 10 (-96727131219248) true = box17503_15_gram708_right := by decide +kernel

private def box17503_15_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram708_left.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a095a853a891a851a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram709_run0 : Option (Grid 11) := box17503_15_gram709_run0Rows.map Grid.ofRows
private theorem box17503_15_gram709_run0_eq : (box17503_15_gram708_left.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a095a853a891a851a884a1a381a081a25121a0)) = box17503_15_gram709_run0 := by decide +kernel

private def box17503_15_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram709_run0.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a095a8))).map Grid.toRows)
private def box17503_15_gram709_run8 : Option (Grid 11) := box17503_15_gram709_run8Rows.map Grid.ofRows
private theorem box17503_15_gram709_run8_eq : (box17503_15_gram709_run0.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a095a8)) = box17503_15_gram709_run8 := by decide +kernel

private def box17503_15_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram709_run8.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130))).map Grid.toRows)
private def box17503_15_gram709_run16 : Option (Grid 11) := box17503_15_gram709_run16Rows.map Grid.ofRows
private theorem box17503_15_gram709_run16_eq : (box17503_15_gram709_run8.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130)) = box17503_15_gram709_run16 := by decide +kernel

private def box17503_15_gram709_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram709_run16.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a2517251425132518231))).map Grid.toRows)
private def box17503_15_gram709_run24 : Option (Grid 11) := box17503_15_gram709_run24Rows.map Grid.ofRows
private theorem box17503_15_gram709_run24_eq : (box17503_15_gram709_run16.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a2517251425132518231)) = box17503_15_gram709_run24 := by decide +kernel

private def box17503_15_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram709_run24.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296))).map Grid.toRows)
private def box17503_15_gram709_run32 : Option (Grid 11) := box17503_15_gram709_run32Rows.map Grid.ofRows
private theorem box17503_15_gram709_run32_eq : (box17503_15_gram709_run24.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296)) = box17503_15_gram709_run32 := by decide +kernel

private def box17503_15_gram709_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram709_run32.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1))).map Grid.toRows)
private def box17503_15_gram709_run40 : Option (Grid 11) := box17503_15_gram709_run40Rows.map Grid.ofRows
private theorem box17503_15_gram709_run40_eq : (box17503_15_gram709_run32.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1)) = box17503_15_gram709_run40 := by decide +kernel

private def box17503_15_gram709_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram709_run40.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a13251823121303210))).map Grid.toRows)
private def box17503_15_gram709_run48 : Option (Grid 11) := box17503_15_gram709_run48Rows.map Grid.ofRows
private theorem box17503_15_gram709_run48_eq : (box17503_15_gram709_run40.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a13251823121303210)) = box17503_15_gram709_run48 := by decide +kernel

private def box17503_15_gram709_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram709_run48.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372))).map Grid.toRows)
private def box17503_15_gram709_run56 : Option (Grid 11) := box17503_15_gram709_run56Rows.map Grid.ofRows
private theorem box17503_15_gram709_run56_eq : (box17503_15_gram709_run48.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372)) = box17503_15_gram709_run56 := by decide +kernel

private def box17503_15_gram709_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram709_run56.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a87296))).map Grid.toRows)
private def box17503_15_gram709_run64 : Option (Grid 11) := box17503_15_gram709_run64Rows.map Grid.ofRows
private theorem box17503_15_gram709_run64_eq : (box17503_15_gram709_run56.bind (run row17503Orientation.signs 8 0x726442636472637274626342643272a142a1a2412130321032a87296)) = box17503_15_gram709_run64 := by decide +kernel

private def box17503_15_gram709_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram709_run64.bind (run row17503Orientation.signs 6 0x726442636472637274626342))).map Grid.toRows)
private def box17503_15_gram709_run72 : Option (Grid 11) := box17503_15_gram709_run72Rows.map Grid.ofRows
private theorem box17503_15_gram709_run72_eq : (box17503_15_gram709_run64.bind (run row17503Orientation.signs 6 0x726442636472637274626342)) = box17503_15_gram709_run72 := by decide +kernel

private theorem box17503_15_gram709_run : box17503_15_gram708_left.bind (run row17503Orientation.signs 78 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a095a853a891a851a884a1a381a081a25121a0) = box17503_15_gram709_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a095a853a891a851a884a1a381a081a25121a0 box17503_15_gram709_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a095a8 box17503_15_gram709_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130 box17503_15_gram709_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a2517251425132518231 box17503_15_gram709_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296 box17503_15_gram709_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1 box17503_15_gram709_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a13251823121303210 box17503_15_gram709_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372 box17503_15_gram709_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x726442636472637274626342643272a142a1a2412130321032a87296 box17503_15_gram709_run64_eq (box17503_15_gram709_run72_eq)))))))))

def box17503_15_gram709 : Tree 11 := .close 78 0x726442636472637274626342643272a142a1a2412130321032a872964276a285829442936453924365926372976292a172a142a1325182312130321093a853a87296427682a5a285976292a1a251725132518231a321213032107296a285976292a1a251725142513251823121303210325121303210435132512130321064a975a154a13251a94121a095a853a891a851a884a1a381a081a25121a0
private theorem box17503_15_gram709_checked : box17503_15_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram708_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram709_run (by decide +kernel)

private def box17503_15_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram708_right.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210325121a0a25121a093a887a575a1a251a94121a053a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram710_run0 : Option (Grid 11) := box17503_15_gram710_run0Rows.map Grid.ofRows
private theorem box17503_15_gram710_run0_eq : (box17503_15_gram708_right.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210325121a0a25121a093a887a575a1a251a94121a053a891a851a884a1a381a081)) = box17503_15_gram710_run0 := by decide +kernel

private def box17503_15_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram710_run0.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210325121a0a25121a093a887a575a1a251))).map Grid.toRows)
private def box17503_15_gram710_run8 : Option (Grid 11) := box17503_15_gram710_run8Rows.map Grid.ofRows
private theorem box17503_15_gram710_run8_eq : (box17503_15_gram710_run0.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210325121a0a25121a093a887a575a1a251)) = box17503_15_gram710_run8 := by decide +kernel

private def box17503_15_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram710_run8.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210))).map Grid.toRows)
private def box17503_15_gram710_run16 : Option (Grid 11) := box17503_15_gram710_run16Rows.map Grid.ofRows
private theorem box17503_15_gram710_run16_eq : (box17503_15_gram710_run8.bind (run row17503Orientation.signs 8 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210)) = box17503_15_gram710_run16 := by decide +kernel

private def box17503_15_gram710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram710_run16.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130321032512130321032512130))).map Grid.toRows)
private def box17503_15_gram710_run24 : Option (Grid 11) := box17503_15_gram710_run24Rows.map Grid.ofRows
private theorem box17503_15_gram710_run24_eq : (box17503_15_gram710_run16.bind (run row17503Orientation.signs 8 0x32512130321032512130321032512130321032512130321032512130)) = box17503_15_gram710_run24 := by decide +kernel

private def box17503_15_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram710_run24.bind (run row17503Orientation.signs 6 0x325121303210325121303210))).map Grid.toRows)
private def box17503_15_gram710_run32 : Option (Grid 11) := box17503_15_gram710_run32Rows.map Grid.ofRows
private theorem box17503_15_gram710_run32_eq : (box17503_15_gram710_run24.bind (run row17503Orientation.signs 6 0x325121303210325121303210)) = box17503_15_gram710_run32 := by decide +kernel

private theorem box17503_15_gram710_run : box17503_15_gram708_right.bind (run row17503Orientation.signs 38 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210325121a0a25121a093a887a575a1a251a94121a053a891a851a884a1a381a081) = box17503_15_gram710_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210325121a0a25121a093a887a575a1a251a94121a053a891a851a884a1a381a081 box17503_15_gram710_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210325121a0a25121a093a887a575a1a251 box17503_15_gram710_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210 box17503_15_gram710_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x32512130321032512130321032512130321032512130321032512130 box17503_15_gram710_run24_eq (box17503_15_gram710_run32_eq))))

private def box17503_15_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram710_run32 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram710_left : Option (Grid 11) := box17503_15_gram710_leftRows.map Grid.ofRows
private theorem box17503_15_gram710_left_eq : splitChild? row17503Orientation.signs box17503_15_gram710_run32 0 0 1 8 (195128340053689) false = box17503_15_gram710_left := by decide +kernel

private def box17503_15_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram710_run32 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram710_right : Option (Grid 11) := box17503_15_gram710_rightRows.map Grid.ofRows
private theorem box17503_15_gram710_right_eq : splitChild? row17503Orientation.signs box17503_15_gram710_run32 0 0 1 8 (195128340053689) true = box17503_15_gram710_right := by decide +kernel

private def box17503_15_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram710_left.bind (run row17503Orientation.signs 8 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a371837083a94387a184a192a140a1a3814381a081a25172518031502121303210))).map Grid.toRows)
private def box17503_15_gram711_run0 : Option (Grid 11) := box17503_15_gram711_run0Rows.map Grid.ofRows
private theorem box17503_15_gram711_run0_eq : (box17503_15_gram710_left.bind (run row17503Orientation.signs 8 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a371837083a94387a184a192a140a1a3814381a081a25172518031502121303210)) = box17503_15_gram711_run0 := by decide +kernel

private def box17503_15_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram711_run0.bind (run row17503Orientation.signs 8 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a371837083a94387a184a192a140a1a381))).map Grid.toRows)
private def box17503_15_gram711_run8 : Option (Grid 11) := box17503_15_gram711_run8Rows.map Grid.ofRows
private theorem box17503_15_gram711_run8_eq : (box17503_15_gram711_run0.bind (run row17503Orientation.signs 8 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a371837083a94387a184a192a140a1a381)) = box17503_15_gram711_run8 := by decide +kernel

private def box17503_15_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram711_run8.bind (run row17503Orientation.signs 8 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a3))).map Grid.toRows)
private def box17503_15_gram711_run16 : Option (Grid 11) := box17503_15_gram711_run16Rows.map Grid.ofRows
private theorem box17503_15_gram711_run16_eq : (box17503_15_gram711_run8.bind (run row17503Orientation.signs 8 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a3)) = box17503_15_gram711_run16 := by decide +kernel

private def box17503_15_gram711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram711_run16.bind (run row17503Orientation.signs 8 0x609464536592609263726072905292a1a25172513251a94121a075a8))).map Grid.toRows)
private def box17503_15_gram711_run24 : Option (Grid 11) := box17503_15_gram711_run24Rows.map Grid.ofRows
private theorem box17503_15_gram711_run24_eq : (box17503_15_gram711_run16.bind (run row17503Orientation.signs 8 0x609464536592609263726072905292a1a25172513251a94121a075a8)) = box17503_15_gram711_run24 := by decide +kernel

private def box17503_15_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram711_run24.bind (run row17503Orientation.signs 6 0x609464536592609263726072))).map Grid.toRows)
private def box17503_15_gram711_run32 : Option (Grid 11) := box17503_15_gram711_run32Rows.map Grid.ofRows
private theorem box17503_15_gram711_run32_eq : (box17503_15_gram711_run24.bind (run row17503Orientation.signs 6 0x609464536592609263726072)) = box17503_15_gram711_run32 := by decide +kernel

private theorem box17503_15_gram711_run : box17503_15_gram710_left.bind (run row17503Orientation.signs 38 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a371837083a94387a184a192a140a1a3814381a081a25172518031502121303210) = box17503_15_gram711_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a371837083a94387a184a192a140a1a3814381a081a25172518031502121303210 box17503_15_gram711_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a371837083a94387a184a192a140a1a381 box17503_15_gram711_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a3 box17503_15_gram711_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x609464536592609263726072905292a1a25172513251a94121a075a8 box17503_15_gram711_run24_eq (box17503_15_gram711_run32_eq))))

def box17503_15_gram711 : Tree 11 := .close 38 0x609464536592609263726072905292a1a25172513251a94121a075a853a851a8729692769184908497a387a371837083a94387a184a192a140a1a3814381a081a25172518031502121303210
private theorem box17503_15_gram711_checked : box17503_15_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram710_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram711_run (by decide +kernel)

private def box17503_15_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram710_right.bind (run row17503Orientation.signs 8 0x429882a77296927682a592a142a1a2517251425121a097a891a851a887a3a943a3814381a081a251803121303210))).map Grid.toRows)
private def box17503_15_gram712_run0 : Option (Grid 11) := box17503_15_gram712_run0Rows.map Grid.ofRows
private theorem box17503_15_gram712_run0_eq : (box17503_15_gram710_right.bind (run row17503Orientation.signs 8 0x429882a77296927682a592a142a1a2517251425121a097a891a851a887a3a943a3814381a081a251803121303210)) = box17503_15_gram712_run0 := by decide +kernel

private def box17503_15_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram712_run0.bind (run row17503Orientation.signs 8 0x429882a77296927682a592a142a1a2517251425121a097a891a851a887a3))).map Grid.toRows)
private def box17503_15_gram712_run8 : Option (Grid 11) := box17503_15_gram712_run8Rows.map Grid.ofRows
private theorem box17503_15_gram712_run8_eq : (box17503_15_gram712_run0.bind (run row17503Orientation.signs 8 0x429882a77296927682a592a142a1a2517251425121a097a891a851a887a3)) = box17503_15_gram712_run8 := by decide +kernel

private def box17503_15_gram712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram712_run8.bind (run row17503Orientation.signs 7 0x429882a77296927682a592a142a1))).map Grid.toRows)
private def box17503_15_gram712_run16 : Option (Grid 11) := box17503_15_gram712_run16Rows.map Grid.ofRows
private theorem box17503_15_gram712_run16_eq : (box17503_15_gram712_run8.bind (run row17503Orientation.signs 7 0x429882a77296927682a592a142a1)) = box17503_15_gram712_run16 := by decide +kernel

private theorem box17503_15_gram712_run : box17503_15_gram710_right.bind (run row17503Orientation.signs 23 0x429882a77296927682a592a142a1a2517251425121a097a891a851a887a3a943a3814381a081a251803121303210) = box17503_15_gram712_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x429882a77296927682a592a142a1a2517251425121a097a891a851a887a3a943a3814381a081a251803121303210 box17503_15_gram712_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a77296927682a592a142a1a2517251425121a097a891a851a887a3 box17503_15_gram712_run8_eq (box17503_15_gram712_run16_eq))

def box17503_15_gram712 : Tree 11 := .close 23 0x429882a77296927682a592a142a1a2517251425121a097a891a851a887a3a943a3814381a081a251803121303210
private theorem box17503_15_gram712_checked : box17503_15_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram710_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram712_run (by decide +kernel)

def box17503_15_gram710 : Tree 11 := .split 38 0x3251213032103251213032103251213032103251213032103251213032512130321032512130325121303210325121a0a25121a093a887a575a1a251a94121a053a891a851a884a1a381a081 1 8 (195128340053689) box17503_15_gram711 box17503_15_gram712
private theorem box17503_15_gram710_checked : box17503_15_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram708_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram710_run box17503_15_gram710_left_eq box17503_15_gram710_right_eq box17503_15_gram711_checked box17503_15_gram712_checked

def box17503_15_gram708 : Tree 11 := .split 31 0xa25121a0a25121a0a25121a0a25121a0a251215050a8a041403151a85198954374a154a193814381745153a891a851a891a451a475a184a154a1a381a081 8 10 (-96727131219248) box17503_15_gram709 box17503_15_gram710
private theorem box17503_15_gram708_checked : box17503_15_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram702_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram708_run box17503_15_gram708_left_eq box17503_15_gram708_right_eq box17503_15_gram709_checked box17503_15_gram710_checked

def box17503_15_gram702 : Tree 11 := .split 5 0x51a89083938184318031 1 10 (96727131219248) box17503_15_gram703 box17503_15_gram708
private theorem box17503_15_gram702_checked : box17503_15_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram696_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram702_run box17503_15_gram702_left_eq box17503_15_gram702_right_eq box17503_15_gram703_checked box17503_15_gram708_checked

def box17503_15_gram696 : Tree 11 := .split 5 0xa0414031438191a884a1 1 8 (189161105121101) box17503_15_gram697 box17503_15_gram702
private theorem box17503_15_gram696_checked : box17503_15_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram695_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram696_run box17503_15_gram696_left_eq box17503_15_gram696_right_eq box17503_15_gram697_checked box17503_15_gram702_checked

private def box17503_15_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram695_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_15_gram713_run0 : Option (Grid 11) := box17503_15_gram713_run0Rows.map Grid.ofRows
private theorem box17503_15_gram713_run0_eq : (box17503_15_gram695_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_15_gram713_run0 := by decide +kernel

private theorem box17503_15_gram713_run : box17503_15_gram695_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_15_gram713_run0 :=
  box17503_15_gram713_run0_eq

private def box17503_15_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram713_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram713_left : Option (Grid 11) := box17503_15_gram713_leftRows.map Grid.ofRows
private theorem box17503_15_gram713_left_eq : splitChild? row17503Orientation.signs box17503_15_gram713_run0 0 0 1 8 (189161105121101) false = box17503_15_gram713_left := by decide +kernel

private def box17503_15_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram713_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram713_right : Option (Grid 11) := box17503_15_gram713_rightRows.map Grid.ofRows
private theorem box17503_15_gram713_right_eq : splitChild? row17503Orientation.signs box17503_15_gram713_run0 0 0 1 8 (189161105121101) true = box17503_15_gram713_right := by decide +kernel

private def box17503_15_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram713_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031))).map Grid.toRows)
private def box17503_15_gram714_run0 : Option (Grid 11) := box17503_15_gram714_run0Rows.map Grid.ofRows
private theorem box17503_15_gram714_run0_eq : (box17503_15_gram713_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031)) = box17503_15_gram714_run0 := by decide +kernel

private def box17503_15_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram714_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram714_run8 : Option (Grid 11) := box17503_15_gram714_run8Rows.map Grid.ofRows
private theorem box17503_15_gram714_run8_eq : (box17503_15_gram714_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram714_run8 := by decide +kernel

private theorem box17503_15_gram714_run : box17503_15_gram713_left.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031) = box17503_15_gram714_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031 box17503_15_gram714_run0_eq (box17503_15_gram714_run8_eq)

private def box17503_15_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram714_run8 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram714_left : Option (Grid 11) := box17503_15_gram714_leftRows.map Grid.ofRows
private theorem box17503_15_gram714_left_eq : splitChild? row17503Orientation.signs box17503_15_gram714_run8 0 0 1 10 (96727131219248) false = box17503_15_gram714_left := by decide +kernel

private def box17503_15_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram714_run8 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram714_right : Option (Grid 11) := box17503_15_gram714_rightRows.map Grid.ofRows
private theorem box17503_15_gram714_right_eq : splitChild? row17503Orientation.signs box17503_15_gram714_run8 0 0 1 10 (96727131219248) true = box17503_15_gram714_right := by decide +kernel

private def box17503_15_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram714_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a051a8918475a184a1a081))).map Grid.toRows)
private def box17503_15_gram715_run0 : Option (Grid 11) := box17503_15_gram715_run0Rows.map Grid.ofRows
private theorem box17503_15_gram715_run0_eq : (box17503_15_gram714_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a051a8918475a184a1a081)) = box17503_15_gram715_run0 := by decide +kernel

private def box17503_15_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram715_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981))).map Grid.toRows)
private def box17503_15_gram715_run8 : Option (Grid 11) := box17503_15_gram715_run8Rows.map Grid.ofRows
private theorem box17503_15_gram715_run8_eq : (box17503_15_gram715_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981)) = box17503_15_gram715_run8 := by decide +kernel

private def box17503_15_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram715_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_15_gram715_run16 : Option (Grid 11) := box17503_15_gram715_run16Rows.map Grid.ofRows
private theorem box17503_15_gram715_run16_eq : (box17503_15_gram715_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_15_gram715_run16 := by decide +kernel

private theorem box17503_15_gram715_run : box17503_15_gram714_left.bind (run row17503Orientation.signs 17 0x21a7219772969276a285976297a192a1a981725182a021a051a8918475a184a1a081) = box17503_15_gram715_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a285976297a192a1a981725182a021a051a8918475a184a1a081 box17503_15_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a285976297a192a1a981 box17503_15_gram715_run8_eq (box17503_15_gram715_run16_eq))

def box17503_15_gram715 : Tree 11 := .close 17 0x21a7219772969276a285976297a192a1a981725182a021a051a8918475a184a1a081
private theorem box17503_15_gram715_checked : box17503_15_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram714_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram715_run (by decide +kernel)

private def box17503_15_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram714_right.bind (run row17503Orientation.signs 8 0x92a1a271a251a921512021a921a772969276a28597a192a17251a94182a021a091a851a850a8a285918475a184a1a08182a0))).map Grid.toRows)
private def box17503_15_gram716_run0 : Option (Grid 11) := box17503_15_gram716_run0Rows.map Grid.ofRows
private theorem box17503_15_gram716_run0_eq : (box17503_15_gram714_right.bind (run row17503Orientation.signs 8 0x92a1a271a251a921512021a921a772969276a28597a192a17251a94182a021a091a851a850a8a285918475a184a1a08182a0)) = box17503_15_gram716_run0 := by decide +kernel

private def box17503_15_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram716_run0.bind (run row17503Orientation.signs 8 0x92a1a271a251a921512021a921a772969276a28597a192a17251a94182a021a091a8))).map Grid.toRows)
private def box17503_15_gram716_run8 : Option (Grid 11) := box17503_15_gram716_run8Rows.map Grid.ofRows
private theorem box17503_15_gram716_run8_eq : (box17503_15_gram716_run0.bind (run row17503Orientation.signs 8 0x92a1a271a251a921512021a921a772969276a28597a192a17251a94182a021a091a8)) = box17503_15_gram716_run8 := by decide +kernel

private def box17503_15_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram716_run8.bind (run row17503Orientation.signs 8 0x92a1a271a251a921512021a921a772969276))).map Grid.toRows)
private def box17503_15_gram716_run16 : Option (Grid 11) := box17503_15_gram716_run16Rows.map Grid.ofRows
private theorem box17503_15_gram716_run16_eq : (box17503_15_gram716_run8.bind (run row17503Orientation.signs 8 0x92a1a271a251a921512021a921a772969276)) = box17503_15_gram716_run16 := by decide +kernel

private def box17503_15_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram716_run16.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_15_gram716_run24 : Option (Grid 11) := box17503_15_gram716_run24Rows.map Grid.ofRows
private theorem box17503_15_gram716_run24_eq : (box17503_15_gram716_run16.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_15_gram716_run24 := by decide +kernel

private theorem box17503_15_gram716_run : box17503_15_gram714_right.bind (run row17503Orientation.signs 25 0x92a1a271a251a921512021a921a772969276a28597a192a17251a94182a021a091a851a850a8a285918475a184a1a08182a0) = box17503_15_gram716_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x92a1a271a251a921512021a921a772969276a28597a192a17251a94182a021a091a851a850a8a285918475a184a1a08182a0 box17503_15_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x92a1a271a251a921512021a921a772969276a28597a192a17251a94182a021a091a8 box17503_15_gram716_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a271a251a921512021a921a772969276 box17503_15_gram716_run16_eq (box17503_15_gram716_run24_eq)))

def box17503_15_gram716 : Tree 11 := .close 25 0x92a1a271a251a921512021a921a772969276a28597a192a17251a94182a021a091a851a850a8a285918475a184a1a08182a0
private theorem box17503_15_gram716_checked : box17503_15_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram714_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram716_run (by decide +kernel)

def box17503_15_gram714 : Tree 11 := .split 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031 1 10 (96727131219248) box17503_15_gram715 box17503_15_gram716
private theorem box17503_15_gram714_checked : box17503_15_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram713_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram714_run box17503_15_gram714_left_eq box17503_15_gram714_right_eq box17503_15_gram715_checked box17503_15_gram716_checked

private def box17503_15_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram713_right.bind (run row17503Orientation.signs 8 0x745154a190a1a251a9419041215091a851a850a840a1a0818031))).map Grid.toRows)
private def box17503_15_gram717_run0 : Option (Grid 11) := box17503_15_gram717_run0Rows.map Grid.ofRows
private theorem box17503_15_gram717_run0_eq : (box17503_15_gram713_right.bind (run row17503Orientation.signs 8 0x745154a190a1a251a9419041215091a851a850a840a1a0818031)) = box17503_15_gram717_run0 := by decide +kernel

private def box17503_15_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram717_run0.bind (run row17503Orientation.signs 5 0x745154a190a1a251a941))).map Grid.toRows)
private def box17503_15_gram717_run8 : Option (Grid 11) := box17503_15_gram717_run8Rows.map Grid.ofRows
private theorem box17503_15_gram717_run8_eq : (box17503_15_gram717_run0.bind (run row17503Orientation.signs 5 0x745154a190a1a251a941)) = box17503_15_gram717_run8 := by decide +kernel

private theorem box17503_15_gram717_run : box17503_15_gram713_right.bind (run row17503Orientation.signs 13 0x745154a190a1a251a9419041215091a851a850a840a1a0818031) = box17503_15_gram717_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x745154a190a1a251a9419041215091a851a850a840a1a0818031 box17503_15_gram717_run0_eq (box17503_15_gram717_run8_eq)

private def box17503_15_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram717_run8 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram717_left : Option (Grid 11) := box17503_15_gram717_leftRows.map Grid.ofRows
private theorem box17503_15_gram717_left_eq : splitChild? row17503Orientation.signs box17503_15_gram717_run8 0 0 1 10 (96727131219248) false = box17503_15_gram717_left := by decide +kernel

private def box17503_15_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram717_run8 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram717_right : Option (Grid 11) := box17503_15_gram717_rightRows.map Grid.ofRows
private theorem box17503_15_gram717_right_eq : splitChild? row17503Orientation.signs box17503_15_gram717_run8 0 0 1 10 (96727131219248) true = box17503_15_gram717_right := by decide +kernel

private def box17503_15_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram717_left.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a175a154a14381a251a94121a053a851a850a8918484a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram718_run0 : Option (Grid 11) := box17503_15_gram718_run0Rows.map Grid.ofRows
private theorem box17503_15_gram718_run0_eq : (box17503_15_gram717_left.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a175a154a14381a251a94121a053a851a850a8918484a140a1a381a081a25121a0)) = box17503_15_gram718_run0 := by decide +kernel

private def box17503_15_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram718_run0.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a175a154a14381a251a94121a053a851a8))).map Grid.toRows)
private def box17503_15_gram718_run8 : Option (Grid 11) := box17503_15_gram718_run8Rows.map Grid.ofRows
private theorem box17503_15_gram718_run8_eq : (box17503_15_gram718_run0.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a175a154a14381a251a94121a053a851a8)) = box17503_15_gram718_run8 := by decide +kernel

private def box17503_15_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram718_run8.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a1))).map Grid.toRows)
private def box17503_15_gram718_run16 : Option (Grid 11) := box17503_15_gram718_run16Rows.map Grid.ofRows
private theorem box17503_15_gram718_run16_eq : (box17503_15_gram718_run8.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a1)) = box17503_15_gram718_run16 := by decide +kernel

private def box17503_15_gram718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram718_run16.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1))).map Grid.toRows)
private def box17503_15_gram718_run24 : Option (Grid 11) := box17503_15_gram718_run24Rows.map Grid.ofRows
private theorem box17503_15_gram718_run24_eq : (box17503_15_gram718_run16.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1)) = box17503_15_gram718_run24 := by decide +kernel

private def box17503_15_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram718_run24.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a0849040989276917297629052))).map Grid.toRows)
private def box17503_15_gram718_run32 : Option (Grid 11) := box17503_15_gram718_run32Rows.map Grid.ofRows
private theorem box17503_15_gram718_run32_eq : (box17503_15_gram718_run24.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041502121a0849040989276917297629052)) = box17503_15_gram718_run32 := by decide +kernel

private def box17503_15_gram718_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram718_run32.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041))).map Grid.toRows)
private def box17503_15_gram718_run40 : Option (Grid 11) := box17503_15_gram718_run40Rows.map Grid.ofRows
private theorem box17503_15_gram718_run40_eq : (box17503_15_gram718_run32.bind (run row17503Orientation.signs 8 0x5420421021a950a840989276918490a2905297a1a941a041)) = box17503_15_gram718_run40 := by decide +kernel

private def box17503_15_gram718_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram718_run40.bind (run row17503Orientation.signs 4 0x5420421021a950a8))).map Grid.toRows)
private def box17503_15_gram718_run48 : Option (Grid 11) := box17503_15_gram718_run48Rows.map Grid.ofRows
private theorem box17503_15_gram718_run48_eq : (box17503_15_gram718_run40.bind (run row17503Orientation.signs 4 0x5420421021a950a8)) = box17503_15_gram718_run48 := by decide +kernel

private theorem box17503_15_gram718_run : box17503_15_gram717_left.bind (run row17503Orientation.signs 52 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a175a154a14381a251a94121a053a851a850a8918484a140a1a381a081a25121a0) = box17503_15_gram718_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a175a154a14381a251a94121a053a851a850a8918484a140a1a381a081a25121a0 box17503_15_gram718_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a175a154a14381a251a94121a053a851a8 box17503_15_gram718_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a1 box17503_15_gram718_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1 box17503_15_gram718_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x5420421021a950a840989276918490a2905297a1a941a041502121a0849040989276917297629052 box17503_15_gram718_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x5420421021a950a840989276918490a2905297a1a941a041 box17503_15_gram718_run40_eq (box17503_15_gram718_run48_eq))))))

def box17503_15_gram718 : Tree 11 := .close 52 0x5420421021a950a840989276918490a2905297a1a941a041502121a084904098927691729762905292a1a2517251502121a07296927692a1a251725121a09543a25121a0938497a175a154a14381a251a94121a053a851a850a8918484a140a1a381a081a25121a0
private theorem box17503_15_gram718_checked : box17503_15_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram717_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram718_run (by decide +kernel)

private def box17503_15_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram717_right.bind (run row17503Orientation.signs 8 0xa25121a087a575a14381a25121a074a1a081))).map Grid.toRows)
private def box17503_15_gram719_run0 : Option (Grid 11) := box17503_15_gram719_run0Rows.map Grid.ofRows
private theorem box17503_15_gram719_run0_eq : (box17503_15_gram717_right.bind (run row17503Orientation.signs 8 0xa25121a087a575a14381a25121a074a1a081)) = box17503_15_gram719_run0 := by decide +kernel

private def box17503_15_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram719_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_15_gram719_run8 : Option (Grid 11) := box17503_15_gram719_run8Rows.map Grid.ofRows
private theorem box17503_15_gram719_run8_eq : (box17503_15_gram719_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_15_gram719_run8 := by decide +kernel

private theorem box17503_15_gram719_run : box17503_15_gram717_right.bind (run row17503Orientation.signs 9 0xa25121a087a575a14381a25121a074a1a081) = box17503_15_gram719_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa25121a087a575a14381a25121a074a1a081 box17503_15_gram719_run0_eq (box17503_15_gram719_run8_eq)

private def box17503_15_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram719_run8 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram719_left : Option (Grid 11) := box17503_15_gram719_leftRows.map Grid.ofRows
private theorem box17503_15_gram719_left_eq : splitChild? row17503Orientation.signs box17503_15_gram719_run8 0 0 8 10 (-84448490776068) false = box17503_15_gram719_left := by decide +kernel

private def box17503_15_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram719_run8 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram719_right : Option (Grid 11) := box17503_15_gram719_rightRows.map Grid.ofRows
private theorem box17503_15_gram719_right_eq : splitChild? row17503Orientation.signs box17503_15_gram719_run8 0 0 8 10 (-84448490776068) true = box17503_15_gram719_right := by decide +kernel

private def box17503_15_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram719_left.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a154a14381a251a94121a053a891a851a89384918487a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram720_run0 : Option (Grid 11) := box17503_15_gram720_run0Rows.map Grid.ofRows
private theorem box17503_15_gram720_run0_eq : (box17503_15_gram719_left.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a154a14381a251a94121a053a891a851a89384918487a184a1a381a081a25121a0)) = box17503_15_gram720_run0 := by decide +kernel

private def box17503_15_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram720_run0.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a154a14381a251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_15_gram720_run8 : Option (Grid 11) := box17503_15_gram720_run8Rows.map Grid.ofRows
private theorem box17503_15_gram720_run8_eq : (box17503_15_gram720_run0.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a154a14381a251a94121a053a891a851a8)) = box17503_15_gram720_run8 := by decide +kernel

private def box17503_15_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram720_run8.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a1))).map Grid.toRows)
private def box17503_15_gram720_run16 : Option (Grid 11) := box17503_15_gram720_run16Rows.map Grid.ofRows
private theorem box17503_15_gram720_run16_eq : (box17503_15_gram720_run8.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a1)) = box17503_15_gram720_run16 := by decide +kernel

private def box17503_15_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram720_run16.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a072969276))).map Grid.toRows)
private def box17503_15_gram720_run24 : Option (Grid 11) := box17503_15_gram720_run24Rows.map Grid.ofRows
private theorem box17503_15_gram720_run24_eq : (box17503_15_gram720_run16.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a072969276)) = box17503_15_gram720_run24 := by decide +kernel

private def box17503_15_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram720_run24.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497))).map Grid.toRows)
private def box17503_15_gram720_run32 : Option (Grid 11) := box17503_15_gram720_run32Rows.map Grid.ofRows
private theorem box17503_15_gram720_run32_eq : (box17503_15_gram720_run24.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497)) = box17503_15_gram720_run32 := by decide +kernel

private def box17503_15_gram720_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram720_run32.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a25121309276))).map Grid.toRows)
private def box17503_15_gram720_run40 : Option (Grid 11) := box17503_15_gram720_run40Rows.map Grid.ofRows
private theorem box17503_15_gram720_run40_eq : (box17503_15_gram720_run32.bind (run row17503Orientation.signs 8 0x321032a821a8a285829482544293924342a1a25121309276)) = box17503_15_gram720_run40 := by decide +kernel

private def box17503_15_gram720_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram720_run40.bind (run row17503Orientation.signs 4 0x321032a821a8a285))).map Grid.toRows)
private def box17503_15_gram720_run48 : Option (Grid 11) := box17503_15_gram720_run48Rows.map Grid.ofRows
private theorem box17503_15_gram720_run48_eq : (box17503_15_gram720_run40.bind (run row17503Orientation.signs 4 0x321032a821a8a285)) = box17503_15_gram720_run48 := by decide +kernel

private theorem box17503_15_gram720_run : box17503_15_gram719_left.bind (run row17503Orientation.signs 52 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a154a14381a251a94121a053a891a851a89384918487a184a1a381a081a25121a0) = box17503_15_gram720_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a154a14381a251a94121a053a891a851a89384918487a184a1a381a081a25121a0 box17503_15_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a154a14381a251a94121a053a891a851a8 box17503_15_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a1 box17503_15_gram720_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a072969276 box17503_15_gram720_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497 box17503_15_gram720_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a821a8a285829482544293924342a1a25121309276 box17503_15_gram720_run40_eq (box17503_15_gram720_run48_eq))))))

def box17503_15_gram720 : Tree 11 := .close 52 0x321032a821a8a285829482544293924342a1a2512130927632544293725132109276427621a06497976292a1a2517251425121a07296927692a1a251725121a097a893a897a175a154a14381a251a94121a053a891a851a89384918487a184a1a381a081a25121a0
private theorem box17503_15_gram720_checked : box17503_15_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram719_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram720_run (by decide +kernel)

private def box17503_15_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram719_right.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251a941502121a053a891a851a850a893849184908484a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram721_run0 : Option (Grid 11) := box17503_15_gram721_run0Rows.map Grid.ofRows
private theorem box17503_15_gram721_run0_eq : (box17503_15_gram719_right.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251a941502121a053a891a851a850a893849184908484a140a1a381a081a25121a0)) = box17503_15_gram721_run0 := by decide +kernel

private def box17503_15_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram721_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251a941502121a053a891a851a850a89384))).map Grid.toRows)
private def box17503_15_gram721_run8 : Option (Grid 11) := box17503_15_gram721_run8Rows.map Grid.ofRows
private theorem box17503_15_gram721_run8_eq : (box17503_15_gram721_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251a941502121a053a891a851a850a89384)) = box17503_15_gram721_run8 := by decide +kernel

private def box17503_15_gram721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram721_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251))).map Grid.toRows)
private def box17503_15_gram721_run16 : Option (Grid 11) := box17503_15_gram721_run16Rows.map Grid.ofRows
private theorem box17503_15_gram721_run16_eq : (box17503_15_gram721_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251)) = box17503_15_gram721_run16 := by decide +kernel

private def box17503_15_gram721_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram721_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a87296))).map Grid.toRows)
private def box17503_15_gram721_run24 : Option (Grid 11) := box17503_15_gram721_run24Rows.map Grid.ofRows
private theorem box17503_15_gram721_run24_eq : (box17503_15_gram721_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a87296)) = box17503_15_gram721_run24 := by decide +kernel

private def box17503_15_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram721_run24.bind (run row17503Orientation.signs 3 0x907370929762))).map Grid.toRows)
private def box17503_15_gram721_run32 : Option (Grid 11) := box17503_15_gram721_run32Rows.map Grid.ofRows
private theorem box17503_15_gram721_run32_eq : (box17503_15_gram721_run24.bind (run row17503Orientation.signs 3 0x907370929762)) = box17503_15_gram721_run32 := by decide +kernel

private theorem box17503_15_gram721_run : box17503_15_gram719_right.bind (run row17503Orientation.signs 35 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251a941502121a053a891a851a850a893849184908484a140a1a381a081a25121a0) = box17503_15_gram721_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251a941502121a053a891a851a850a893849184908484a140a1a381a081a25121a0 box17503_15_gram721_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251a941502121a053a891a851a850a89384 box17503_15_gram721_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251 box17503_15_gram721_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x907370929762905292a1a271a251725121a093a87296 box17503_15_gram721_run24_eq (box17503_15_gram721_run32_eq))))

def box17503_15_gram721 : Tree 11 := .close 35 0x907370929762905292a1a271a251725121a093a872969276954397a175a154a192a1a2517251a941502121a053a891a851a850a893849184908484a140a1a381a081a25121a0
private theorem box17503_15_gram721_checked : box17503_15_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram719_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram721_run (by decide +kernel)

def box17503_15_gram719 : Tree 11 := .split 9 0xa25121a087a575a14381a25121a074a1a081 8 10 (-84448490776068) box17503_15_gram720 box17503_15_gram721
private theorem box17503_15_gram719_checked : box17503_15_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram717_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram719_run box17503_15_gram719_left_eq box17503_15_gram719_right_eq box17503_15_gram720_checked box17503_15_gram721_checked

def box17503_15_gram717 : Tree 11 := .split 13 0x745154a190a1a251a9419041215091a851a850a840a1a0818031 1 10 (96727131219248) box17503_15_gram718 box17503_15_gram719
private theorem box17503_15_gram717_checked : box17503_15_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram713_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram717_run box17503_15_gram717_left_eq box17503_15_gram717_right_eq box17503_15_gram718_checked box17503_15_gram719_checked

def box17503_15_gram713 : Tree 11 := .split 2 0xa031a381 1 8 (189161105121101) box17503_15_gram714 box17503_15_gram717
private theorem box17503_15_gram713_checked : box17503_15_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram695_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram713_run box17503_15_gram713_left_eq box17503_15_gram713_right_eq box17503_15_gram714_checked box17503_15_gram717_checked

def box17503_15_gram695 : Tree 11 := .split 1 0x51a4 8 10 (-90587810997658) box17503_15_gram696 box17503_15_gram713
theorem box17503_15_gram695_checked : box17503_15_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram679_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram695_run box17503_15_gram695_left_eq box17503_15_gram695_right_eq box17503_15_gram696_checked box17503_15_gram713_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
