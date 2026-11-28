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
private def box17503_13_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1062_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_13_gram1080_run0 : Option (Grid 11) := box17503_13_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1080_run0_eq : (box17503_13_gram1062_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_13_gram1080_run0 := by decide +kernel

private theorem box17503_13_gram1080_run : box17503_13_gram1062_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_13_gram1080_run0 :=
  box17503_13_gram1080_run0_eq

private def box17503_13_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1080_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1080_left : Option (Grid 11) := box17503_13_gram1080_leftRows.map Grid.ofRows
private theorem box17503_13_gram1080_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1080_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1080_left := by decide +kernel

private def box17503_13_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1080_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1080_right : Option (Grid 11) := box17503_13_gram1080_rightRows.map Grid.ofRows
private theorem box17503_13_gram1080_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1080_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1080_right := by decide +kernel

private def box17503_13_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1080_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_13_gram1081_run0 : Option (Grid 11) := box17503_13_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1081_run0_eq : (box17503_13_gram1080_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_13_gram1081_run0 := by decide +kernel

private theorem box17503_13_gram1081_run : box17503_13_gram1080_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_13_gram1081_run0 :=
  box17503_13_gram1081_run0_eq

private def box17503_13_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1081_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1081_left : Option (Grid 11) := box17503_13_gram1081_leftRows.map Grid.ofRows
private theorem box17503_13_gram1081_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1081_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1081_left := by decide +kernel

private def box17503_13_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1081_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1081_right : Option (Grid 11) := box17503_13_gram1081_rightRows.map Grid.ofRows
private theorem box17503_13_gram1081_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1081_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1081_right := by decide +kernel

private def box17503_13_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1081_left.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram1082_run0 : Option (Grid 11) := box17503_13_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1082_run0_eq : (box17503_13_gram1081_left.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a8918484a1a0818031)) = box17503_13_gram1082_run0 := by decide +kernel

private def box17503_13_gram1082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1082_run0.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a9809084954354a190a1a98143814081a251))).map Grid.toRows)
private def box17503_13_gram1082_run8 : Option (Grid 11) := box17503_13_gram1082_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1082_run8_eq : (box17503_13_gram1082_run0.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a9809084954354a190a1a98143814081a251)) = box17503_13_gram1082_run8 := by decide +kernel

private def box17503_13_gram1082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1082_run8.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a980))).map Grid.toRows)
private def box17503_13_gram1082_run16 : Option (Grid 11) := box17503_13_gram1082_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1082_run16_eq : (box17503_13_gram1082_run8.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a980)) = box17503_13_gram1082_run16 := by decide +kernel

private def box17503_13_gram1082_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1082_run16.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0))).map Grid.toRows)
private def box17503_13_gram1082_run24 : Option (Grid 11) := box17503_13_gram1082_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1082_run24_eq : (box17503_13_gram1082_run16.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0)) = box17503_13_gram1082_run24 := by decide +kernel

private def box17503_13_gram1082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1082_run24.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1))).map Grid.toRows)
private def box17503_13_gram1082_run32 : Option (Grid 11) := box17503_13_gram1082_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1082_run32_eq : (box17503_13_gram1082_run24.bind (run row17503Orientation.signs 8 0xa941a92191402140a92042984098927690a297a192a1)) = box17503_13_gram1082_run32 := by decide +kernel

private def box17503_13_gram1082_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1082_run32.bind (run row17503Orientation.signs 3 0xa941a9219140))).map Grid.toRows)
private def box17503_13_gram1082_run40 : Option (Grid 11) := box17503_13_gram1082_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1082_run40_eq : (box17503_13_gram1082_run32.bind (run row17503Orientation.signs 3 0xa941a9219140)) = box17503_13_gram1082_run40 := by decide +kernel

private theorem box17503_13_gram1082_run : box17503_13_gram1081_left.bind (run row17503Orientation.signs 43 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a8918484a1a0818031) = box17503_13_gram1082_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a8918484a1a0818031 box17503_13_gram1082_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a9809084954354a190a1a98143814081a251 box17503_13_gram1082_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a980 box17503_13_gram1082_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0 box17503_13_gram1082_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa941a92191402140a92042984098927690a297a192a1 box17503_13_gram1082_run32_eq (box17503_13_gram1082_run40_eq)))))

def box17503_13_gram1082 : Tree 11 := .close 43 0xa941a92191402140a92042984098927690a297a192a1a941918091a2905292a172a142a121a0a28591a2425182a021a0a28582a0a9809084954354a190a1a98143814081a251215053a851a850a8918484a1a0818031
private theorem box17503_13_gram1082_checked : box17503_13_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1081_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1082_run (by decide +kernel)

private def box17503_13_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1081_right.bind (run row17503Orientation.signs 8 0xa25121a0a25151a890a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram1083_run0 : Option (Grid 11) := box17503_13_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1083_run0_eq : (box17503_13_gram1081_right.bind (run row17503Orientation.signs 8 0xa25121a0a25151a890a1a981a0818031)) = box17503_13_gram1083_run0 := by decide +kernel

private theorem box17503_13_gram1083_run : box17503_13_gram1081_right.bind (run row17503Orientation.signs 8 0xa25121a0a25151a890a1a981a0818031) = box17503_13_gram1083_run0 :=
  box17503_13_gram1083_run0_eq

private def box17503_13_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1083_run0 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram1083_left : Option (Grid 11) := box17503_13_gram1083_leftRows.map Grid.ofRows
private theorem box17503_13_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1083_run0 0 0 8 10 (-107402298732383) false = box17503_13_gram1083_left := by decide +kernel

private def box17503_13_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1083_run0 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram1083_right : Option (Grid 11) := box17503_13_gram1083_rightRows.map Grid.ofRows
private theorem box17503_13_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1083_run0 0 0 8 10 (-107402298732383) true = box17503_13_gram1083_right := by decide +kernel

private def box17503_13_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1083_left.bind (run row17503Orientation.signs 6 0xa25121a051a887a3a381a081))).map Grid.toRows)
private def box17503_13_gram1084_run0 : Option (Grid 11) := box17503_13_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1084_run0_eq : (box17503_13_gram1083_left.bind (run row17503Orientation.signs 6 0xa25121a051a887a3a381a081)) = box17503_13_gram1084_run0 := by decide +kernel

private theorem box17503_13_gram1084_run : box17503_13_gram1083_left.bind (run row17503Orientation.signs 6 0xa25121a051a887a3a381a081) = box17503_13_gram1084_run0 :=
  box17503_13_gram1084_run0_eq

private def box17503_13_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1084_run0 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1084_left : Option (Grid 11) := box17503_13_gram1084_leftRows.map Grid.ofRows
private theorem box17503_13_gram1084_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1084_run0 0 0 1 10 (107402298732381) false = box17503_13_gram1084_left := by decide +kernel

private def box17503_13_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1084_run0 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1084_right : Option (Grid 11) := box17503_13_gram1084_rightRows.map Grid.ofRows
private theorem box17503_13_gram1084_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1084_run0 0 0 1 10 (107402298732381) true = box17503_13_gram1084_right := by decide +kernel

private def box17503_13_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1084_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a89184718387a175a184a1a081))).map Grid.toRows)
private def box17503_13_gram1085_run0 : Option (Grid 11) := box17503_13_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1085_run0_eq : (box17503_13_gram1084_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a89184718387a175a184a1a081)) = box17503_13_gram1085_run0 := by decide +kernel

private def box17503_13_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1085_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a2517251a941))).map Grid.toRows)
private def box17503_13_gram1085_run8 : Option (Grid 11) := box17503_13_gram1085_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1085_run8_eq : (box17503_13_gram1085_run0.bind (run row17503Orientation.signs 6 0x927697a192a1a2517251a941)) = box17503_13_gram1085_run8 := by decide +kernel

private theorem box17503_13_gram1085_run : box17503_13_gram1084_left.bind (run row17503Orientation.signs 14 0x927697a192a1a2517251a94121a051a89184718387a175a184a1a081) = box17503_13_gram1085_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a1a2517251a94121a051a89184718387a175a184a1a081 box17503_13_gram1085_run0_eq (box17503_13_gram1085_run8_eq)

def box17503_13_gram1085 : Tree 11 := .close 14 0x927697a192a1a2517251a94121a051a89184718387a175a184a1a081
private theorem box17503_13_gram1085_checked : box17503_13_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1084_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1085_run (by decide +kernel)

private def box17503_13_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1084_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081))).map Grid.toRows)
private def box17503_13_gram1086_run0 : Option (Grid 11) := box17503_13_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1086_run0_eq : (box17503_13_gram1084_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081)) = box17503_13_gram1086_run0 := by decide +kernel

private def box17503_13_gram1086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1086_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a0))).map Grid.toRows)
private def box17503_13_gram1086_run8 : Option (Grid 11) := box17503_13_gram1086_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1086_run8_eq : (box17503_13_gram1086_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a0)) = box17503_13_gram1086_run8 := by decide +kernel

private def box17503_13_gram1086_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1086_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_13_gram1086_run16 : Option (Grid 11) := box17503_13_gram1086_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1086_run16_eq : (box17503_13_gram1086_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_13_gram1086_run16 := by decide +kernel

private theorem box17503_13_gram1086_run : box17503_13_gram1084_right.bind (run row17503Orientation.signs 18 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081) = box17503_13_gram1086_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081 box17503_13_gram1086_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9927697a19381a2517251a94121a0 box17503_13_gram1086_run8_eq (box17503_13_gram1086_run16_eq))

def box17503_13_gram1086 : Tree 11 := .close 18 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081
private theorem box17503_13_gram1086_checked : box17503_13_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1084_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1086_run (by decide +kernel)

def box17503_13_gram1084 : Tree 11 := .split 6 0xa25121a051a887a3a381a081 1 10 (107402298732381) box17503_13_gram1085 box17503_13_gram1086
private theorem box17503_13_gram1084_checked : box17503_13_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1083_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1084_run box17503_13_gram1084_left_eq box17503_13_gram1084_right_eq box17503_13_gram1085_checked box17503_13_gram1086_checked

private def box17503_13_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1083_right.bind (run row17503Orientation.signs 8 0xa285954375a154a19381438182a091a851a850a8a285918487a384a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1087_run0 : Option (Grid 11) := box17503_13_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1087_run0_eq : (box17503_13_gram1083_right.bind (run row17503Orientation.signs 8 0xa285954375a154a19381438182a091a851a850a8a285918487a384a1a381a08182a0)) = box17503_13_gram1087_run0 := by decide +kernel

private def box17503_13_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1087_run0.bind (run row17503Orientation.signs 8 0xa285954375a154a19381438182a091a851a8))).map Grid.toRows)
private def box17503_13_gram1087_run8 : Option (Grid 11) := box17503_13_gram1087_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1087_run8_eq : (box17503_13_gram1087_run0.bind (run row17503Orientation.signs 8 0xa285954375a154a19381438182a091a851a8)) = box17503_13_gram1087_run8 := by decide +kernel

private def box17503_13_gram1087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1087_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram1087_run16 : Option (Grid 11) := box17503_13_gram1087_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1087_run16_eq : (box17503_13_gram1087_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram1087_run16 := by decide +kernel

private theorem box17503_13_gram1087_run : box17503_13_gram1083_right.bind (run row17503Orientation.signs 17 0xa285954375a154a19381438182a091a851a850a8a285918487a384a1a381a08182a0) = box17503_13_gram1087_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285954375a154a19381438182a091a851a850a8a285918487a384a1a381a08182a0 box17503_13_gram1087_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285954375a154a19381438182a091a851a8 box17503_13_gram1087_run8_eq (box17503_13_gram1087_run16_eq))

private def box17503_13_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1087_run16 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1087_left : Option (Grid 11) := box17503_13_gram1087_leftRows.map Grid.ofRows
private theorem box17503_13_gram1087_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1087_run16 0 0 1 10 (107402298732381) false = box17503_13_gram1087_left := by decide +kernel

private def box17503_13_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1087_run16 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1087_right : Option (Grid 11) := box17503_13_gram1087_rightRows.map Grid.ofRows
private theorem box17503_13_gram1087_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1087_run16 0 0 1 10 (107402298732381) true = box17503_13_gram1087_right := by decide +kernel

private def box17503_13_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1087_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a251a941a92121a0a92051a8927691849084905297a184a192a140a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_13_gram1088_run0 : Option (Grid 11) := box17503_13_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1088_run0_eq : (box17503_13_gram1087_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a251a941a92121a0a92051a8927691849084905297a184a192a140a1a081a2517251a94121a0)) = box17503_13_gram1088_run0 := by decide +kernel

private def box17503_13_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1088_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a251a941a92121a0a92051a8927691849084905297a1))).map Grid.toRows)
private def box17503_13_gram1088_run8 : Option (Grid 11) := box17503_13_gram1088_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1088_run8_eq : (box17503_13_gram1088_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a251a941a92121a0a92051a8927691849084905297a1)) = box17503_13_gram1088_run8 := by decide +kernel

private def box17503_13_gram1088_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1088_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1a251a941a921))).map Grid.toRows)
private def box17503_13_gram1088_run16 : Option (Grid 11) := box17503_13_gram1088_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1088_run16_eq : (box17503_13_gram1088_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1a251a941a921)) = box17503_13_gram1088_run16 := by decide +kernel

private theorem box17503_13_gram1088_run : box17503_13_gram1087_left.bind (run row17503Orientation.signs 23 0x90a2a092905292a1a251a941a92121a0a92051a8927691849084905297a184a192a140a1a081a2517251a94121a0) = box17503_13_gram1088_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a092905292a1a251a941a92121a0a92051a8927691849084905297a184a192a140a1a081a2517251a94121a0 box17503_13_gram1088_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a092905292a1a251a941a92121a0a92051a8927691849084905297a1 box17503_13_gram1088_run8_eq (box17503_13_gram1088_run16_eq))

def box17503_13_gram1088 : Tree 11 := .close 23 0x90a2a092905292a1a251a941a92121a0a92051a8927691849084905297a184a192a140a1a081a2517251a94121a0
private theorem box17503_13_gram1088_checked : box17503_13_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1087_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1088_run (by decide +kernel)

private def box17503_13_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1087_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a89184718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram1089_run0 : Option (Grid 11) := box17503_13_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1089_run0_eq : (box17503_13_gram1087_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a89184718387a184a1a081)) = box17503_13_gram1089_run0 := by decide +kernel

private def box17503_13_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1089_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a941))).map Grid.toRows)
private def box17503_13_gram1089_run8 : Option (Grid 11) := box17503_13_gram1089_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1089_run8_eq : (box17503_13_gram1089_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a941)) = box17503_13_gram1089_run8 := by decide +kernel

private def box17503_13_gram1089_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1089_run8.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_13_gram1089_run16 : Option (Grid 11) := box17503_13_gram1089_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1089_run16_eq : (box17503_13_gram1089_run8.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_13_gram1089_run16 := by decide +kernel

private theorem box17503_13_gram1089_run : box17503_13_gram1087_right.bind (run row17503Orientation.signs 18 0x21a7219772969276976297a192a1a2517251a94121a091a851a89184718387a184a1a081) = box17503_13_gram1089_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276976297a192a1a2517251a94121a091a851a89184718387a184a1a081 box17503_13_gram1089_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276976297a192a1a2517251a941 box17503_13_gram1089_run8_eq (box17503_13_gram1089_run16_eq))

def box17503_13_gram1089 : Tree 11 := .close 18 0x21a7219772969276976297a192a1a2517251a94121a091a851a89184718387a184a1a081
private theorem box17503_13_gram1089_checked : box17503_13_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1087_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1089_run (by decide +kernel)

def box17503_13_gram1087 : Tree 11 := .split 17 0xa285954375a154a19381438182a091a851a850a8a285918487a384a1a381a08182a0 1 10 (107402298732381) box17503_13_gram1088 box17503_13_gram1089
private theorem box17503_13_gram1087_checked : box17503_13_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1083_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1087_run box17503_13_gram1087_left_eq box17503_13_gram1087_right_eq box17503_13_gram1088_checked box17503_13_gram1089_checked

def box17503_13_gram1083 : Tree 11 := .split 8 0xa25121a0a25151a890a1a981a0818031 8 10 (-107402298732383) box17503_13_gram1084 box17503_13_gram1087
private theorem box17503_13_gram1083_checked : box17503_13_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1081_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1083_run box17503_13_gram1083_left_eq box17503_13_gram1083_right_eq box17503_13_gram1084_checked box17503_13_gram1087_checked

def box17503_13_gram1081 : Tree 11 := .split 2 0xa031a381 1 8 (164169362333132) box17503_13_gram1082 box17503_13_gram1083
private theorem box17503_13_gram1081_checked : box17503_13_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1080_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1081_run box17503_13_gram1081_left_eq box17503_13_gram1081_right_eq box17503_13_gram1082_checked box17503_13_gram1083_checked

private def box17503_13_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1080_right.bind (run row17503Orientation.signs 3 0x91a451a4a941))).map Grid.toRows)
private def box17503_13_gram1090_run0 : Option (Grid 11) := box17503_13_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1090_run0_eq : (box17503_13_gram1080_right.bind (run row17503Orientation.signs 3 0x91a451a4a941)) = box17503_13_gram1090_run0 := by decide +kernel

private theorem box17503_13_gram1090_run : box17503_13_gram1080_right.bind (run row17503Orientation.signs 3 0x91a451a4a941) = box17503_13_gram1090_run0 :=
  box17503_13_gram1090_run0_eq

private def box17503_13_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1090_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1090_left : Option (Grid 11) := box17503_13_gram1090_leftRows.map Grid.ofRows
private theorem box17503_13_gram1090_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1090_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1090_left := by decide +kernel

private def box17503_13_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1090_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1090_right : Option (Grid 11) := box17503_13_gram1090_rightRows.map Grid.ofRows
private theorem box17503_13_gram1090_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1090_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1090_right := by decide +kernel

private def box17503_13_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1090_left.bind (run row17503Orientation.signs 8 0x82a090a1a081a251a03151a8a3818031))).map Grid.toRows)
private def box17503_13_gram1091_run0 : Option (Grid 11) := box17503_13_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1091_run0_eq : (box17503_13_gram1090_left.bind (run row17503Orientation.signs 8 0x82a090a1a081a251a03151a8a3818031)) = box17503_13_gram1091_run0 := by decide +kernel

private theorem box17503_13_gram1091_run : box17503_13_gram1090_left.bind (run row17503Orientation.signs 8 0x82a090a1a081a251a03151a8a3818031) = box17503_13_gram1091_run0 :=
  box17503_13_gram1091_run0_eq

private def box17503_13_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1091_run0 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram1091_left : Option (Grid 11) := box17503_13_gram1091_leftRows.map Grid.ofRows
private theorem box17503_13_gram1091_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1091_run0 0 0 8 10 (-107402298732383) false = box17503_13_gram1091_left := by decide +kernel

private def box17503_13_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1091_run0 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram1091_right : Option (Grid 11) := box17503_13_gram1091_rightRows.map Grid.ofRows
private theorem box17503_13_gram1091_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1091_run0 0 0 8 10 (-107402298732383) true = box17503_13_gram1091_right := by decide +kernel

private def box17503_13_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1091_left.bind (run row17503Orientation.signs 8 0x75a1718387a1718387a1a2857183954387a154a1438182a021a053a891a851a850a8a28587a3a381a081))).map Grid.toRows)
private def box17503_13_gram1092_run0 : Option (Grid 11) := box17503_13_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1092_run0_eq : (box17503_13_gram1091_left.bind (run row17503Orientation.signs 8 0x75a1718387a1718387a1a2857183954387a154a1438182a021a053a891a851a850a8a28587a3a381a081)) = box17503_13_gram1092_run0 := by decide +kernel

private def box17503_13_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1092_run0.bind (run row17503Orientation.signs 8 0x75a1718387a1718387a1a2857183954387a154a1438182a021a0))).map Grid.toRows)
private def box17503_13_gram1092_run8 : Option (Grid 11) := box17503_13_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1092_run8_eq : (box17503_13_gram1092_run0.bind (run row17503Orientation.signs 8 0x75a1718387a1718387a1a2857183954387a154a1438182a021a0)) = box17503_13_gram1092_run8 := by decide +kernel

private def box17503_13_gram1092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1092_run8.bind (run row17503Orientation.signs 5 0x75a1718387a1718387a1))).map Grid.toRows)
private def box17503_13_gram1092_run16 : Option (Grid 11) := box17503_13_gram1092_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1092_run16_eq : (box17503_13_gram1092_run8.bind (run row17503Orientation.signs 5 0x75a1718387a1718387a1)) = box17503_13_gram1092_run16 := by decide +kernel

private theorem box17503_13_gram1092_run : box17503_13_gram1091_left.bind (run row17503Orientation.signs 21 0x75a1718387a1718387a1a2857183954387a154a1438182a021a053a891a851a850a8a28587a3a381a081) = box17503_13_gram1092_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x75a1718387a1718387a1a2857183954387a154a1438182a021a053a891a851a850a8a28587a3a381a081 box17503_13_gram1092_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x75a1718387a1718387a1a2857183954387a154a1438182a021a0 box17503_13_gram1092_run8_eq (box17503_13_gram1092_run16_eq))

private def box17503_13_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1092_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1092_left : Option (Grid 11) := box17503_13_gram1092_leftRows.map Grid.ofRows
private theorem box17503_13_gram1092_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1092_run16 0 0 1 10 (119780104881968) false = box17503_13_gram1092_left := by decide +kernel

private def box17503_13_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1092_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1092_right : Option (Grid 11) := box17503_13_gram1092_rightRows.map Grid.ofRows
private theorem box17503_13_gram1092_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1092_run16 0 0 1 10 (119780104881968) true = box17503_13_gram1092_right := by decide +kernel

private def box17503_13_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1092_left.bind (run row17503Orientation.signs 8 0x976297a192a1a271a2517251a94121a0a92051a872969276918490847183905297a187a175a184a192a140a1a0817251a94121a0))).map Grid.toRows)
private def box17503_13_gram1093_run0 : Option (Grid 11) := box17503_13_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1093_run0_eq : (box17503_13_gram1092_left.bind (run row17503Orientation.signs 8 0x976297a192a1a271a2517251a94121a0a92051a872969276918490847183905297a187a175a184a192a140a1a0817251a94121a0)) = box17503_13_gram1093_run0 := by decide +kernel

private def box17503_13_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1093_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a271a2517251a94121a0a92051a872969276918490847183905297a187a1))).map Grid.toRows)
private def box17503_13_gram1093_run8 : Option (Grid 11) := box17503_13_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1093_run8_eq : (box17503_13_gram1093_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a271a2517251a94121a0a92051a872969276918490847183905297a187a1)) = box17503_13_gram1093_run8 := by decide +kernel

private def box17503_13_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1093_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a271a2517251a94121a0a92051a8))).map Grid.toRows)
private def box17503_13_gram1093_run16 : Option (Grid 11) := box17503_13_gram1093_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1093_run16_eq : (box17503_13_gram1093_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a271a2517251a94121a0a92051a8)) = box17503_13_gram1093_run16 := by decide +kernel

private def box17503_13_gram1093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1093_run16.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_13_gram1093_run24 : Option (Grid 11) := box17503_13_gram1093_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1093_run24_eq : (box17503_13_gram1093_run16.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_13_gram1093_run24 := by decide +kernel

private theorem box17503_13_gram1093_run : box17503_13_gram1092_left.bind (run row17503Orientation.signs 26 0x976297a192a1a271a2517251a94121a0a92051a872969276918490847183905297a187a175a184a192a140a1a0817251a94121a0) = box17503_13_gram1093_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x976297a192a1a271a2517251a94121a0a92051a872969276918490847183905297a187a175a184a192a140a1a0817251a94121a0 box17503_13_gram1093_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x976297a192a1a271a2517251a94121a0a92051a872969276918490847183905297a187a1 box17503_13_gram1093_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x976297a192a1a271a2517251a94121a0a92051a8 box17503_13_gram1093_run16_eq (box17503_13_gram1093_run24_eq)))

def box17503_13_gram1093 : Tree 11 := .close 26 0x976297a192a1a271a2517251a94121a0a92051a872969276918490847183905297a187a175a184a192a140a1a0817251a94121a0
private theorem box17503_13_gram1093_checked : box17503_13_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1092_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1093_run (by decide +kernel)

private def box17503_13_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1092_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a8729691a4718387a192a1a081a941))).map Grid.toRows)
private def box17503_13_gram1094_run0 : Option (Grid 11) := box17503_13_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1094_run0_eq : (box17503_13_gram1092_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a8729691a4718387a192a1a081a941)) = box17503_13_gram1094_run0 := by decide +kernel

private def box17503_13_gram1094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1094_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_13_gram1094_run8 : Option (Grid 11) := box17503_13_gram1094_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1094_run8_eq : (box17503_13_gram1094_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a8)) = box17503_13_gram1094_run8 := by decide +kernel

private def box17503_13_gram1094_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1094_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_13_gram1094_run16 : Option (Grid 11) := box17503_13_gram1094_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1094_run16_eq : (box17503_13_gram1094_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_13_gram1094_run16 := by decide +kernel

private theorem box17503_13_gram1094_run : box17503_13_gram1092_right.bind (run row17503Orientation.signs 20 0x21a7219772969276976297a192a1a2517251a94121a091a851a8729691a4718387a192a1a081a941) = box17503_13_gram1094_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276976297a192a1a2517251a94121a091a851a8729691a4718387a192a1a081a941 box17503_13_gram1094_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276976297a192a1a2517251a94121a091a8 box17503_13_gram1094_run8_eq (box17503_13_gram1094_run16_eq))

def box17503_13_gram1094 : Tree 11 := .close 20 0x21a7219772969276976297a192a1a2517251a94121a091a851a8729691a4718387a192a1a081a941
private theorem box17503_13_gram1094_checked : box17503_13_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1092_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1094_run (by decide +kernel)

def box17503_13_gram1092 : Tree 11 := .split 21 0x75a1718387a1718387a1a2857183954387a154a1438182a021a053a891a851a850a8a28587a3a381a081 1 10 (119780104881968) box17503_13_gram1093 box17503_13_gram1094
private theorem box17503_13_gram1092_checked : box17503_13_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1091_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1092_run box17503_13_gram1092_left_eq box17503_13_gram1092_right_eq box17503_13_gram1093_checked box17503_13_gram1094_checked

private def box17503_13_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1091_right.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285a943954354a19381438182a053a891a850a8a2859184908484a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1095_run0 : Option (Grid 11) := box17503_13_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1095_run0_eq : (box17503_13_gram1091_right.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285a943954354a19381438182a053a891a850a8a2859184908484a140a1a381a081)) = box17503_13_gram1095_run0 := by decide +kernel

private def box17503_13_gram1095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1095_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285a943954354a19381438182a053a891a8))).map Grid.toRows)
private def box17503_13_gram1095_run8 : Option (Grid 11) := box17503_13_gram1095_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1095_run8_eq : (box17503_13_gram1095_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285a943954354a19381438182a053a891a8)) = box17503_13_gram1095_run8 := by decide +kernel

private def box17503_13_gram1095_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1095_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285))).map Grid.toRows)
private def box17503_13_gram1095_run16 : Option (Grid 11) := box17503_13_gram1095_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1095_run16_eq : (box17503_13_gram1095_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285)) = box17503_13_gram1095_run16 := by decide +kernel

private def box17503_13_gram1095_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1095_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180))).map Grid.toRows)
private def box17503_13_gram1095_run24 : Option (Grid 11) := box17503_13_gram1095_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1095_run24_eq : (box17503_13_gram1095_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180)) = box17503_13_gram1095_run24 := by decide +kernel

private def box17503_13_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1095_run24.bind (run row17503Orientation.signs 6 0x908490a240a1a941a0418490))).map Grid.toRows)
private def box17503_13_gram1095_run32 : Option (Grid 11) := box17503_13_gram1095_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1095_run32_eq : (box17503_13_gram1095_run24.bind (run row17503Orientation.signs 6 0x908490a240a1a941a0418490)) = box17503_13_gram1095_run32 := by decide +kernel

private theorem box17503_13_gram1095_run : box17503_13_gram1091_right.bind (run row17503Orientation.signs 38 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285a943954354a19381438182a053a891a850a8a2859184908484a140a1a381a081) = box17503_13_gram1095_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285a943954354a19381438182a053a891a850a8a2859184908484a140a1a381a081 box17503_13_gram1095_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285a943954354a19381438182a053a891a8 box17503_13_gram1095_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285 box17503_13_gram1095_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180 box17503_13_gram1095_run24_eq (box17503_13_gram1095_run32_eq))))

def box17503_13_gram1095 : Tree 11 := .close 38 0x908490a240a1a941a0418490a9809180409890a2905292a1a9419180905292a1a9419180905292a121a0a285a943954354a19381438182a053a891a850a8a2859184908484a140a1a381a081
private theorem box17503_13_gram1095_checked : box17503_13_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1091_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1095_run (by decide +kernel)

def box17503_13_gram1091 : Tree 11 := .split 8 0x82a090a1a081a251a03151a8a3818031 8 10 (-107402298732383) box17503_13_gram1092 box17503_13_gram1095
private theorem box17503_13_gram1091_checked : box17503_13_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1090_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1091_run box17503_13_gram1091_left_eq box17503_13_gram1091_right_eq box17503_13_gram1092_checked box17503_13_gram1095_checked

private def box17503_13_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1090_right.bind (run row17503Orientation.signs 8 0x5198954354a193814381903153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_13_gram1096_run0 : Option (Grid 11) := box17503_13_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1096_run0_eq : (box17503_13_gram1090_right.bind (run row17503Orientation.signs 8 0x5198954354a193814381903153a891a851a884a1a38184318031)) = box17503_13_gram1096_run0 := by decide +kernel

private def box17503_13_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1096_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381))).map Grid.toRows)
private def box17503_13_gram1096_run8 : Option (Grid 11) := box17503_13_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1096_run8_eq : (box17503_13_gram1096_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381)) = box17503_13_gram1096_run8 := by decide +kernel

private theorem box17503_13_gram1096_run : box17503_13_gram1090_right.bind (run row17503Orientation.signs 13 0x5198954354a193814381903153a891a851a884a1a38184318031) = box17503_13_gram1096_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5198954354a193814381903153a891a851a884a1a38184318031 box17503_13_gram1096_run0_eq (box17503_13_gram1096_run8_eq)

private def box17503_13_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1096_run8 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram1096_left : Option (Grid 11) := box17503_13_gram1096_leftRows.map Grid.ofRows
private theorem box17503_13_gram1096_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1096_run8 0 0 8 10 (-107402298732383) false = box17503_13_gram1096_left := by decide +kernel

private def box17503_13_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1096_run8 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram1096_right : Option (Grid 11) := box17503_13_gram1096_rightRows.map Grid.ofRows
private theorem box17503_13_gram1096_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1096_run8 0 0 8 10 (-107402298732383) true = box17503_13_gram1096_right := by decide +kernel

private def box17503_13_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1096_left.bind (run row17503Orientation.signs 5 0x403191a851a8718387a1))).map Grid.toRows)
private def box17503_13_gram1097_run0 : Option (Grid 11) := box17503_13_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1097_run0_eq : (box17503_13_gram1096_left.bind (run row17503Orientation.signs 5 0x403191a851a8718387a1)) = box17503_13_gram1097_run0 := by decide +kernel

private theorem box17503_13_gram1097_run : box17503_13_gram1096_left.bind (run row17503Orientation.signs 5 0x403191a851a8718387a1) = box17503_13_gram1097_run0 :=
  box17503_13_gram1097_run0_eq

private def box17503_13_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1097_run0 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1097_left : Option (Grid 11) := box17503_13_gram1097_leftRows.map Grid.ofRows
private theorem box17503_13_gram1097_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1097_run0 0 0 1 10 (119780104881968) false = box17503_13_gram1097_left := by decide +kernel

private def box17503_13_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1097_run0 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1097_right : Option (Grid 11) := box17503_13_gram1097_rightRows.map Grid.ofRows
private theorem box17503_13_gram1097_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1097_run0 0 0 1 10 (119780104881968) true = box17503_13_gram1097_right := by decide +kernel

private def box17503_13_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1097_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718375a1325121a053a851a887a3a381a081a251a941a041))).map Grid.toRows)
private def box17503_13_gram1098_run0 : Option (Grid 11) := box17503_13_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1098_run0_eq : (box17503_13_gram1097_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718375a1325121a053a851a887a3a381a081a251a941a041)) = box17503_13_gram1098_run0 := by decide +kernel

private def box17503_13_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1098_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718375a1325121a0))).map Grid.toRows)
private def box17503_13_gram1098_run8 : Option (Grid 11) := box17503_13_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1098_run8_eq : (box17503_13_gram1098_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718375a1325121a0)) = box17503_13_gram1098_run8 := by decide +kernel

private def box17503_13_gram1098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1098_run8.bind (run row17503Orientation.signs 5 0x312032a921a9927697a1))).map Grid.toRows)
private def box17503_13_gram1098_run16 : Option (Grid 11) := box17503_13_gram1098_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1098_run16_eq : (box17503_13_gram1098_run8.bind (run row17503Orientation.signs 5 0x312032a921a9927697a1)) = box17503_13_gram1098_run16 := by decide +kernel

private theorem box17503_13_gram1098_run : box17503_13_gram1097_left.bind (run row17503Orientation.signs 21 0x312032a921a9927697a1a251725121303210718375a1325121a053a851a887a3a381a081a251a941a041) = box17503_13_gram1098_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a921a9927697a1a251725121303210718375a1325121a053a851a887a3a381a081a251a941a041 box17503_13_gram1098_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a9927697a1a251725121303210718375a1325121a0 box17503_13_gram1098_run8_eq (box17503_13_gram1098_run16_eq))

def box17503_13_gram1098 : Tree 11 := .close 21 0x312032a921a9927697a1a251725121303210718375a1325121a053a851a887a3a381a081a251a941a041
private theorem box17503_13_gram1098_checked : box17503_13_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1097_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1098_run (by decide +kernel)

private def box17503_13_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1097_right.bind (run row17503Orientation.signs 8 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351a94164a953a891a861a851a886a791a4718387a184a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1099_run0 : Option (Grid 11) := box17503_13_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1099_run0_eq : (box17503_13_gram1097_right.bind (run row17503Orientation.signs 8 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351a94164a953a891a861a851a886a791a4718387a184a154a140a1a381a081a941)) = box17503_13_gram1099_run0 := by decide +kernel

private def box17503_13_gram1099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1099_run0.bind (run row17503Orientation.signs 8 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351a94164a953a891a861a851a886a791a4))).map Grid.toRows)
private def box17503_13_gram1099_run8 : Option (Grid 11) := box17503_13_gram1099_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1099_run8_eq : (box17503_13_gram1099_run0.bind (run row17503Orientation.signs 8 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351a94164a953a891a861a851a886a791a4)) = box17503_13_gram1099_run8 := by decide +kernel

private def box17503_13_gram1099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1099_run8.bind (run row17503Orientation.signs 8 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351))).map Grid.toRows)
private def box17503_13_gram1099_run16 : Option (Grid 11) := box17503_13_gram1099_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1099_run16_eq : (box17503_13_gram1099_run8.bind (run row17503Orientation.signs 8 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351)) = box17503_13_gram1099_run16 := by decide +kernel

private def box17503_13_gram1099_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1099_run16.bind (run row17503Orientation.signs 8 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a5))).map Grid.toRows)
private def box17503_13_gram1099_run24 : Option (Grid 11) := box17503_13_gram1099_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1099_run24_eq : (box17503_13_gram1099_run16.bind (run row17503Orientation.signs 8 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a5)) = box17503_13_gram1099_run24 := by decide +kernel

private def box17503_13_gram1099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1099_run24.bind (run row17503Orientation.signs 8 0x6052608165718690612090766194605265716480215061206194))).map Grid.toRows)
private def box17503_13_gram1099_run32 : Option (Grid 11) := box17503_13_gram1099_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1099_run32_eq : (box17503_13_gram1099_run24.bind (run row17503Orientation.signs 8 0x6052608165718690612090766194605265716480215061206194)) = box17503_13_gram1099_run32 := by decide +kernel

private def box17503_13_gram1099_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1099_run32.bind (run row17503Orientation.signs 5 0x60526081657186906120))).map Grid.toRows)
private def box17503_13_gram1099_run40 : Option (Grid 11) := box17503_13_gram1099_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1099_run40_eq : (box17503_13_gram1099_run32.bind (run row17503Orientation.signs 5 0x60526081657186906120)) = box17503_13_gram1099_run40 := by decide +kernel

private theorem box17503_13_gram1099_run : box17503_13_gram1097_right.bind (run row17503Orientation.signs 45 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351a94164a953a891a861a851a886a791a4718387a184a154a140a1a381a081a941) = box17503_13_gram1099_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351a94164a953a891a861a851a886a791a4718387a184a154a140a1a381a081a941 box17503_13_gram1099_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351a94164a953a891a861a851a886a791a4 box17503_13_gram1099_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351 box17503_13_gram1099_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a5 box17503_13_gram1099_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x6052608165718690612090766194605265716480215061206194 box17503_13_gram1099_run32_eq (box17503_13_gram1099_run40_eq)))))

def box17503_13_gram1099 : Tree 11 := .close 45 0x605260816571869061209076619460526571648021506120619471835043605265714351403164a987a56194504397a175a154a170a190814351a94164a953a891a861a851a886a791a4718387a184a154a140a1a381a081a941
private theorem box17503_13_gram1099_checked : box17503_13_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1097_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1099_run (by decide +kernel)

def box17503_13_gram1097 : Tree 11 := .split 5 0x403191a851a8718387a1 1 10 (119780104881968) box17503_13_gram1098 box17503_13_gram1099
private theorem box17503_13_gram1097_checked : box17503_13_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1096_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1097_run box17503_13_gram1097_left_eq box17503_13_gram1097_right_eq box17503_13_gram1098_checked box17503_13_gram1099_checked

private def box17503_13_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1096_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a251a03191a851a8a381))).map Grid.toRows)
private def box17503_13_gram1100_run0 : Option (Grid 11) := box17503_13_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1100_run0_eq : (box17503_13_gram1096_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a081a251a03191a851a8a381)) = box17503_13_gram1100_run0 := by decide +kernel

private def box17503_13_gram1100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1100_run0.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_13_gram1100_run8 : Option (Grid 11) := box17503_13_gram1100_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1100_run8_eq : (box17503_13_gram1100_run0.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_13_gram1100_run8 := by decide +kernel

private theorem box17503_13_gram1100_run : box17503_13_gram1096_right.bind (run row17503Orientation.signs 10 0xa25121a0a25121a0a081a251a03191a851a8a381) = box17503_13_gram1100_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a0a081a251a03191a851a8a381 box17503_13_gram1100_run0_eq (box17503_13_gram1100_run8_eq)

private def box17503_13_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1100_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1100_left : Option (Grid 11) := box17503_13_gram1100_leftRows.map Grid.ofRows
private theorem box17503_13_gram1100_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1100_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1100_left := by decide +kernel

private def box17503_13_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1100_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1100_right : Option (Grid 11) := box17503_13_gram1100_rightRows.map Grid.ofRows
private theorem box17503_13_gram1100_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1100_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1100_right := by decide +kernel

private def box17503_13_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1100_left.bind (run row17503Orientation.signs 8 0xa92191802130a210321021a9927690a2905297a192a1a25172513251502121303210718387a175a1325121a053a851a850a8908487a384a140a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_13_gram1101_run0 : Option (Grid 11) := box17503_13_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1101_run0_eq : (box17503_13_gram1100_left.bind (run row17503Orientation.signs 8 0xa92191802130a210321021a9927690a2905297a192a1a25172513251502121303210718387a175a1325121a053a851a850a8908487a384a140a1a381a081a251a94121a0)) = box17503_13_gram1101_run0 := by decide +kernel

private def box17503_13_gram1101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1101_run0.bind (run row17503Orientation.signs 8 0xa92191802130a210321021a9927690a2905297a192a1a25172513251502121303210718387a175a1325121a053a851a850a89084))).map Grid.toRows)
private def box17503_13_gram1101_run8 : Option (Grid 11) := box17503_13_gram1101_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1101_run8_eq : (box17503_13_gram1101_run0.bind (run row17503Orientation.signs 8 0xa92191802130a210321021a9927690a2905297a192a1a25172513251502121303210718387a175a1325121a053a851a850a89084)) = box17503_13_gram1101_run8 := by decide +kernel

private def box17503_13_gram1101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1101_run8.bind (run row17503Orientation.signs 8 0xa92191802130a210321021a9927690a2905297a192a1a251725132515021213032107183))).map Grid.toRows)
private def box17503_13_gram1101_run16 : Option (Grid 11) := box17503_13_gram1101_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1101_run16_eq : (box17503_13_gram1101_run8.bind (run row17503Orientation.signs 8 0xa92191802130a210321021a9927690a2905297a192a1a251725132515021213032107183)) = box17503_13_gram1101_run16 := by decide +kernel

private def box17503_13_gram1101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1101_run16.bind (run row17503Orientation.signs 8 0xa92191802130a210321021a9927690a2905297a1))).map Grid.toRows)
private def box17503_13_gram1101_run24 : Option (Grid 11) := box17503_13_gram1101_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1101_run24_eq : (box17503_13_gram1101_run16.bind (run row17503Orientation.signs 8 0xa92191802130a210321021a9927690a2905297a1)) = box17503_13_gram1101_run24 := by decide +kernel

private def box17503_13_gram1101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1101_run24.bind (run row17503Orientation.signs 2 0xa9219180))).map Grid.toRows)
private def box17503_13_gram1101_run32 : Option (Grid 11) := box17503_13_gram1101_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1101_run32_eq : (box17503_13_gram1101_run24.bind (run row17503Orientation.signs 2 0xa9219180)) = box17503_13_gram1101_run32 := by decide +kernel

private theorem box17503_13_gram1101_run : box17503_13_gram1100_left.bind (run row17503Orientation.signs 34 0xa92191802130a210321021a9927690a2905297a192a1a25172513251502121303210718387a175a1325121a053a851a850a8908487a384a140a1a381a081a251a94121a0) = box17503_13_gram1101_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa92191802130a210321021a9927690a2905297a192a1a25172513251502121303210718387a175a1325121a053a851a850a8908487a384a140a1a381a081a251a94121a0 box17503_13_gram1101_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa92191802130a210321021a9927690a2905297a192a1a25172513251502121303210718387a175a1325121a053a851a850a89084 box17503_13_gram1101_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa92191802130a210321021a9927690a2905297a192a1a251725132515021213032107183 box17503_13_gram1101_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa92191802130a210321021a9927690a2905297a1 box17503_13_gram1101_run24_eq (box17503_13_gram1101_run32_eq))))

def box17503_13_gram1101 : Tree 11 := .close 34 0xa92191802130a210321021a9927690a2905297a192a1a25172513251502121303210718387a175a1325121a053a851a850a8908487a384a140a1a381a081a251a94121a0
private theorem box17503_13_gram1101_checked : box17503_13_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1100_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1101_run (by decide +kernel)

private def box17503_13_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1100_right.bind (run row17503Orientation.signs 8 0x217661946451652121306120321061946592605292a1725132512130321064a975a154a13251a94121a053a891a851a850a891a4718387a1a381a081))).map Grid.toRows)
private def box17503_13_gram1102_run0 : Option (Grid 11) := box17503_13_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1102_run0_eq : (box17503_13_gram1100_right.bind (run row17503Orientation.signs 8 0x217661946451652121306120321061946592605292a1725132512130321064a975a154a13251a94121a053a891a851a850a891a4718387a1a381a081)) = box17503_13_gram1102_run0 := by decide +kernel

private def box17503_13_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1102_run0.bind (run row17503Orientation.signs 8 0x217661946451652121306120321061946592605292a1725132512130321064a975a154a13251a94121a053a8))).map Grid.toRows)
private def box17503_13_gram1102_run8 : Option (Grid 11) := box17503_13_gram1102_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1102_run8_eq : (box17503_13_gram1102_run0.bind (run row17503Orientation.signs 8 0x217661946451652121306120321061946592605292a1725132512130321064a975a154a13251a94121a053a8)) = box17503_13_gram1102_run8 := by decide +kernel

private def box17503_13_gram1102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1102_run8.bind (run row17503Orientation.signs 8 0x217661946451652121306120321061946592605292a1725132512130))).map Grid.toRows)
private def box17503_13_gram1102_run16 : Option (Grid 11) := box17503_13_gram1102_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1102_run16_eq : (box17503_13_gram1102_run8.bind (run row17503Orientation.signs 8 0x217661946451652121306120321061946592605292a1725132512130)) = box17503_13_gram1102_run16 := by decide +kernel

private def box17503_13_gram1102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1102_run16.bind (run row17503Orientation.signs 6 0x217661946451652121306120))).map Grid.toRows)
private def box17503_13_gram1102_run24 : Option (Grid 11) := box17503_13_gram1102_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1102_run24_eq : (box17503_13_gram1102_run16.bind (run row17503Orientation.signs 6 0x217661946451652121306120)) = box17503_13_gram1102_run24 := by decide +kernel

private theorem box17503_13_gram1102_run : box17503_13_gram1100_right.bind (run row17503Orientation.signs 30 0x217661946451652121306120321061946592605292a1725132512130321064a975a154a13251a94121a053a891a851a850a891a4718387a1a381a081) = box17503_13_gram1102_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x217661946451652121306120321061946592605292a1725132512130321064a975a154a13251a94121a053a891a851a850a891a4718387a1a381a081 box17503_13_gram1102_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x217661946451652121306120321061946592605292a1725132512130321064a975a154a13251a94121a053a8 box17503_13_gram1102_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x217661946451652121306120321061946592605292a1725132512130 box17503_13_gram1102_run16_eq (box17503_13_gram1102_run24_eq)))

def box17503_13_gram1102 : Tree 11 := .close 30 0x217661946451652121306120321061946592605292a1725132512130321064a975a154a13251a94121a053a891a851a850a891a4718387a1a381a081
private theorem box17503_13_gram1102_checked : box17503_13_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1100_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1102_run (by decide +kernel)

def box17503_13_gram1100 : Tree 11 := .split 10 0xa25121a0a25121a0a081a251a03191a851a8a381 1 10 (119780104881968) box17503_13_gram1101 box17503_13_gram1102
private theorem box17503_13_gram1100_checked : box17503_13_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1096_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1100_run box17503_13_gram1100_left_eq box17503_13_gram1100_right_eq box17503_13_gram1101_checked box17503_13_gram1102_checked

def box17503_13_gram1096 : Tree 11 := .split 13 0x5198954354a193814381903153a891a851a884a1a38184318031 8 10 (-107402298732383) box17503_13_gram1097 box17503_13_gram1100
private theorem box17503_13_gram1096_checked : box17503_13_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1090_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1096_run box17503_13_gram1096_left_eq box17503_13_gram1096_right_eq box17503_13_gram1097_checked box17503_13_gram1100_checked

def box17503_13_gram1090 : Tree 11 := .split 3 0x91a451a4a941 1 8 (164169362333132) box17503_13_gram1091 box17503_13_gram1096
private theorem box17503_13_gram1090_checked : box17503_13_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1080_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1090_run box17503_13_gram1090_left_eq box17503_13_gram1090_right_eq box17503_13_gram1091_checked box17503_13_gram1096_checked

def box17503_13_gram1080 : Tree 11 := .split 3 0x9031938191a8 1 10 (113591201807175) box17503_13_gram1081 box17503_13_gram1090
theorem box17503_13_gram1080_checked : box17503_13_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1062_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1080_run box17503_13_gram1080_left_eq box17503_13_gram1080_right_eq box17503_13_gram1081_checked box17503_13_gram1090_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
