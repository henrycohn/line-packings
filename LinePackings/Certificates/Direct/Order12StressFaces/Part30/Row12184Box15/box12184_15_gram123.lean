module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram103_right.bind (run row12184Orientation.signs 11 0xa6b5a052613065206052a2506520a0756075a0526052))).map Grid.toRows)
private def box12184_15_gram123_run0 : Option (Grid 12) := box12184_15_gram123_run0Rows.map Grid.ofRows
private theorem box12184_15_gram123_run0_eq : (box12184_15_gram103_right.bind (run row12184Orientation.signs 11 0xa6b5a052613065206052a2506520a0756075a0526052)) = box12184_15_gram123_run0 := by decide +kernel

private theorem box12184_15_gram123_run : box12184_15_gram103_right.bind (run row12184Orientation.signs 11 0xa6b5a052613065206052a2506520a0756075a0526052) = box12184_15_gram123_run0 :=
  box12184_15_gram123_run0_eq

private def box12184_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram123_run0 0 0 0 7 (141664256779339) false).map Grid.toRows)
private def box12184_15_gram123_left : Option (Grid 12) := box12184_15_gram123_leftRows.map Grid.ofRows
private theorem box12184_15_gram123_left_eq : splitChild? row12184Orientation.signs box12184_15_gram123_run0 0 0 0 7 (141664256779339) false = box12184_15_gram123_left := by decide +kernel

private def box12184_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram123_run0 0 0 0 7 (141664256779339) true).map Grid.toRows)
private def box12184_15_gram123_right : Option (Grid 12) := box12184_15_gram123_rightRows.map Grid.ofRows
private theorem box12184_15_gram123_right_eq : splitChild? row12184Orientation.signs box12184_15_gram123_run0 0 0 0 7 (141664256779339) true = box12184_15_gram123_right := by decide +kernel

private def box12184_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram123_left.bind (run row12184Orientation.signs 13 0xa052a2b5b2a5b2a0a2b5b2a0a250b176b0a5b075a0526170a250))).map Grid.toRows)
private def box12184_15_gram124_run0 : Option (Grid 12) := box12184_15_gram124_run0Rows.map Grid.ofRows
private theorem box12184_15_gram124_run0_eq : (box12184_15_gram123_left.bind (run row12184Orientation.signs 13 0xa052a2b5b2a5b2a0a2b5b2a0a250b176b0a5b075a0526170a250)) = box12184_15_gram124_run0 := by decide +kernel

private theorem box12184_15_gram124_run : box12184_15_gram123_left.bind (run row12184Orientation.signs 13 0xa052a2b5b2a5b2a0a2b5b2a0a250b176b0a5b075a0526170a250) = box12184_15_gram124_run0 :=
  box12184_15_gram124_run0_eq

private def box12184_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram124_run0 0 0 0 5 (198459952293449) false).map Grid.toRows)
private def box12184_15_gram124_left : Option (Grid 12) := box12184_15_gram124_leftRows.map Grid.ofRows
private theorem box12184_15_gram124_left_eq : splitChild? row12184Orientation.signs box12184_15_gram124_run0 0 0 0 5 (198459952293449) false = box12184_15_gram124_left := by decide +kernel

private def box12184_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram124_run0 0 0 0 5 (198459952293449) true).map Grid.toRows)
private def box12184_15_gram124_right : Option (Grid 12) := box12184_15_gram124_rightRows.map Grid.ofRows
private theorem box12184_15_gram124_right_eq : splitChild? row12184Orientation.signs box12184_15_gram124_run0 0 0 0 5 (198459952293449) true = box12184_15_gram124_right := by decide +kernel

private def box12184_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram124_left.bind (run row12184Orientation.signs 32 0x90b6b0a59062a05292b6a2b5b2a5b2a0a2b5b2a5a052b6a7a2b5b2a5a675b2a06520a2b5b2a5a0526052b2a06520b986a2b5b2a5a052605286b0b2a0652086b9b6a7a2b5b2a5b0a5a675b1a2a0526052b2a021707260a250a1306520b9a7b075a075a0526052a2506520))).map Grid.toRows)
private def box12184_15_gram125_run0 : Option (Grid 12) := box12184_15_gram125_run0Rows.map Grid.ofRows
private theorem box12184_15_gram125_run0_eq : (box12184_15_gram124_left.bind (run row12184Orientation.signs 32 0x90b6b0a59062a05292b6a2b5b2a5b2a0a2b5b2a5a052b6a7a2b5b2a5a675b2a06520a2b5b2a5a0526052b2a06520b986a2b5b2a5a052605286b0b2a0652086b9b6a7a2b5b2a5b0a5a675b1a2a0526052b2a021707260a250a1306520b9a7b075a075a0526052a2506520)) = box12184_15_gram125_run0 := by decide +kernel

private def box12184_15_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram125_run0.bind (run row12184Orientation.signs 21 0x90b6b0a59062a05292b6a2b5b2a5b2a0a2b5b2a5a052b6a7a2b5b2a5a675b2a06520a2b5b2a5a0526052))).map Grid.toRows)
private def box12184_15_gram125_run32 : Option (Grid 12) := box12184_15_gram125_run32Rows.map Grid.ofRows
private theorem box12184_15_gram125_run32_eq : (box12184_15_gram125_run0.bind (run row12184Orientation.signs 21 0x90b6b0a59062a05292b6a2b5b2a5b2a0a2b5b2a5a052b6a7a2b5b2a5a675b2a06520a2b5b2a5a0526052)) = box12184_15_gram125_run32 := by decide +kernel

private theorem box12184_15_gram125_run : box12184_15_gram124_left.bind (run row12184Orientation.signs 53 0x90b6b0a59062a05292b6a2b5b2a5b2a0a2b5b2a5a052b6a7a2b5b2a5a675b2a06520a2b5b2a5a0526052b2a06520b986a2b5b2a5a052605286b0b2a0652086b9b6a7a2b5b2a5b0a5a675b1a2a0526052b2a021707260a250a1306520b9a7b075a075a0526052a2506520) = box12184_15_gram125_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0x90b6b0a59062a05292b6a2b5b2a5b2a0a2b5b2a5a052b6a7a2b5b2a5a675b2a06520a2b5b2a5a0526052b2a06520b986a2b5b2a5a052605286b0b2a0652086b9b6a7a2b5b2a5b0a5a675b1a2a0526052b2a021707260a250a1306520b9a7b075a075a0526052a2506520 box12184_15_gram125_run0_eq (box12184_15_gram125_run32_eq)

private def box12184_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram125_run32 0 0 0 7 (131695313696252) false).map Grid.toRows)
private def box12184_15_gram125_left : Option (Grid 12) := box12184_15_gram125_leftRows.map Grid.ofRows
private theorem box12184_15_gram125_left_eq : splitChild? row12184Orientation.signs box12184_15_gram125_run32 0 0 0 7 (131695313696252) false = box12184_15_gram125_left := by decide +kernel

private def box12184_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram125_run32 0 0 0 7 (131695313696252) true).map Grid.toRows)
private def box12184_15_gram125_right : Option (Grid 12) := box12184_15_gram125_rightRows.map Grid.ofRows
private theorem box12184_15_gram125_right_eq : splitChild? row12184Orientation.signs box12184_15_gram125_run32 0 0 0 7 (131695313696252) true = box12184_15_gram125_right := by decide +kernel

private def box12184_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram125_left.bind (run row12184Orientation.signs 26 0xa09440b1a9b0b98090b640b6b19691a461a490a4b980a98090b640a1a8b0b980a1b790b691b0b980b17090b6b075b98061707130))).map Grid.toRows)
private def box12184_15_gram126_run0 : Option (Grid 12) := box12184_15_gram126_run0Rows.map Grid.ofRows
private theorem box12184_15_gram126_run0_eq : (box12184_15_gram125_left.bind (run row12184Orientation.signs 26 0xa09440b1a9b0b98090b640b6b19691a461a490a4b980a98090b640a1a8b0b980a1b790b691b0b980b17090b6b075b98061707130)) = box12184_15_gram126_run0 := by decide +kernel

private theorem box12184_15_gram126_run : box12184_15_gram125_left.bind (run row12184Orientation.signs 26 0xa09440b1a9b0b98090b640b6b19691a461a490a4b980a98090b640a1a8b0b980a1b790b691b0b980b17090b6b075b98061707130) = box12184_15_gram126_run0 :=
  box12184_15_gram126_run0_eq

def box12184_15_gram126 : Tree 12 := .close 26 0xa09440b1a9b0b98090b640b6b19691a461a490a4b980a98090b640a1a8b0b980a1b790b691b0b980b17090b6b075b98061707130
private theorem box12184_15_gram126_checked : box12184_15_gram126.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram126_run (by decide +kernel)

private def box12184_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram125_right.bind (run row12184Orientation.signs 32 0xb980b94090b640b6b0a5a07590b450a2a052605240b1b4a0b980b170a2506520b6a7b0a790b640b6b0a5a675b075a0756075605240b14031b9806570b1707130))).map Grid.toRows)
private def box12184_15_gram127_run0 : Option (Grid 12) := box12184_15_gram127_run0Rows.map Grid.ofRows
private theorem box12184_15_gram127_run0_eq : (box12184_15_gram125_right.bind (run row12184Orientation.signs 32 0xb980b94090b640b6b0a5a07590b450a2a052605240b1b4a0b980b170a2506520b6a7b0a790b640b6b0a5a675b075a0756075605240b14031b9806570b1707130)) = box12184_15_gram127_run0 := by decide +kernel

private theorem box12184_15_gram127_run : box12184_15_gram125_right.bind (run row12184Orientation.signs 32 0xb980b94090b640b6b0a5a07590b450a2a052605240b1b4a0b980b170a2506520b6a7b0a790b640b6b0a5a675b075a0756075605240b14031b9806570b1707130) = box12184_15_gram127_run0 :=
  box12184_15_gram127_run0_eq

def box12184_15_gram127 : Tree 12 := .close 32 0xb980b94090b640b6b0a5a07590b450a2a052605240b1b4a0b980b170a2506520b6a7b0a790b640b6b0a5a675b075a0756075605240b14031b9806570b1707130
private theorem box12184_15_gram127_checked : box12184_15_gram127.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram127_run (by decide +kernel)

def box12184_15_gram125 : Tree 12 := .split 53 0x90b6b0a59062a05292b6a2b5b2a5b2a0a2b5b2a5a052b6a7a2b5b2a5a675b2a06520a2b5b2a5a0526052b2a06520b986a2b5b2a5a052605286b0b2a0652086b9b6a7a2b5b2a5b0a5a675b1a2a0526052b2a021707260a250a1306520b9a7b075a075a0526052a2506520 0 7 (131695313696252) box12184_15_gram126 box12184_15_gram127
private theorem box12184_15_gram125_checked : box12184_15_gram125.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram125_run box12184_15_gram125_left_eq box12184_15_gram125_right_eq box12184_15_gram126_checked box12184_15_gram127_checked

private def box12184_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram124_right.bind (run row12184Orientation.signs 2 0x50626075))).map Grid.toRows)
private def box12184_15_gram128_run0 : Option (Grid 12) := box12184_15_gram128_run0Rows.map Grid.ofRows
private theorem box12184_15_gram128_run0_eq : (box12184_15_gram124_right.bind (run row12184Orientation.signs 2 0x50626075)) = box12184_15_gram128_run0 := by decide +kernel

private theorem box12184_15_gram128_run : box12184_15_gram124_right.bind (run row12184Orientation.signs 2 0x50626075) = box12184_15_gram128_run0 :=
  box12184_15_gram128_run0_eq

def box12184_15_gram128 : Tree 12 := .close 2 0x50626075
private theorem box12184_15_gram128_checked : box12184_15_gram128.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram124_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram128_run (by decide +kernel)

def box12184_15_gram124 : Tree 12 := .split 13 0xa052a2b5b2a5b2a0a2b5b2a0a250b176b0a5b075a0526170a250 0 5 (198459952293449) box12184_15_gram125 box12184_15_gram128
private theorem box12184_15_gram124_checked : box12184_15_gram124.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram124_run box12184_15_gram124_left_eq box12184_15_gram124_right_eq box12184_15_gram125_checked box12184_15_gram128_checked

private def box12184_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram123_right.bind (run row12184Orientation.signs 1 0xa570))).map Grid.toRows)
private def box12184_15_gram129_run0 : Option (Grid 12) := box12184_15_gram129_run0Rows.map Grid.ofRows
private theorem box12184_15_gram129_run0_eq : (box12184_15_gram123_right.bind (run row12184Orientation.signs 1 0xa570)) = box12184_15_gram129_run0 := by decide +kernel

private theorem box12184_15_gram129_run : box12184_15_gram123_right.bind (run row12184Orientation.signs 1 0xa570) = box12184_15_gram129_run0 :=
  box12184_15_gram129_run0_eq

def box12184_15_gram129 : Tree 12 := .close 1 0xa570
private theorem box12184_15_gram129_checked : box12184_15_gram129.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram129_run (by decide +kernel)

def box12184_15_gram123 : Tree 12 := .split 11 0xa6b5a052613065206052a2506520a0756075a0526052 0 7 (141664256779339) box12184_15_gram124 box12184_15_gram129
theorem box12184_15_gram123_checked : box12184_15_gram123.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram123_run box12184_15_gram123_left_eq box12184_15_gram123_right_eq box12184_15_gram124_checked box12184_15_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
