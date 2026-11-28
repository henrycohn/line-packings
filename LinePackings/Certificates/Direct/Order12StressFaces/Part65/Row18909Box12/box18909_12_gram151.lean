module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram150_left.bind (run row18909Orientation.signs 2 0x63979083))).map Grid.toRows)
private def box18909_12_gram151_run0 : Option (Grid 12) := box18909_12_gram151_run0Rows.map Grid.ofRows
private theorem box18909_12_gram151_run0_eq : (box18909_12_gram150_left.bind (run row18909Orientation.signs 2 0x63979083)) = box18909_12_gram151_run0 := by decide +kernel

private theorem box18909_12_gram151_run : box18909_12_gram150_left.bind (run row18909Orientation.signs 2 0x63979083) = box18909_12_gram151_run0 :=
  box18909_12_gram151_run0_eq

private def box18909_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram151_run0 0 0 5 9 (128839906514484) false).map Grid.toRows)
private def box18909_12_gram151_left : Option (Grid 12) := box18909_12_gram151_leftRows.map Grid.ofRows
private theorem box18909_12_gram151_left_eq : splitChild? row18909Orientation.signs box18909_12_gram151_run0 0 0 5 9 (128839906514484) false = box18909_12_gram151_left := by decide +kernel

private def box18909_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram151_run0 0 0 5 9 (128839906514484) true).map Grid.toRows)
private def box18909_12_gram151_right : Option (Grid 12) := box18909_12_gram151_rightRows.map Grid.ofRows
private theorem box18909_12_gram151_right_eq : splitChild? row18909Orientation.signs box18909_12_gram151_run0 0 0 5 9 (128839906514484) true = box18909_12_gram151_right := by decide +kernel

private def box18909_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram151_left.bind (run row18909Orientation.signs 2 0x91309051))).map Grid.toRows)
private def box18909_12_gram152_run0 : Option (Grid 12) := box18909_12_gram152_run0Rows.map Grid.ofRows
private theorem box18909_12_gram152_run0_eq : (box18909_12_gram151_left.bind (run row18909Orientation.signs 2 0x91309051)) = box18909_12_gram152_run0 := by decide +kernel

private theorem box18909_12_gram152_run : box18909_12_gram151_left.bind (run row18909Orientation.signs 2 0x91309051) = box18909_12_gram152_run0 :=
  box18909_12_gram152_run0_eq

private def box18909_12_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram152_run0 0 0 1 9 (75526928035253) false).map Grid.toRows)
private def box18909_12_gram152_left : Option (Grid 12) := box18909_12_gram152_leftRows.map Grid.ofRows
private theorem box18909_12_gram152_left_eq : splitChild? row18909Orientation.signs box18909_12_gram152_run0 0 0 1 9 (75526928035253) false = box18909_12_gram152_left := by decide +kernel

private def box18909_12_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram152_run0 0 0 1 9 (75526928035253) true).map Grid.toRows)
private def box18909_12_gram152_right : Option (Grid 12) := box18909_12_gram152_rightRows.map Grid.ofRows
private theorem box18909_12_gram152_right_eq : splitChild? row18909Orientation.signs box18909_12_gram152_run0 0 0 1 9 (75526928035253) true = box18909_12_gram152_right := by decide +kernel

private theorem box18909_12_gram153_run : box18909_12_gram152_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram152_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram152_left

private def box18909_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram152_left 0 0 3 9 (-163089952817595) false).map Grid.toRows)
private def box18909_12_gram153_left : Option (Grid 12) := box18909_12_gram153_leftRows.map Grid.ofRows
private theorem box18909_12_gram153_left_eq : splitChild? row18909Orientation.signs box18909_12_gram152_left 0 0 3 9 (-163089952817595) false = box18909_12_gram153_left := by decide +kernel

private def box18909_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram152_left 0 0 3 9 (-163089952817595) true).map Grid.toRows)
private def box18909_12_gram153_right : Option (Grid 12) := box18909_12_gram153_rightRows.map Grid.ofRows
private theorem box18909_12_gram153_right_eq : splitChild? row18909Orientation.signs box18909_12_gram152_left 0 0 3 9 (-163089952817595) true = box18909_12_gram153_right := by decide +kernel

private def box18909_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram153_left.bind (run row18909Orientation.signs 1 0x9831))).map Grid.toRows)
private def box18909_12_gram154_run0 : Option (Grid 12) := box18909_12_gram154_run0Rows.map Grid.ofRows
private theorem box18909_12_gram154_run0_eq : (box18909_12_gram153_left.bind (run row18909Orientation.signs 1 0x9831)) = box18909_12_gram154_run0 := by decide +kernel

private theorem box18909_12_gram154_run : box18909_12_gram153_left.bind (run row18909Orientation.signs 1 0x9831) = box18909_12_gram154_run0 :=
  box18909_12_gram154_run0_eq

def box18909_12_gram154 : Tree 12 := .close 1 0x9831
private theorem box18909_12_gram154_checked : box18909_12_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram154_run (by decide +kernel)

private theorem box18909_12_gram155_run : box18909_12_gram153_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram153_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram153_right

private def box18909_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram153_right 0 0 5 9 (98547484058173) false).map Grid.toRows)
private def box18909_12_gram155_left : Option (Grid 12) := box18909_12_gram155_leftRows.map Grid.ofRows
private theorem box18909_12_gram155_left_eq : splitChild? row18909Orientation.signs box18909_12_gram153_right 0 0 5 9 (98547484058173) false = box18909_12_gram155_left := by decide +kernel

private def box18909_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram153_right 0 0 5 9 (98547484058173) true).map Grid.toRows)
private def box18909_12_gram155_right : Option (Grid 12) := box18909_12_gram155_rightRows.map Grid.ofRows
private theorem box18909_12_gram155_right_eq : splitChild? row18909Orientation.signs box18909_12_gram153_right 0 0 5 9 (98547484058173) true = box18909_12_gram155_right := by decide +kernel

private theorem box18909_12_gram156_run : box18909_12_gram155_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram155_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram155_left

private def box18909_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram155_left 0 0 1 9 (51057544759855) false).map Grid.toRows)
private def box18909_12_gram156_left : Option (Grid 12) := box18909_12_gram156_leftRows.map Grid.ofRows
private theorem box18909_12_gram156_left_eq : splitChild? row18909Orientation.signs box18909_12_gram155_left 0 0 1 9 (51057544759855) false = box18909_12_gram156_left := by decide +kernel

private def box18909_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram155_left 0 0 1 9 (51057544759855) true).map Grid.toRows)
private def box18909_12_gram156_right : Option (Grid 12) := box18909_12_gram156_rightRows.map Grid.ofRows
private theorem box18909_12_gram156_right_eq : splitChild? row18909Orientation.signs box18909_12_gram155_left 0 0 1 9 (51057544759855) true = box18909_12_gram156_right := by decide +kernel

private def box18909_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram156_left.bind (run row18909Orientation.signs 28 0x632032105397605275a165916120a195215381436052a971a951905150315397a19575a1a971a195a971a1956195a971a195759154914391))).map Grid.toRows)
private def box18909_12_gram157_run0 : Option (Grid 12) := box18909_12_gram157_run0Rows.map Grid.ofRows
private theorem box18909_12_gram157_run0_eq : (box18909_12_gram156_left.bind (run row18909Orientation.signs 28 0x632032105397605275a165916120a195215381436052a971a951905150315397a19575a1a971a195a971a1956195a971a195759154914391)) = box18909_12_gram157_run0 := by decide +kernel

private theorem box18909_12_gram157_run : box18909_12_gram156_left.bind (run row18909Orientation.signs 28 0x632032105397605275a165916120a195215381436052a971a951905150315397a19575a1a971a195a971a1956195a971a195759154914391) = box18909_12_gram157_run0 :=
  box18909_12_gram157_run0_eq

private def box18909_12_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram157_run0 0 0 3 9 (-140339654262072) false).map Grid.toRows)
private def box18909_12_gram157_left : Option (Grid 12) := box18909_12_gram157_leftRows.map Grid.ofRows
private theorem box18909_12_gram157_left_eq : splitChild? row18909Orientation.signs box18909_12_gram157_run0 0 0 3 9 (-140339654262072) false = box18909_12_gram157_left := by decide +kernel

private def box18909_12_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram157_run0 0 0 3 9 (-140339654262072) true).map Grid.toRows)
private def box18909_12_gram157_right : Option (Grid 12) := box18909_12_gram157_rightRows.map Grid.ofRows
private theorem box18909_12_gram157_right_eq : splitChild? row18909Orientation.signs box18909_12_gram157_run0 0 0 3 9 (-140339654262072) true = box18909_12_gram157_right := by decide +kernel

private def box18909_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram157_left.bind (run row18909Orientation.signs 32 0x40b8b4989853b06260526532b9a1b291a9718531503163903210b1985397b98660858694759371839853925321536052653275a187919051854198318531503186906390321063975397a1958793759381939083215380436052653285914391a971a951983190315031))).map Grid.toRows)
private def box18909_12_gram158_run0 : Option (Grid 12) := box18909_12_gram158_run0Rows.map Grid.ofRows
private theorem box18909_12_gram158_run0_eq : (box18909_12_gram157_left.bind (run row18909Orientation.signs 32 0x40b8b4989853b06260526532b9a1b291a9718531503163903210b1985397b98660858694759371839853925321536052653275a187919051854198318531503186906390321063975397a1958793759381939083215380436052653285914391a971a951983190315031)) = box18909_12_gram158_run0 := by decide +kernel

private def box18909_12_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram158_run0.bind (run row18909Orientation.signs 21 0x40b8b4989853b06260526532b9a1b291a9718531503163903210b1985397b98660858694759371839853))).map Grid.toRows)
private def box18909_12_gram158_run32 : Option (Grid 12) := box18909_12_gram158_run32Rows.map Grid.ofRows
private theorem box18909_12_gram158_run32_eq : (box18909_12_gram158_run0.bind (run row18909Orientation.signs 21 0x40b8b4989853b06260526532b9a1b291a9718531503163903210b1985397b98660858694759371839853)) = box18909_12_gram158_run32 := by decide +kernel

private theorem box18909_12_gram158_run : box18909_12_gram157_left.bind (run row18909Orientation.signs 53 0x40b8b4989853b06260526532b9a1b291a9718531503163903210b1985397b98660858694759371839853925321536052653275a187919051854198318531503186906390321063975397a1958793759381939083215380436052653285914391a971a951983190315031) = box18909_12_gram158_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x40b8b4989853b06260526532b9a1b291a9718531503163903210b1985397b98660858694759371839853925321536052653275a187919051854198318531503186906390321063975397a1958793759381939083215380436052653285914391a971a951983190315031 box18909_12_gram158_run0_eq (box18909_12_gram158_run32_eq)

def box18909_12_gram158 : Tree 12 := .close 53 0x40b8b4989853b06260526532b9a1b291a9718531503163903210b1985397b98660858694759371839853925321536052653275a187919051854198318531503186906390321063975397a1958793759381939083215380436052653285914391a971a951983190315031
private theorem box18909_12_gram158_checked : box18909_12_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram157_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram158_run (by decide +kernel)

private def box18909_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram157_right.bind (run row18909Orientation.signs 5 0x92a5a291a97192516390))).map Grid.toRows)
private def box18909_12_gram159_run0 : Option (Grid 12) := box18909_12_gram159_run0Rows.map Grid.ofRows
private theorem box18909_12_gram159_run0_eq : (box18909_12_gram157_right.bind (run row18909Orientation.signs 5 0x92a5a291a97192516390)) = box18909_12_gram159_run0 := by decide +kernel

private theorem box18909_12_gram159_run : box18909_12_gram157_right.bind (run row18909Orientation.signs 5 0x92a5a291a97192516390) = box18909_12_gram159_run0 :=
  box18909_12_gram159_run0_eq

private def box18909_12_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram159_run0 0 0 5 9 (83401272830018) false).map Grid.toRows)
private def box18909_12_gram159_left : Option (Grid 12) := box18909_12_gram159_leftRows.map Grid.ofRows
private theorem box18909_12_gram159_left_eq : splitChild? row18909Orientation.signs box18909_12_gram159_run0 0 0 5 9 (83401272830018) false = box18909_12_gram159_left := by decide +kernel

private def box18909_12_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram159_run0 0 0 5 9 (83401272830018) true).map Grid.toRows)
private def box18909_12_gram159_right : Option (Grid 12) := box18909_12_gram159_rightRows.map Grid.ofRows
private theorem box18909_12_gram159_right_eq : splitChild? row18909Orientation.signs box18909_12_gram159_run0 0 0 5 9 (83401272830018) true = box18909_12_gram159_right := by decide +kernel

private def box18909_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram159_left.bind (run row18909Orientation.signs 32 0x6395a1956195985321536532a971a9518531503121303210539792a572a56395a1952153653275a1a97185415431213032105397a195759375a1a971a9516395a195215361526532))).map Grid.toRows)
private def box18909_12_gram160_run0 : Option (Grid 12) := box18909_12_gram160_run0Rows.map Grid.ofRows
private theorem box18909_12_gram160_run0_eq : (box18909_12_gram159_left.bind (run row18909Orientation.signs 32 0x6395a1956195985321536532a971a9518531503121303210539792a572a56395a1952153653275a1a97185415431213032105397a195759375a1a971a9516395a195215361526532)) = box18909_12_gram160_run0 := by decide +kernel

private def box18909_12_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram160_run0.bind (run row18909Orientation.signs 4 0x6395a19561959853))).map Grid.toRows)
private def box18909_12_gram160_run32 : Option (Grid 12) := box18909_12_gram160_run32Rows.map Grid.ofRows
private theorem box18909_12_gram160_run32_eq : (box18909_12_gram160_run0.bind (run row18909Orientation.signs 4 0x6395a19561959853)) = box18909_12_gram160_run32 := by decide +kernel

private theorem box18909_12_gram160_run : box18909_12_gram159_left.bind (run row18909Orientation.signs 36 0x6395a1956195985321536532a971a9518531503121303210539792a572a56395a1952153653275a1a97185415431213032105397a195759375a1a971a9516395a195215361526532) = box18909_12_gram160_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x6395a1956195985321536532a971a9518531503121303210539792a572a56395a1952153653275a1a97185415431213032105397a195759375a1a971a9516395a195215361526532 box18909_12_gram160_run0_eq (box18909_12_gram160_run32_eq)

private def box18909_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram160_run32 0 0 1 9 (38822853122156) false).map Grid.toRows)
private def box18909_12_gram160_left : Option (Grid 12) := box18909_12_gram160_leftRows.map Grid.ofRows
private theorem box18909_12_gram160_left_eq : splitChild? row18909Orientation.signs box18909_12_gram160_run32 0 0 1 9 (38822853122156) false = box18909_12_gram160_left := by decide +kernel

private def box18909_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram160_run32 0 0 1 9 (38822853122156) true).map Grid.toRows)
private def box18909_12_gram160_right : Option (Grid 12) := box18909_12_gram160_rightRows.map Grid.ofRows
private theorem box18909_12_gram160_right_eq : splitChild? row18909Orientation.signs box18909_12_gram160_run32 0 0 1 9 (38822853122156) true = box18909_12_gram160_right := by decide +kernel

private def box18909_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram160_left.bind (run row18909Orientation.signs 20 0xa68086baa6b8a8b6a89586958543a05260526532a69154914391a291a971a9519251984121303210))).map Grid.toRows)
private def box18909_12_gram161_run0 : Option (Grid 12) := box18909_12_gram161_run0Rows.map Grid.ofRows
private theorem box18909_12_gram161_run0_eq : (box18909_12_gram160_left.bind (run row18909Orientation.signs 20 0xa68086baa6b8a8b6a89586958543a05260526532a69154914391a291a971a9519251984121303210)) = box18909_12_gram161_run0 := by decide +kernel

private theorem box18909_12_gram161_run : box18909_12_gram160_left.bind (run row18909Orientation.signs 20 0xa68086baa6b8a8b6a89586958543a05260526532a69154914391a291a971a9519251984121303210) = box18909_12_gram161_run0 :=
  box18909_12_gram161_run0_eq

def box18909_12_gram161 : Tree 12 := .close 20 0xa68086baa6b8a8b6a89586958543a05260526532a69154914391a291a971a9519251984121303210
private theorem box18909_12_gram161_checked : box18909_12_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram160_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram161_run (by decide +kernel)

private def box18909_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram160_right.bind (run row18909Orientation.signs 32 0xb084b483b472b362b06260526532b7a172a1659174916391b291a291a971b961926142516051405172103210b3a8b198a397a8b642962196b98686956395b195a195619561947193709364539253854381436532a891a691549143919051))).map Grid.toRows)
private def box18909_12_gram162_run0 : Option (Grid 12) := box18909_12_gram162_run0Rows.map Grid.ofRows
private theorem box18909_12_gram162_run0_eq : (box18909_12_gram160_right.bind (run row18909Orientation.signs 32 0xb084b483b472b362b06260526532b7a172a1659174916391b291a291a971b961926142516051405172103210b3a8b198a397a8b642962196b98686956395b195a195619561947193709364539253854381436532a891a691549143919051)) = box18909_12_gram162_run0 := by decide +kernel

private def box18909_12_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram162_run0.bind (run row18909Orientation.signs 15 0xb084b483b472b362b06260526532b7a172a1659174916391b291a291a971))).map Grid.toRows)
private def box18909_12_gram162_run32 : Option (Grid 12) := box18909_12_gram162_run32Rows.map Grid.ofRows
private theorem box18909_12_gram162_run32_eq : (box18909_12_gram162_run0.bind (run row18909Orientation.signs 15 0xb084b483b472b362b06260526532b7a172a1659174916391b291a291a971)) = box18909_12_gram162_run32 := by decide +kernel

private theorem box18909_12_gram162_run : box18909_12_gram160_right.bind (run row18909Orientation.signs 47 0xb084b483b472b362b06260526532b7a172a1659174916391b291a291a971b961926142516051405172103210b3a8b198a397a8b642962196b98686956395b195a195619561947193709364539253854381436532a891a691549143919051) = box18909_12_gram162_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0xb084b483b472b362b06260526532b7a172a1659174916391b291a291a971b961926142516051405172103210b3a8b198a397a8b642962196b98686956395b195a195619561947193709364539253854381436532a891a691549143919051 box18909_12_gram162_run0_eq (box18909_12_gram162_run32_eq)

def box18909_12_gram162 : Tree 12 := .close 47 0xb084b483b472b362b06260526532b7a172a1659174916391b291a291a971b961926142516051405172103210b3a8b198a397a8b642962196b98686956395b195a195619561947193709364539253854381436532a891a691549143919051
private theorem box18909_12_gram162_checked : box18909_12_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram160_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram162_run (by decide +kernel)

def box18909_12_gram160 : Tree 12 := .split 36 0x6395a1956195985321536532a971a9518531503121303210539792a572a56395a1952153653275a1a97185415431213032105397a195759375a1a971a9516395a195215361526532 1 9 (38822853122156) box18909_12_gram161 box18909_12_gram162
private theorem box18909_12_gram160_checked : box18909_12_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram159_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram160_run box18909_12_gram160_left_eq box18909_12_gram160_right_eq box18909_12_gram161_checked box18909_12_gram162_checked

private def box18909_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram159_right.bind (run row18909Orientation.signs 12 0x10a3a052a231a03121303210a397a395a1952195a052a951))).map Grid.toRows)
private def box18909_12_gram163_run0 : Option (Grid 12) := box18909_12_gram163_run0Rows.map Grid.ofRows
private theorem box18909_12_gram163_run0_eq : (box18909_12_gram159_right.bind (run row18909Orientation.signs 12 0x10a3a052a231a03121303210a397a395a1952195a052a951)) = box18909_12_gram163_run0 := by decide +kernel

private theorem box18909_12_gram163_run : box18909_12_gram159_right.bind (run row18909Orientation.signs 12 0x10a3a052a231a03121303210a397a395a1952195a052a951) = box18909_12_gram163_run0 :=
  box18909_12_gram163_run0_eq

def box18909_12_gram163 : Tree 12 := .close 12 0x10a3a052a231a03121303210a397a395a1952195a052a951
private theorem box18909_12_gram163_checked : box18909_12_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram159_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram163_run (by decide +kernel)

def box18909_12_gram159 : Tree 12 := .split 5 0x92a5a291a97192516390 5 9 (83401272830018) box18909_12_gram160 box18909_12_gram163
private theorem box18909_12_gram159_checked : box18909_12_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram157_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram159_run box18909_12_gram159_left_eq box18909_12_gram159_right_eq box18909_12_gram160_checked box18909_12_gram163_checked

def box18909_12_gram157 : Tree 12 := .split 28 0x632032105397605275a165916120a195215381436052a971a951905150315397a19575a1a971a195a971a1956195a971a195759154914391 3 9 (-140339654262072) box18909_12_gram158 box18909_12_gram159
private theorem box18909_12_gram157_checked : box18909_12_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram156_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram157_run box18909_12_gram157_left_eq box18909_12_gram157_right_eq box18909_12_gram158_checked box18909_12_gram159_checked

private def box18909_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram156_right.bind (run row18909Orientation.signs 8 0x60525031534181937591549143919051))).map Grid.toRows)
private def box18909_12_gram164_run0 : Option (Grid 12) := box18909_12_gram164_run0Rows.map Grid.ofRows
private theorem box18909_12_gram164_run0_eq : (box18909_12_gram156_right.bind (run row18909Orientation.signs 8 0x60525031534181937591549143919051)) = box18909_12_gram164_run0 := by decide +kernel

private theorem box18909_12_gram164_run : box18909_12_gram156_right.bind (run row18909Orientation.signs 8 0x60525031534181937591549143919051) = box18909_12_gram164_run0 :=
  box18909_12_gram164_run0_eq

private def box18909_12_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram164_run0 0 0 3 9 (-140158761224980) false).map Grid.toRows)
private def box18909_12_gram164_left : Option (Grid 12) := box18909_12_gram164_leftRows.map Grid.ofRows
private theorem box18909_12_gram164_left_eq : splitChild? row18909Orientation.signs box18909_12_gram164_run0 0 0 3 9 (-140158761224980) false = box18909_12_gram164_left := by decide +kernel

private def box18909_12_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram164_run0 0 0 3 9 (-140158761224980) true).map Grid.toRows)
private def box18909_12_gram164_right : Option (Grid 12) := box18909_12_gram164_rightRows.map Grid.ofRows
private theorem box18909_12_gram164_right_eq : splitChild? row18909Orientation.signs box18909_12_gram164_run0 0 0 3 9 (-140158761224980) true = box18909_12_gram164_right := by decide +kernel

private def box18909_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram164_left.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_12_gram165_run0 : Option (Grid 12) := box18909_12_gram165_run0Rows.map Grid.ofRows
private theorem box18909_12_gram165_run0_eq : (box18909_12_gram164_left.bind (run row18909Orientation.signs 1 0x9531)) = box18909_12_gram165_run0 := by decide +kernel

private theorem box18909_12_gram165_run : box18909_12_gram164_left.bind (run row18909Orientation.signs 1 0x9531) = box18909_12_gram165_run0 :=
  box18909_12_gram165_run0_eq

def box18909_12_gram165 : Tree 12 := .close 1 0x9531
private theorem box18909_12_gram165_checked : box18909_12_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram164_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram165_run (by decide +kernel)

private def box18909_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram164_right.bind (run row18909Orientation.signs 32 0x6395a19561956532a9716395a1956532a97132106395a19521536532a971213032106395a195a971a1956532a9716395a19565326391a971a19561942153a97164516395a195619561526532a9716395a195619464536532a971639021303210a195a9757593215360526532539190316390))).map Grid.toRows)
private def box18909_12_gram166_run0 : Option (Grid 12) := box18909_12_gram166_run0Rows.map Grid.ofRows
private theorem box18909_12_gram166_run0_eq : (box18909_12_gram164_right.bind (run row18909Orientation.signs 32 0x6395a19561956532a9716395a1956532a97132106395a19521536532a971213032106395a195a971a1956532a9716395a19565326391a971a19561942153a97164516395a195619561526532a9716395a195619464536532a971639021303210a195a9757593215360526532539190316390)) = box18909_12_gram166_run0 := by decide +kernel

private def box18909_12_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram166_run0.bind (run row18909Orientation.signs 25 0x6395a19561956532a9716395a1956532a97132106395a19521536532a971213032106395a195a971a1956532a9716395a195))).map Grid.toRows)
private def box18909_12_gram166_run32 : Option (Grid 12) := box18909_12_gram166_run32Rows.map Grid.ofRows
private theorem box18909_12_gram166_run32_eq : (box18909_12_gram166_run0.bind (run row18909Orientation.signs 25 0x6395a19561956532a9716395a1956532a97132106395a19521536532a971213032106395a195a971a1956532a9716395a195)) = box18909_12_gram166_run32 := by decide +kernel

private theorem box18909_12_gram166_run : box18909_12_gram164_right.bind (run row18909Orientation.signs 57 0x6395a19561956532a9716395a1956532a97132106395a19521536532a971213032106395a195a971a1956532a9716395a19565326391a971a19561942153a97164516395a195619561526532a9716395a195619464536532a971639021303210a195a9757593215360526532539190316390) = box18909_12_gram166_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x6395a19561956532a9716395a1956532a97132106395a19521536532a971213032106395a195a971a1956532a9716395a19565326391a971a19561942153a97164516395a195619561526532a9716395a195619464536532a971639021303210a195a9757593215360526532539190316390 box18909_12_gram166_run0_eq (box18909_12_gram166_run32_eq)

private def box18909_12_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram166_run32 0 0 5 9 (83401272830018) false).map Grid.toRows)
private def box18909_12_gram166_left : Option (Grid 12) := box18909_12_gram166_leftRows.map Grid.ofRows
private theorem box18909_12_gram166_left_eq : splitChild? row18909Orientation.signs box18909_12_gram166_run32 0 0 5 9 (83401272830018) false = box18909_12_gram166_left := by decide +kernel

private def box18909_12_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram166_run32 0 0 5 9 (83401272830018) true).map Grid.toRows)
private def box18909_12_gram166_right : Option (Grid 12) := box18909_12_gram166_rightRows.map Grid.ofRows
private theorem box18909_12_gram166_right_eq : splitChild? row18909Orientation.signs box18909_12_gram166_run32 0 0 5 9 (83401272830018) true = box18909_12_gram166_right := by decide +kernel

private def box18909_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram166_left.bind (run row18909Orientation.signs 2 0x53626591))).map Grid.toRows)
private def box18909_12_gram167_run0 : Option (Grid 12) := box18909_12_gram167_run0Rows.map Grid.ofRows
private theorem box18909_12_gram167_run0_eq : (box18909_12_gram166_left.bind (run row18909Orientation.signs 2 0x53626591)) = box18909_12_gram167_run0 := by decide +kernel

private theorem box18909_12_gram167_run : box18909_12_gram166_left.bind (run row18909Orientation.signs 2 0x53626591) = box18909_12_gram167_run0 :=
  box18909_12_gram167_run0_eq

def box18909_12_gram167 : Tree 12 := .close 2 0x53626591
private theorem box18909_12_gram167_checked : box18909_12_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram166_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram167_run (by decide +kernel)

private def box18909_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram166_right.bind (run row18909Orientation.signs 32 0xb0989853b0626052b291b96192619051605185415031b19853975496b98686956195b184759398539253653275a1854132105397b496549664956395a19575932153653275a15391a971))).map Grid.toRows)
private def box18909_12_gram168_run0 : Option (Grid 12) := box18909_12_gram168_run0Rows.map Grid.ofRows
private theorem box18909_12_gram168_run0_eq : (box18909_12_gram166_right.bind (run row18909Orientation.signs 32 0xb0989853b0626052b291b96192619051605185415031b19853975496b98686956195b184759398539253653275a1854132105397b496549664956395a19575932153653275a15391a971)) = box18909_12_gram168_run0 := by decide +kernel

private def box18909_12_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram168_run0.bind (run row18909Orientation.signs 5 0xb0989853b0626052b291))).map Grid.toRows)
private def box18909_12_gram168_run32 : Option (Grid 12) := box18909_12_gram168_run32Rows.map Grid.ofRows
private theorem box18909_12_gram168_run32_eq : (box18909_12_gram168_run0.bind (run row18909Orientation.signs 5 0xb0989853b0626052b291)) = box18909_12_gram168_run32 := by decide +kernel

private theorem box18909_12_gram168_run : box18909_12_gram166_right.bind (run row18909Orientation.signs 37 0xb0989853b0626052b291b96192619051605185415031b19853975496b98686956195b184759398539253653275a1854132105397b496549664956395a19575932153653275a15391a971) = box18909_12_gram168_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0xb0989853b0626052b291b96192619051605185415031b19853975496b98686956195b184759398539253653275a1854132105397b496549664956395a19575932153653275a15391a971 box18909_12_gram168_run0_eq (box18909_12_gram168_run32_eq)

def box18909_12_gram168 : Tree 12 := .close 37 0xb0989853b0626052b291b96192619051605185415031b19853975496b98686956195b184759398539253653275a1854132105397b496549664956395a19575932153653275a15391a971
private theorem box18909_12_gram168_checked : box18909_12_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram166_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram168_run (by decide +kernel)

def box18909_12_gram166 : Tree 12 := .split 57 0x6395a19561956532a9716395a1956532a97132106395a19521536532a971213032106395a195a971a1956532a9716395a19565326391a971a19561942153a97164516395a195619561526532a9716395a195619464536532a971639021303210a195a9757593215360526532539190316390 5 9 (83401272830018) box18909_12_gram167 box18909_12_gram168
private theorem box18909_12_gram166_checked : box18909_12_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram164_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram166_run box18909_12_gram166_left_eq box18909_12_gram166_right_eq box18909_12_gram167_checked box18909_12_gram168_checked

def box18909_12_gram164 : Tree 12 := .split 8 0x60525031534181937591549143919051 3 9 (-140158761224980) box18909_12_gram165 box18909_12_gram166
private theorem box18909_12_gram164_checked : box18909_12_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram156_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram164_run box18909_12_gram164_left_eq box18909_12_gram164_right_eq box18909_12_gram165_checked box18909_12_gram166_checked

def box18909_12_gram156 : Tree 12 := .split 0 0x0 1 9 (51057544759855) box18909_12_gram157 box18909_12_gram164
private theorem box18909_12_gram156_checked : box18909_12_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram155_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram156_run box18909_12_gram156_left_eq box18909_12_gram156_right_eq box18909_12_gram157_checked box18909_12_gram164_checked

private def box18909_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram155_right.bind (run row18909Orientation.signs 21 0x21535397a19575a1a971a951a195a971a195a971a951a195a971a951a195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_12_gram169_run0 : Option (Grid 12) := box18909_12_gram169_run0Rows.map Grid.ofRows
private theorem box18909_12_gram169_run0_eq : (box18909_12_gram155_right.bind (run row18909Orientation.signs 21 0x21535397a19575a1a971a951a195a971a195a971a951a195a971a951a195a971a951a195a971a951a195)) = box18909_12_gram169_run0 := by decide +kernel

private theorem box18909_12_gram169_run : box18909_12_gram155_right.bind (run row18909Orientation.signs 21 0x21535397a19575a1a971a951a195a971a195a971a951a195a971a951a195a971a951a195a971a951a195) = box18909_12_gram169_run0 :=
  box18909_12_gram169_run0_eq

private def box18909_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram169_run0 0 0 1 9 (51057544759855) false).map Grid.toRows)
private def box18909_12_gram169_left : Option (Grid 12) := box18909_12_gram169_leftRows.map Grid.ofRows
private theorem box18909_12_gram169_left_eq : splitChild? row18909Orientation.signs box18909_12_gram169_run0 0 0 1 9 (51057544759855) false = box18909_12_gram169_left := by decide +kernel

private def box18909_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram169_run0 0 0 1 9 (51057544759855) true).map Grid.toRows)
private def box18909_12_gram169_right : Option (Grid 12) := box18909_12_gram169_rightRows.map Grid.ofRows
private theorem box18909_12_gram169_right_eq : splitChild? row18909Orientation.signs box18909_12_gram169_run0 0 0 1 9 (51057544759855) true = box18909_12_gram169_right := by decide +kernel

private def box18909_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram169_left.bind (run row18909Orientation.signs 10 0x10a3a031a397a195a352a052a291a971a9519251))).map Grid.toRows)
private def box18909_12_gram170_run0 : Option (Grid 12) := box18909_12_gram170_run0Rows.map Grid.ofRows
private theorem box18909_12_gram170_run0_eq : (box18909_12_gram169_left.bind (run row18909Orientation.signs 10 0x10a3a031a397a195a352a052a291a971a9519251)) = box18909_12_gram170_run0 := by decide +kernel

private theorem box18909_12_gram170_run : box18909_12_gram169_left.bind (run row18909Orientation.signs 10 0x10a3a031a397a195a352a052a291a971a9519251) = box18909_12_gram170_run0 :=
  box18909_12_gram170_run0_eq

def box18909_12_gram170 : Tree 12 := .close 10 0x10a3a031a397a195a352a052a291a971a9519251
private theorem box18909_12_gram170_checked : box18909_12_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram169_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram170_run (by decide +kernel)

private def box18909_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram169_right.bind (run row18909Orientation.signs 32 0x312032a52153a2103210a3975397215375a1a951a03121303210a3975397a1952153a05275a1a971a951213032105397a195215375a1a291a971a9519251213032105397a097a1957093215375a17591a971a95190313210))).map Grid.toRows)
private def box18909_12_gram171_run0 : Option (Grid 12) := box18909_12_gram171_run0Rows.map Grid.ofRows
private theorem box18909_12_gram171_run0_eq : (box18909_12_gram169_right.bind (run row18909Orientation.signs 32 0x312032a52153a2103210a3975397215375a1a951a03121303210a3975397a1952153a05275a1a971a951213032105397a195215375a1a291a971a9519251213032105397a097a1957093215375a17591a971a95190313210)) = box18909_12_gram171_run0 := by decide +kernel

private def box18909_12_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram171_run0.bind (run row18909Orientation.signs 12 0x312032a52153a2103210a3975397215375a1a951a0312130))).map Grid.toRows)
private def box18909_12_gram171_run32 : Option (Grid 12) := box18909_12_gram171_run32Rows.map Grid.ofRows
private theorem box18909_12_gram171_run32_eq : (box18909_12_gram171_run0.bind (run row18909Orientation.signs 12 0x312032a52153a2103210a3975397215375a1a951a0312130)) = box18909_12_gram171_run32 := by decide +kernel

private theorem box18909_12_gram171_run : box18909_12_gram169_right.bind (run row18909Orientation.signs 44 0x312032a52153a2103210a3975397215375a1a951a03121303210a3975397a1952153a05275a1a971a951213032105397a195215375a1a291a971a9519251213032105397a097a1957093215375a17591a971a95190313210) = box18909_12_gram171_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x312032a52153a2103210a3975397215375a1a951a03121303210a3975397a1952153a05275a1a971a951213032105397a195215375a1a291a971a9519251213032105397a097a1957093215375a17591a971a95190313210 box18909_12_gram171_run0_eq (box18909_12_gram171_run32_eq)

def box18909_12_gram171 : Tree 12 := .close 44 0x312032a52153a2103210a3975397215375a1a951a03121303210a3975397a1952153a05275a1a971a951213032105397a195215375a1a291a971a9519251213032105397a097a1957093215375a17591a971a95190313210
private theorem box18909_12_gram171_checked : box18909_12_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram169_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram171_run (by decide +kernel)

def box18909_12_gram169 : Tree 12 := .split 21 0x21535397a19575a1a971a951a195a971a195a971a951a195a971a951a195a971a951a195a971a951a195 1 9 (51057544759855) box18909_12_gram170 box18909_12_gram171
private theorem box18909_12_gram169_checked : box18909_12_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram155_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram169_run box18909_12_gram169_left_eq box18909_12_gram169_right_eq box18909_12_gram170_checked box18909_12_gram171_checked

def box18909_12_gram155 : Tree 12 := .split 0 0x0 5 9 (98547484058173) box18909_12_gram156 box18909_12_gram169
private theorem box18909_12_gram155_checked : box18909_12_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram153_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram155_run box18909_12_gram155_left_eq box18909_12_gram155_right_eq box18909_12_gram156_checked box18909_12_gram169_checked

def box18909_12_gram153 : Tree 12 := .split 0 0x0 3 9 (-163089952817595) box18909_12_gram154 box18909_12_gram155
private theorem box18909_12_gram153_checked : box18909_12_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram152_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram153_run box18909_12_gram153_left_eq box18909_12_gram153_right_eq box18909_12_gram154_checked box18909_12_gram155_checked

private def box18909_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram152_right.bind (run row18909Orientation.signs 32 0x321021bab298b19882b6b296b98632a521a5a1958694a953a253a3525391a271a951935153419831a231869072909130321072a5a195a9757593a2937093925382532153605275a185915491539150914381a97193515341983190318031913021303210a397a1956594819391532153549153914391a9719351953190319321))).map Grid.toRows)
private def box18909_12_gram172_run0 : Option (Grid 12) := box18909_12_gram172_run0Rows.map Grid.ofRows
private theorem box18909_12_gram172_run0_eq : (box18909_12_gram152_right.bind (run row18909Orientation.signs 32 0x321021bab298b19882b6b296b98632a521a5a1958694a953a253a3525391a271a951935153419831a231869072909130321072a5a195a9757593a2937093925382532153605275a185915491539150914381a97193515341983190318031913021303210a397a1956594819391532153549153914391a9719351953190319321)) = box18909_12_gram172_run0 := by decide +kernel

private def box18909_12_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram172_run0.bind (run row18909Orientation.signs 32 0x321021bab298b19882b6b296b98632a521a5a1958694a953a253a3525391a271a951935153419831a231869072909130321072a5a195a9757593a29370939253))).map Grid.toRows)
private def box18909_12_gram172_run32 : Option (Grid 12) := box18909_12_gram172_run32Rows.map Grid.ofRows
private theorem box18909_12_gram172_run32_eq : (box18909_12_gram172_run0.bind (run row18909Orientation.signs 32 0x321021bab298b19882b6b296b98632a521a5a1958694a953a253a3525391a271a951935153419831a231869072909130321072a5a195a9757593a29370939253)) = box18909_12_gram172_run32 := by decide +kernel

private theorem box18909_12_gram172_run : box18909_12_gram152_right.bind (run row18909Orientation.signs 64 0x321021bab298b19882b6b296b98632a521a5a1958694a953a253a3525391a271a951935153419831a231869072909130321072a5a195a9757593a2937093925382532153605275a185915491539150914381a97193515341983190318031913021303210a397a1956594819391532153549153914391a9719351953190319321) = box18909_12_gram172_run32 :=
  run_from_eq row18909Orientation.signs 32 32 0x321021bab298b19882b6b296b98632a521a5a1958694a953a253a3525391a271a951935153419831a231869072909130321072a5a195a9757593a2937093925382532153605275a185915491539150914381a97193515341983190318031913021303210a397a1956594819391532153549153914391a9719351953190319321 box18909_12_gram172_run0_eq (box18909_12_gram172_run32_eq)

def box18909_12_gram172 : Tree 12 := .close 64 0x321021bab298b19882b6b296b98632a521a5a1958694a953a253a3525391a271a951935153419831a231869072909130321072a5a195a9757593a2937093925382532153605275a185915491539150914381a97193515341983190318031913021303210a397a1956594819391532153549153914391a9719351953190319321
private theorem box18909_12_gram172_checked : box18909_12_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram152_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram172_run (by decide +kernel)

def box18909_12_gram152 : Tree 12 := .split 2 0x91309051 1 9 (75526928035253) box18909_12_gram153 box18909_12_gram172
private theorem box18909_12_gram152_checked : box18909_12_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram151_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram152_run box18909_12_gram152_left_eq box18909_12_gram152_right_eq box18909_12_gram153_checked box18909_12_gram172_checked

private def box18909_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram151_right.bind (run row18909Orientation.signs 3 0x913263959253))).map Grid.toRows)
private def box18909_12_gram173_run0 : Option (Grid 12) := box18909_12_gram173_run0Rows.map Grid.ofRows
private theorem box18909_12_gram173_run0_eq : (box18909_12_gram151_right.bind (run row18909Orientation.signs 3 0x913263959253)) = box18909_12_gram173_run0 := by decide +kernel

private theorem box18909_12_gram173_run : box18909_12_gram151_right.bind (run row18909Orientation.signs 3 0x913263959253) = box18909_12_gram173_run0 :=
  box18909_12_gram173_run0_eq

private def box18909_12_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram173_run0 0 0 1 9 (74006529873171) false).map Grid.toRows)
private def box18909_12_gram173_left : Option (Grid 12) := box18909_12_gram173_leftRows.map Grid.ofRows
private theorem box18909_12_gram173_left_eq : splitChild? row18909Orientation.signs box18909_12_gram173_run0 0 0 1 9 (74006529873171) false = box18909_12_gram173_left := by decide +kernel

private def box18909_12_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram173_run0 0 0 1 9 (74006529873171) true).map Grid.toRows)
private def box18909_12_gram173_right : Option (Grid 12) := box18909_12_gram173_rightRows.map Grid.ofRows
private theorem box18909_12_gram173_right_eq : splitChild? row18909Orientation.signs box18909_12_gram173_run0 0 0 1 9 (74006529873171) true = box18909_12_gram173_right := by decide +kernel

private theorem box18909_12_gram174_run : box18909_12_gram173_left.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram173_left :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram173_left

private def box18909_12_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram173_left 0 0 3 9 (-163089952817595) false).map Grid.toRows)
private def box18909_12_gram174_left : Option (Grid 12) := box18909_12_gram174_leftRows.map Grid.ofRows
private theorem box18909_12_gram174_left_eq : splitChild? row18909Orientation.signs box18909_12_gram173_left 0 0 3 9 (-163089952817595) false = box18909_12_gram174_left := by decide +kernel

private def box18909_12_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram173_left 0 0 3 9 (-163089952817595) true).map Grid.toRows)
private def box18909_12_gram174_right : Option (Grid 12) := box18909_12_gram174_rightRows.map Grid.ofRows
private theorem box18909_12_gram174_right_eq : splitChild? row18909Orientation.signs box18909_12_gram173_left 0 0 3 9 (-163089952817595) true = box18909_12_gram174_right := by decide +kernel

private def box18909_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram174_left.bind (run row18909Orientation.signs 1 0x9831))).map Grid.toRows)
private def box18909_12_gram175_run0 : Option (Grid 12) := box18909_12_gram175_run0Rows.map Grid.ofRows
private theorem box18909_12_gram175_run0_eq : (box18909_12_gram174_left.bind (run row18909Orientation.signs 1 0x9831)) = box18909_12_gram175_run0 := by decide +kernel

private theorem box18909_12_gram175_run : box18909_12_gram174_left.bind (run row18909Orientation.signs 1 0x9831) = box18909_12_gram175_run0 :=
  box18909_12_gram175_run0_eq

def box18909_12_gram175 : Tree 12 := .close 1 0x9831
private theorem box18909_12_gram175_checked : box18909_12_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram174_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram175_run (by decide +kernel)

private def box18909_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram174_right.bind (run row18909Orientation.signs 5 0x6195a175615265916152))).map Grid.toRows)
private def box18909_12_gram176_run0 : Option (Grid 12) := box18909_12_gram176_run0Rows.map Grid.ofRows
private theorem box18909_12_gram176_run0_eq : (box18909_12_gram174_right.bind (run row18909Orientation.signs 5 0x6195a175615265916152)) = box18909_12_gram176_run0 := by decide +kernel

private theorem box18909_12_gram176_run : box18909_12_gram174_right.bind (run row18909Orientation.signs 5 0x6195a175615265916152) = box18909_12_gram176_run0 :=
  box18909_12_gram176_run0_eq

private def box18909_12_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram176_run0 0 0 5 9 (152739236495152) false).map Grid.toRows)
private def box18909_12_gram176_left : Option (Grid 12) := box18909_12_gram176_leftRows.map Grid.ofRows
private theorem box18909_12_gram176_left_eq : splitChild? row18909Orientation.signs box18909_12_gram176_run0 0 0 5 9 (152739236495152) false = box18909_12_gram176_left := by decide +kernel

private def box18909_12_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram176_run0 0 0 5 9 (152739236495152) true).map Grid.toRows)
private def box18909_12_gram176_right : Option (Grid 12) := box18909_12_gram176_rightRows.map Grid.ofRows
private theorem box18909_12_gram176_right_eq : splitChild? row18909Orientation.signs box18909_12_gram176_run0 0 0 5 9 (152739236495152) true = box18909_12_gram176_right := by decide +kernel

private def box18909_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram176_left.bind (run row18909Orientation.signs 18 0xa352a2313210a397a19553626591a971a951213063203210a1956195219561526591a951))).map Grid.toRows)
private def box18909_12_gram177_run0 : Option (Grid 12) := box18909_12_gram177_run0Rows.map Grid.ofRows
private theorem box18909_12_gram177_run0_eq : (box18909_12_gram176_left.bind (run row18909Orientation.signs 18 0xa352a2313210a397a19553626591a971a951213063203210a1956195219561526591a951)) = box18909_12_gram177_run0 := by decide +kernel

private theorem box18909_12_gram177_run : box18909_12_gram176_left.bind (run row18909Orientation.signs 18 0xa352a2313210a397a19553626591a971a951213063203210a1956195219561526591a951) = box18909_12_gram177_run0 :=
  box18909_12_gram177_run0_eq

def box18909_12_gram177 : Tree 12 := .close 18 0xa352a2313210a397a19553626591a971a951213063203210a1956195219561526591a951
private theorem box18909_12_gram177_checked : box18909_12_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram176_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram177_run (by decide +kernel)

private def box18909_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram176_right.bind (run row18909Orientation.signs 3 0x321032952195))).map Grid.toRows)
private def box18909_12_gram178_run0 : Option (Grid 12) := box18909_12_gram178_run0Rows.map Grid.ofRows
private theorem box18909_12_gram178_run0_eq : (box18909_12_gram176_right.bind (run row18909Orientation.signs 3 0x321032952195)) = box18909_12_gram178_run0 := by decide +kernel

private theorem box18909_12_gram178_run : box18909_12_gram176_right.bind (run row18909Orientation.signs 3 0x321032952195) = box18909_12_gram178_run0 :=
  box18909_12_gram178_run0_eq

def box18909_12_gram178 : Tree 12 := .close 3 0x321032952195
private theorem box18909_12_gram178_checked : box18909_12_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram176_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram178_run (by decide +kernel)

def box18909_12_gram176 : Tree 12 := .split 5 0x6195a175615265916152 5 9 (152739236495152) box18909_12_gram177 box18909_12_gram178
private theorem box18909_12_gram176_checked : box18909_12_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram174_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram176_run box18909_12_gram176_left_eq box18909_12_gram176_right_eq box18909_12_gram177_checked box18909_12_gram178_checked

def box18909_12_gram174 : Tree 12 := .split 0 0x0 3 9 (-163089952817595) box18909_12_gram175 box18909_12_gram176
private theorem box18909_12_gram174_checked : box18909_12_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram173_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram174_run box18909_12_gram174_left_eq box18909_12_gram174_right_eq box18909_12_gram175_checked box18909_12_gram176_checked

private def box18909_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram173_right.bind (run row18909Orientation.signs 32 0x40b8b062b498b29882b6b9866094609392538691b2919381983186906390829091306498b98686946194b184983190314031869043809130b498649892539381438140819831903180318690913093108193983190319321))).map Grid.toRows)
private def box18909_12_gram179_run0 : Option (Grid 12) := box18909_12_gram179_run0Rows.map Grid.ofRows
private theorem box18909_12_gram179_run0_eq : (box18909_12_gram173_right.bind (run row18909Orientation.signs 32 0x40b8b062b498b29882b6b9866094609392538691b2919381983186906390829091306498b98686946194b184983190314031869043809130b498649892539381438140819831903180318690913093108193983190319321)) = box18909_12_gram179_run0 := by decide +kernel

private def box18909_12_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram179_run0.bind (run row18909Orientation.signs 12 0x40b8b062b498b29882b6b9866094609392538691b2919381))).map Grid.toRows)
private def box18909_12_gram179_run32 : Option (Grid 12) := box18909_12_gram179_run32Rows.map Grid.ofRows
private theorem box18909_12_gram179_run32_eq : (box18909_12_gram179_run0.bind (run row18909Orientation.signs 12 0x40b8b062b498b29882b6b9866094609392538691b2919381)) = box18909_12_gram179_run32 := by decide +kernel

private theorem box18909_12_gram179_run : box18909_12_gram173_right.bind (run row18909Orientation.signs 44 0x40b8b062b498b29882b6b9866094609392538691b2919381983186906390829091306498b98686946194b184983190314031869043809130b498649892539381438140819831903180318690913093108193983190319321) = box18909_12_gram179_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x40b8b062b498b29882b6b9866094609392538691b2919381983186906390829091306498b98686946194b184983190314031869043809130b498649892539381438140819831903180318690913093108193983190319321 box18909_12_gram179_run0_eq (box18909_12_gram179_run32_eq)

def box18909_12_gram179 : Tree 12 := .close 44 0x40b8b062b498b29882b6b9866094609392538691b2919381983186906390829091306498b98686946194b184983190314031869043809130b498649892539381438140819831903180318690913093108193983190319321
private theorem box18909_12_gram179_checked : box18909_12_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram173_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram179_run (by decide +kernel)

def box18909_12_gram173 : Tree 12 := .split 3 0x913263959253 1 9 (74006529873171) box18909_12_gram174 box18909_12_gram179
private theorem box18909_12_gram173_checked : box18909_12_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram151_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram173_run box18909_12_gram173_left_eq box18909_12_gram173_right_eq box18909_12_gram174_checked box18909_12_gram179_checked

def box18909_12_gram151 : Tree 12 := .split 2 0x63979083 5 9 (128839906514484) box18909_12_gram152 box18909_12_gram173
theorem box18909_12_gram151_checked : box18909_12_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram150_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram151_run box18909_12_gram151_left_eq box18909_12_gram151_right_eq box18909_12_gram152_checked box18909_12_gram173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
