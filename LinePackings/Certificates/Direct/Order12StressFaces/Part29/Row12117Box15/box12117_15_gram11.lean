module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.Bounds

/-! # Gram checks for row 12117 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12117_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram10_left.bind (run row12117Orientation.signs 32 0xa7b8b5a8a8b5b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a863b7b387a8b5b5a8a8b5b5a87296a8b57285328575b8b5a87596a8b582b554ba87b995b853b8b5a8a8b592b5b8a5b495))).map Grid.toRows)
private def box12117_15_gram11_run0 : Option (Grid 12) := box12117_15_gram11_run0Rows.map Grid.ofRows
private theorem box12117_15_gram11_run0_eq : (box12117_15_gram10_left.bind (run row12117Orientation.signs 32 0xa7b8b5a8a8b5b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a863b7b387a8b5b5a8a8b5b5a87296a8b57285328575b8b5a87596a8b582b554ba87b995b853b8b5a8a8b592b5b8a5b495)) = box12117_15_gram11_run0 := by decide +kernel

private def box12117_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram11_run0.bind (run row12117Orientation.signs 10 0xa7b8b5a8a8b5b5a8a8b5b5a8a8b582b5b5a8a8b5))).map Grid.toRows)
private def box12117_15_gram11_run32 : Option (Grid 12) := box12117_15_gram11_run32Rows.map Grid.ofRows
private theorem box12117_15_gram11_run32_eq : (box12117_15_gram11_run0.bind (run row12117Orientation.signs 10 0xa7b8b5a8a8b5b5a8a8b5b5a8a8b582b5b5a8a8b5)) = box12117_15_gram11_run32 := by decide +kernel

private theorem box12117_15_gram11_run : box12117_15_gram10_left.bind (run row12117Orientation.signs 42 0xa7b8b5a8a8b5b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a863b7b387a8b5b5a8a8b5b5a87296a8b57285328575b8b5a87596a8b582b554ba87b995b853b8b5a8a8b592b5b8a5b495) = box12117_15_gram11_run32 :=
  run_from_eq row12117Orientation.signs 32 10 0xa7b8b5a8a8b5b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a863b7b387a8b5b5a8a8b5b5a87296a8b57285328575b8b5a87596a8b582b554ba87b995b853b8b5a8a8b592b5b8a5b495 box12117_15_gram11_run0_eq (box12117_15_gram11_run32_eq)

private def box12117_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram11_run32 0 0 5 9 (-60904400846521) false).map Grid.toRows)
private def box12117_15_gram11_left : Option (Grid 12) := box12117_15_gram11_leftRows.map Grid.ofRows
private theorem box12117_15_gram11_left_eq : splitChild? row12117Orientation.signs box12117_15_gram11_run32 0 0 5 9 (-60904400846521) false = box12117_15_gram11_left := by decide +kernel

private def box12117_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram11_run32 0 0 5 9 (-60904400846521) true).map Grid.toRows)
private def box12117_15_gram11_right : Option (Grid 12) := box12117_15_gram11_rightRows.map Grid.ofRows
private theorem box12117_15_gram11_right_eq : splitChild? row12117Orientation.signs box12117_15_gram11_run32 0 0 5 9 (-60904400846521) true = box12117_15_gram11_right := by decide +kernel

private def box12117_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram11_left.bind (run row12117Orientation.signs 12 0x304143b54065605453b2b372503254ba65b9729692b5b495))).map Grid.toRows)
private def box12117_15_gram12_run0 : Option (Grid 12) := box12117_15_gram12_run0Rows.map Grid.ofRows
private theorem box12117_15_gram12_run0_eq : (box12117_15_gram11_left.bind (run row12117Orientation.signs 12 0x304143b54065605453b2b372503254ba65b9729692b5b495)) = box12117_15_gram12_run0 := by decide +kernel

private theorem box12117_15_gram12_run : box12117_15_gram11_left.bind (run row12117Orientation.signs 12 0x304143b54065605453b2b372503254ba65b9729692b5b495) = box12117_15_gram12_run0 :=
  box12117_15_gram12_run0_eq

def box12117_15_gram12 : Tree 12 := .close 12 0x304143b54065605453b2b372503254ba65b9729692b5b495
private theorem box12117_15_gram12_checked : box12117_15_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram12_run (by decide +kernel)

private def box12117_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram11_right.bind (run row12117Orientation.signs 32 0x72434362745264524352547142714251754163a76597519742a6a7b57495728591a4715451327541213074b964b9a3b8a2b85197a1877596a9b5a8b5b4957495a985328551b2b172b13251322130))).map Grid.toRows)
private def box12117_15_gram13_run0 : Option (Grid 12) := box12117_15_gram13_run0Rows.map Grid.ofRows
private theorem box12117_15_gram13_run0_eq : (box12117_15_gram11_right.bind (run row12117Orientation.signs 32 0x72434362745264524352547142714251754163a76597519742a6a7b57495728591a4715451327541213074b964b9a3b8a2b85197a1877596a9b5a8b5b4957495a985328551b2b172b13251322130)) = box12117_15_gram13_run0 := by decide +kernel

private def box12117_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram13_run0.bind (run row12117Orientation.signs 7 0x7243436274526452435254714271))).map Grid.toRows)
private def box12117_15_gram13_run32 : Option (Grid 12) := box12117_15_gram13_run32Rows.map Grid.ofRows
private theorem box12117_15_gram13_run32_eq : (box12117_15_gram13_run0.bind (run row12117Orientation.signs 7 0x7243436274526452435254714271)) = box12117_15_gram13_run32 := by decide +kernel

private theorem box12117_15_gram13_run : box12117_15_gram11_right.bind (run row12117Orientation.signs 39 0x72434362745264524352547142714251754163a76597519742a6a7b57495728591a4715451327541213074b964b9a3b8a2b85197a1877596a9b5a8b5b4957495a985328551b2b172b13251322130) = box12117_15_gram13_run32 :=
  run_from_eq row12117Orientation.signs 32 7 0x72434362745264524352547142714251754163a76597519742a6a7b57495728591a4715451327541213074b964b9a3b8a2b85197a1877596a9b5a8b5b4957495a985328551b2b172b13251322130 box12117_15_gram13_run0_eq (box12117_15_gram13_run32_eq)

def box12117_15_gram13 : Tree 12 := .close 39 0x72434362745264524352547142714251754163a76597519742a6a7b57495728591a4715451327541213074b964b9a3b8a2b85197a1877596a9b5a8b5b4957495a985328551b2b172b13251322130
private theorem box12117_15_gram13_checked : box12117_15_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram13_run (by decide +kernel)

def box12117_15_gram11 : Tree 12 := .split 42 0xa7b8b5a8a8b5b5a8a8b5b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a863b7b387a8b5b5a8a8b5b5a87296a8b57285328575b8b5a87596a8b582b554ba87b995b853b8b5a8a8b592b5b8a5b495 5 9 (-60904400846521) box12117_15_gram12 box12117_15_gram13
theorem box12117_15_gram11_checked : box12117_15_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram11_run box12117_15_gram11_left_eq box12117_15_gram11_right_eq box12117_15_gram12_checked box12117_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
